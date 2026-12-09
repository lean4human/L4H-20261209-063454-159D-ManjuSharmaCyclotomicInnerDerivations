import Target

open IntermediateField

private theorem manjuSharmaTotient (r p : ℕ) (hr : 0 < r) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ r * p).totient = 2 ^ (r - 1) * (p - 1) := by
  have hc : Nat.Coprime 2 p :=
    Nat.coprime_primes Nat.prime_two hp |>.mpr hp2.symm
  rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow Nat.prime_two hr,
    Nat.totient_prime hp]
  simp

private theorem manjuSharmaOrder {K : Type} [Field K] {ζ : K}
    {r p e₁ e₂ m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hmp : ¬ p ∣ m)
    (hζ : IsPrimitiveRoot ζ (2 ^ r * p)) :
    IsPrimitiveRoot (ζ ^ (2 ^ e₁ * p ^ e₂ * m)) (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
  let n := 2 ^ r * p
  let d := 2 ^ e₁ * p ^ e₂ * m
  let g := 2 ^ min r e₁ * p ^ min 1 e₂
  have hn : n ≠ 0 := mul_ne_zero (by positivity) hp.ne_zero
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ hp.ne_zero)) hm.ne'
  have hg : g ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hp.ne_zero)
  have hGcd : n.gcd d = g := by
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne' hg
    rw [Nat.factorization_gcd hn hd]
    have htwo (a : ℕ) : 2 ^ a ≠ 0 := by positivity
    have hpp (a : ℕ) : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
    have hn' : n = 2 ^ r * p ^ 1 := by simp [n]
    rw [hn']
    unfold d g
    rw [Nat.factorization_mul (htwo r) (hpp 1),
      Nat.factorization_mul (mul_ne_zero (htwo e₁) (hpp e₂)) hm.ne',
      Nat.factorization_mul (htwo e₁) (hpp e₂),
      Nat.factorization_mul (htwo _) (hpp _)]
    simp only [Nat.prime_two.factorization_pow, hp.factorization_pow]
    ext q
    simp only [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hq2 : 2 = q
    · subst q
      simp [hp2, Nat.factorization_eq_zero_of_not_dvd hm2]
    · by_cases hqp : p = q
      · subst q
        simp [hp2.symm, Nat.factorization_eq_zero_of_not_dvd hmp]
      · simp [hq2, hqp]
  have hmul : n = g * (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
    unfold n g
    calc
      2 ^ r * p = 2 ^ (min r e₁ + (r - e₁)) * p ^ (min 1 e₂ + (1 - e₂)) := by
        rw [show min r e₁ + (r - e₁) = r by omega, show min 1 e₂ + (1 - e₂) = 1 by omega, pow_one]
      _ = _ := by simp only [pow_add]; ac_rfl
  have hdiv : n / n.gcd d = 2 ^ (r - e₁) * p ^ (1 - e₂) := by
    rw [hGcd]
    exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hg) hmul
  rw [← hdiv]
  exact hζ.pow_div_gcd d (hGcd.trans_ne hg)

private theorem manjuSharmaNormSubOne {K : Type} [Field K] [NumberField K]
    {ζ : K} {j : ℕ} [NeZero j] (hζ : IsPrimitiveRoot ζ j) (hj : 1 < j) :
    (Algebra.norm ℤ (hζ.toInteger - 1)).natAbs =
      ((Polynomial.cyclotomic j ℤ).eval 1).natAbs ^ Module.finrank ℚ⟮ζ⟯ K := by
  let E := ℚ⟮ζ⟯
  let μ : E := AdjoinSimple.gen ℚ ζ
  have : IsCyclotomicExtension {j} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := NumberField.of_intermediateField E
  have hμ : IsPrimitiveRoot μ j := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hnorm : Algebra.norm ℤ (hζ.toInteger - 1) =
      Algebra.norm ℤ (hμ.toInteger - 1) ^ Module.finrank E K := by
    rw [Algebra.norm_eq_iff ℤ (Sₘ := K) (Rₘ := ℚ) le_rfl]
    simp only [map_sub, map_one, map_pow]
    change Algebra.norm ℚ (ζ - 1) =
      algebraMap ℤ ℚ (Algebra.norm ℤ (hμ.toInteger - 1)) ^ Module.finrank E K
    rw [show ζ - 1 = algebraMap E K (μ - 1) by rfl,
      ← Algebra.norm_norm (S := E), Algebra.norm_algebraMap, map_pow,
      ← Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Sₘ := E)]
    simp only [map_sub, map_one]
    rfl
  rw [hnorm, Int.natAbs_pow]
  congr 1
  rcases (show j = 2 ∨ 2 < j by omega) with hj2 | hj2
  · subst j
    rw [hμ.norm_toInteger_sub_one_of_eq_two]
    norm_num [Polynomial.cyclotomic_two]
  · congr 1
    rw [Algebra.norm_eq_iff ℤ (Sₘ := E) (Rₘ := ℚ) le_rfl]
    simp only [map_sub, map_one]
    exact hμ.sub_one_norm_eq_eval_cyclotomic hj2 (Polynomial.cyclotomic.irreducible_rat (NeZero.pos j))

private theorem manjuSharmaFinrank {K : Type} [Field K] [NumberField K]
    {ζ : K} {n j c : ℕ} [NeZero n] [NeZero j] [IsCyclotomicExtension {n} ℚ K]
    (hζ : IsPrimitiveRoot ζ j) (hc : j.totient * c = n.totient) :
    Module.finrank ℚ⟮ζ⟯ K = c := by
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {j} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hE := IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos j))
  have hK := IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have hm := Module.finrank_mul_finrank ℚ E K
  rw [hE, hK, ← hc] at hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos j)) hm

/-- The determinant computation from the same-batch proof of Conjecture 4.1. -/
private theorem manjuSharmaDeterminant :
  ∀ (r p : ℕ), 0 < r → p.Prime → p ≠ 2 →
  let n := 2 ^ r * p
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n),
  let z := hζ.toInteger
  ∀ (u v e₁ e₂ m : ℕ),
    u < n → v < n → Nat.Coprime u n → Nat.Coprime v n →
    0 < m → ¬ 2 ∣ m → ¬ p ∣ m → v = u + 2 ^ e₁ * p ^ e₂ * m →
    let A := Algebra.leftMulMatrix hζ.integralPowerBasis.basis (z ^ v - z ^ u)
    A.det.natAbs =
      if 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂ then 2 ^ (2 ^ e₁ * (p - 1))
      else if r ≤ e₁ ∧ e₂ = 0 then p ^ (2 ^ (r - 1))
      else 1 := by
  dsimp only
  intro r p hr hp hp2 K _ _ _ hn ζ hζ u v e₁ e₂ m _ hv huC hvC hm hm2 hmp huv
  let pb := hζ.integralPowerBasis
  let n := 2 ^ r * p
  let d := 2 ^ e₁ * p ^ e₂ * m
  let j := 2 ^ (r - e₁) * p ^ (1 - e₂)
  let z := hζ.toInteger
  have horder : IsPrimitiveRoot (ζ ^ d) j := manjuSharmaOrder hp hp2 hm hm2 hmp hζ
  have hd : 0 < d := mul_pos (mul_pos (by positivity) (pow_pos hp.pos _)) hm
  have hdn : d < n := by change v = u + d at huv; omega
  have hj : 1 < j := by
    have hj0 : 0 < j := mul_pos (by positivity) (pow_pos hp.pos _)
    by_contra! h
    have heq : j = 1 := by omega
    have hz : ζ ^ d = 1 := by simpa [heq] using horder.pow_eq_one
    exact (not_le_of_gt hdn) (Nat.le_of_dvd hd (hζ.dvd_of_pow_eq_one d hz))
  have : NeZero j := NeZero.of_gt hj
  have hn2 : 2 ∣ n := (dvd_pow_self 2 hr.ne').trans (dvd_mul_right _ _)
  have huOdd := (huC.coprime_dvd_right hn2).odd_of_right
  have hvOdd := (hvC.coprime_dvd_right hn2).odd_of_right
  have he₁ : 1 ≤ e₁ := by
    by_contra! h
    have heq : e₁ = 0 := by omega
    have hpOdd : Odd p := hp.odd_of_ne_two hp2
    have hdOdd : Odd d := by
      simpa [d, heq] using (hpOdd.pow (n := e₂)).mul (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm2))
    change v = u + d at huv
    have hvEven : Even v := by
      rw [huv]
      exact huOdd.add_odd hdOdd
    exact (Nat.not_even_iff_odd.mpr hvOdd) hvEven
  have hnorm : (Algebra.norm ℤ z).natAbs = 1 := by
    have hzn : z ^ n = 1 := by
      apply Subtype.ext
      change ζ ^ n = 1
      exact hζ.pow_eq_one
    exact Int.isUnit_iff_natAbs_eq.mp (((isUnit_pow_iff hn.out).mp (hzn ▸ isUnit_one)).map (Algebra.norm ℤ))
  have hpowz : horder.toInteger = z ^ d := Subtype.ext rfl
  change (Algebra.leftMulMatrix pb.basis (z ^ v - z ^ u)).det.natAbs = _
  rw [← Algebra.norm_eq_matrix_det, huv]
  change (Algebra.norm ℤ (z ^ (u + d) - z ^ u)).natAbs = _
  rw [show z ^ (u + d) - z ^ u = z ^ u * (z ^ d - 1) by
    rw [pow_add, mul_sub, mul_one], map_mul, map_pow,
    Int.natAbs_mul, Int.natAbs_pow, hnorm, one_pow, one_mul, ← hpowz, manjuSharmaNormSubOne horder hj]
  have htot := manjuSharmaTotient r p hr hp hp2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hfirst : 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂
  · rw [ite_eq_left hfirst]
    obtain ⟨_, hlt, hpos⟩ := hfirst
    have hleft : 0 < r - e₁ := by omega
    have hjpow : j = 2 ^ (r - e₁) := by simp [j, show 1 - e₂ = 0 by omega]
    have hdegree : Module.finrank ℚ⟮ζ ^ d⟯ K = 2 ^ e₁ * (p - 1) := by
      apply manjuSharmaFinrank (n := n) horder
      rw [hjpow, htot, Nat.totient_prime_pow Nat.prime_two hleft]
      simp only [Nat.reduceSub, mul_one]
      rw [← mul_assoc, ← pow_add, show r - e₁ - 1 + e₁ = r - 1 by omega]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hleft.ne'
    rw [hdegree, hjpow, hs, Polynomial.eval_one_cyclotomic_prime_pow]
    rfl
  · rw [ite_eq_right hfirst]
    by_cases hsecond : r ≤ e₁ ∧ e₂ = 0
    · rw [ite_eq_left hsecond]
      have hjp : j = p := by simp [j, hsecond.2, show r - e₁ = 0 by omega]
      have hdegree : Module.finrank ℚ⟮ζ ^ d⟯ K = 2 ^ (r - 1) := by
        apply manjuSharmaFinrank (n := n) horder
        rw [hjp, htot, Nat.totient_prime hp, mul_comm]
      rw [hdegree, hjp, Polynomial.eval_one_cyclotomic_prime]
      rfl
    · rw [ite_eq_right hsecond]
      have he₂ : e₂ = 0 := by
        by_contra! h
        have her : r ≤ e₁ := by
          by_contra! hlt
          exact hfirst ⟨he₁, by omega, by omega⟩
        have : j = 1 := by simp [j, show r - e₁ = 0 by omega, show 1 - e₂ = 0 by omega]
        omega
      have hlt : 0 < r - e₁ := by omega
      have hjmix : j = 2 ^ (r - e₁) * p := by simp [j, he₂]
      have hnonprime {q : ℕ} (hq : q.Prime) (k : ℕ) (heq : q ^ k = j) : False := by
        have htwo : 2 ∣ j := hjmix ▸ (dvd_pow_self 2 hlt.ne').trans (dvd_mul_right _ _)
        have hprime : p ∣ j := hjmix ▸ dvd_mul_left _ _
        have hq2 := Nat.prime_two.dvd_of_dvd_pow (heq ▸ htwo)
        have hqp := hp.dvd_of_dvd_pow (heq ▸ hprime)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqp |>.trans
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq2).symm)
      rw [Polynomial.eval_one_cyclotomic_not_prime_pow (fun hq k heq => hnonprime hq k heq)]
      simp

/-- Lemma 2.12 for the present ring. Commutativity and the two twisted
Leibniz expansions cancel the nonzero difference of the root images. -/
private theorem inner_iff_generator {O : Type} [CommRing O] [IsDomain O]
    (σ τ : O →ₐ[ℤ] O) (D : O →ₗ[ℤ] O) (z : O) (hne : τ z - σ z ≠ 0)
    (hD : ∀ x y, D (x * y) = D x * τ y + σ x * D y) :
    (∃ γ : O, ∀ x : O, D x = γ * τ x - σ x * γ) ↔ (τ z - σ z) ∣ D z := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, by rw [hγ]; ring⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun x => mul_left_cancel₀ hne ?_⟩
    have hcomm := congrArg D (mul_comm x z)
    rw [hD x z, hD z x] at hcomm
    have hrel : (τ z - σ z) * D x = D z * (τ x - σ x) := by
      linear_combination hcomm
    rw [hrel, hγ]
    ring

/-- An integral solution of the multiplication equation exists exactly when
the adjugate column divided by the absolute determinant is integral. -/
private theorem matrix_integral_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (C : ι → ℤ) (d : ℕ) (hd : 0 < d) (hdet : A.det.natAbs = d) :
    (∃ X : ι → ℤ, A.mulVec X = C) ↔
      ∃ X : ι → ℤ, ∀ i, (d : ℚ)⁻¹ *
        Matrix.mulVec (A.adjugate.map (Int.castRingHom ℚ)) (fun j => (C j : ℚ)) i =
          (X i : ℚ) := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast (i : ι) :
      Matrix.mulVec (A.adjugate.map (Int.castRingHom ℚ)) (fun j => (C j : ℚ)) i =
        (A.adjugate.mulVec C i : ℚ) := by
    exact ((Int.castRingHom ℚ).map_mulVec A.adjugate C i).symm
  have htest :
      (∃ X : ι → ℤ, ∀ i, (d : ℚ)⁻¹ *
        Matrix.mulVec (A.adjugate.map (Int.castRingHom ℚ)) (fun j => (C j : ℚ)) i =
          (X i : ℚ)) ↔ ∃ X : ι → ℤ, A.adjugate.mulVec C = (d : ℤ) • X := by
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨X, funext fun i => ?_⟩
      have hi := hX i
      rw [hcast, mul_comm, ← div_eq_mul_inv, div_eq_iff hdQ] at hi
      have hi' : A.adjugate.mulVec C i = X i * (d : ℤ) := by exact_mod_cast hi
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hi'
    · rintro ⟨X, hX⟩
      refine ⟨X, fun i => ?_⟩
      rw [hcast, mul_comm, ← div_eq_mul_inv, div_eq_iff hdQ]
      have hi : A.adjugate.mulVec C i = X i * (d : ℤ) := by
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hX i
      exact_mod_cast hi
  rw [htest]
  have hsign : A.det = (d : ℤ) ∨ A.det = -(d : ℤ) := by
    rw [← hdet]
    by_cases hn : 0 ≤ A.det
    · exact Or.inl (Int.natAbs_of_nonneg hn).symm
    · exact Or.inr (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn))
  have aux :
      (∃ X : ι → ℤ, A.mulVec X = C) ↔ ∃ X : ι → ℤ, A.adjugate.mulVec C = A.det • X := by
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨X, by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    · rintro ⟨X, hX⟩
      refine ⟨X, funext fun i => ?_⟩
      have hmul := congrArg A.mulVec hX
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hmul
      have hne : A.det ≠ 0 := by
        intro h
        rw [h, Int.natAbs_zero] at hdet
        exact hd.ne' hdet.symm
      have hi := congrFun hmul i
      exact (mul_left_cancel₀ hne hi).symm
  rw [aux]
  rcases hsign with hs | hs
  · rw [hs]
  · rw [hs]
    constructor <;> rintro ⟨X, hX⟩ <;> exact ⟨-X, by simpa using hX⟩

private theorem generator_matrix_iff {O : Type} [CommRing O] {ι : Type}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ O) (δ a : O) :
    δ ∣ a ↔ ∃ X : ι → ℤ,
      (Algebra.leftMulMatrix b δ).mulVec X = ⇑(b.repr a) := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨b.repr γ, Algebra.leftMulMatrix_mulVec_repr b δ γ⟩
  · rintro ⟨X, hX⟩
    let γ := b.equivFun.symm X
    have hγ : ⇑(b.repr γ) = X := b.equivFun.apply_symm_apply X
    refine ⟨γ, b.equivFun.injective ?_⟩
    change ⇑(b.repr a) = ⇑(b.repr (δ * γ))
    rw [← Algebra.leftMulMatrix_mulVec_repr b δ γ, hγ, hX]

/-- Divisibility of every integral coordinate implies divisibility in the ring. -/
private theorem dvd_of_basis_coordinates {O ι : Type} [CommRing O] [Fintype ι]
    (b : Module.Basis ι ℤ O) (a : O) (q : ℤ) (h : ∀ i, q ∣ b.repr a i) :
    algebraMap ℤ O q ∣ a := by
  choose X hX using h
  refine ⟨b.equivFun.symm X, b.equivFun.injective ?_⟩
  rw [← Algebra.smul_def, map_smul, b.equivFun.apply_symm_apply]
  exact funext hX

/-- If a primitive root has prime-power order, its difference from one divides
the prime, by evaluating the cyclotomic polynomial at the root and at one. -/
private theorem sub_one_dvd_prime {O : Type} [CommRing O] [IsDomain O]
    {q k : ℕ} (hq : q.Prime) {w : O} (hw : IsPrimitiveRoot w (q ^ (k + 1))) :
    w - 1 ∣ (q : O) := by
  let : Fact q.Prime := ⟨hq⟩
  have h := Polynomial.sub_dvd_eval_sub w 1 (Polynomial.cyclotomic (q ^ (k + 1)) O)
  rw [(hw.isRoot_cyclotomic (pow_pos hq.pos _)).eq_zero,
    Polynomial.eval_one_cyclotomic_prime_pow, zero_sub] at h
  simpa using h

theorem wishpool_solution : wishpool_target_prop := by
  intro r p hr hp hpOdd n K _ _ _ _ ζ hζ O z pb σ τ hστ
    u v e₁ e₂ m hu hv hun hvn huC hvC hσ hτ hm hm2 hmp huv D hD
  dsimp only
  let δ := τ z - σ z
  let A := Algebra.leftMulMatrix pb.basis δ
  let C : Fin pb.dim → ℤ := pb.basis.repr (D z)
  let twoCase := 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂
  let primeCase := r ≤ e₁ ∧ e₂ = 0
  have hp2 : p ≠ 2 := fun hp2 => (by decide : ¬ Odd 2) (hp2 ▸ hpOdd)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr fun h =>
    hστ (pb.algHom_ext (by simpa [pb, z, hζ.integralPowerBasis_gen] using h.symm))
  have hdet : A.det.natAbs =
      if twoCase then 2 ^ (2 ^ e₁ * (p - 1))
      else if primeCase then p ^ (2 ^ (r - 1)) else 1 := by
    simpa [A, δ, hσ, hτ, pb, z, twoCase, primeCase] using
      manjuSharmaDeterminant r p hr hp hp2 K ζ hζ u v e₁ e₂ m hun hvn huC hvC hm hm2 hmp huv
  let k := 2 ^ e₁ * p ^ e₂ * m
  have horder : IsPrimitiveRoot (z ^ k) (2 ^ (r - e₁) * p ^ (1 - e₂)) :=
    (IsPrimitiveRoot.coe_submonoidClass_iff).mp (by
      change IsPrimitiveRoot (ζ ^ k) _
      exact manjuSharmaOrder hp hp2 hm hm2 hmp hζ)
  have hδeq : δ = z ^ u * (z ^ k - 1) := by
    change τ z - σ z = z ^ u * (z ^ k - 1)
    have hvk : v = u + k := huv
    rw [hσ, hτ, hvk, pow_add, mul_sub, mul_one]
  have hzunit : IsUnit (z ^ u) :=
    (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).pow _
  have difference_dvd (a : O) (h : z ^ k - 1 ∣ a) : δ ∣ a := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨unit, hu⟩ := hzunit
    refine ⟨(↑unit⁻¹ : O) * t, ?_⟩
    rw [hδeq, ← hu, ht]
    calc
      (z ^ k - 1) * t = (z ^ k - 1) * ((↑unit * ↑unit⁻¹) * t) := by simp
      _ = _ := by ac_rfl
  have hinner := inner_iff_generator σ τ D z hδ hD
  have hmatrix := hinner.trans (generator_matrix_iff pb.basis δ (D z))
  have hcriterion (d : ℕ) (hd : 0 < d) (hdet : A.det.natAbs = d) :=
    hmatrix.trans (matrix_integral_iff A C d hd hdet)
  have sufficient (q : ℕ) (hq : δ ∣ (q : O)) (h : ∀ i, (q : ℤ) ∣ C i) :=
    hinner.mpr (hq.trans (by simpa using dvd_of_basis_coordinates pb.basis (D z) (q : ℤ) h))
  change (twoCase → _) ∧ (primeCase → _) ∧ (¬ twoCase → ¬ primeCase → _)
  refine ⟨?_, ?_, ?_⟩
  · intro htwo
    have hord : IsPrimitiveRoot (z ^ k) (2 ^ (r - e₁)) := by
      simpa [show 1 - e₂ = 0 by omega] using horder
    have hsub : z ^ k - 1 ∣ (2 : O) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show r - e₁ ≠ 0 by omega)
      rw [hj] at hord
      exact_mod_cast sub_one_dvd_prime Nat.prime_two hord
    have htwoDvd : δ ∣ (2 : O) := difference_dvd 2 hsub
    have hpSub : 0 < p - 1 := by have := hp.one_lt; omega
    refine ⟨hcriterion _ (by positivity) (by simpa [htwo] using hdet), ?_, ?_⟩
    · intro h
      apply sufficient 2 (by simpa using htwoDvd)
      intro i
      exact (dvd_pow_self _ (by positivity : 2 ^ e₁ * (p - 1) ≠ 0)).trans (h i)
    · intro h
      exact sufficient 2 (by simpa using htwoDvd) (by simpa using h)
  · intro hprime
    have hnotTwo : ¬ twoCase := fun htwo => by omega
    have hord : IsPrimitiveRoot (z ^ k) (p ^ (0 + 1)) := by
      simpa [hprime.2, show r - e₁ = 0 by omega] using horder
    have hpDvd : δ ∣ (p : O) := difference_dvd p (sub_one_dvd_prime hp hord)
    have hpPos := hp.pos
    refine ⟨hcriterion _ (by positivity) (by simpa [hnotTwo, hprime] using hdet), ?_, ?_⟩
    · intro h
      apply sufficient p hpDvd
      intro i
      exact (dvd_pow_self _ (by positivity : (2 : ℕ) ^ (r - 1) ≠ 0)).trans (h i)
    · exact sufficient p hpDvd
  · intro hnotTwo hnotPrime
    apply (hcriterion 1 (by decide) (by simpa [hnotTwo, hnotPrime] using hdet)).mpr
    refine ⟨A.adjugate.mulVec C, fun i => ?_⟩
    rw [Nat.cast_one, inv_one, one_mul]
    exact ((Int.castRingHom ℚ).map_mulVec A.adjugate C i).symm
