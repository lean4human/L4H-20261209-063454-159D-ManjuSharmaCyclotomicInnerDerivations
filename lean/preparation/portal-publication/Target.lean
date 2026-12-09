import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-- Manju–Sharma, arXiv:2412.03507v2, Conjecture 4.2 under the hypotheses of 4.1. -/
def wishpool_target_prop : Prop :=
  ∀ (r p : ℕ), 0 < r → p.Prime → Odd p →
  let n := 2 ^ r * p
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n),
  let O := NumberField.RingOfIntegers K
  let z := hζ.toInteger
  let pb := hζ.integralPowerBasis
  ∀ (σ τ : O →ₐ[ℤ] O), σ ≠ τ →
  ∀ (u v e₁ e₂ m : ℕ),
    0 < u → 0 < v → u < n → v < n → Nat.Coprime u n → Nat.Coprime v n →
    σ z = z ^ u → τ z = z ^ v → 0 < m → (¬ 2 ∣ m) → (¬ p ∣ m) →
    v = u + 2 ^ e₁ * p ^ e₂ * m →
  ∀ (D : O →ₗ[ℤ] O), (∀ x y, D (x * y) = D x * τ y + σ x * D y) →
  let A := Algebra.leftMulMatrix pb.basis (τ z - σ z)
  let C := pb.basis.repr (D z)
  let inner := ∃ γ : O, ∀ x : O, D x = γ * τ x - σ x * γ
  let integralTest := fun (d : ℕ) => ∃ X : Fin pb.dim → ℤ, ∀ i,
    (d : ℚ)⁻¹ *
      Matrix.mulVec (A.adjugate.map (Int.castRingHom ℚ)) (fun j => (C j : ℚ)) i =
        (X i : ℚ)
  let twoCase := 1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂
  let primeCase := r ≤ e₁ ∧ e₂ = 0
  (twoCase →
    (inner ↔ integralTest (2 ^ (2 ^ e₁ * (p - 1)))) ∧
    ((∀ i, (2 : ℤ) ^ (2 ^ e₁ * (p - 1)) ∣ C i) → inner) ∧
    ((∀ i, (2 : ℤ) ∣ C i) → inner)) ∧
  (primeCase →
    (inner ↔ integralTest (p ^ (2 ^ (r - 1)))) ∧
    ((∀ i, (p : ℤ) ^ (2 ^ (r - 1)) ∣ C i) → inner) ∧
    ((∀ i, (p : ℤ) ∣ C i) → inner)) ∧
  (¬ twoCase → ¬ primeCase → inner)
