# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manju–Sharma Conjecture 4.2 on inner twisted derivations of cyclotomic integer rings

## Original statement

    Let $A$ be the integer matrix for multiplication by $\tau(\zeta)-\sigma(\zeta)$ in the ordered basis above, with its $j$th column given by the coordinates of $(\tau(\zeta)-\sigma(\zeta))\zeta^j$. Write $D(\zeta)=\sum_{i=0}^{N-1}c_i\zeta^i$ and let $C=(c_i)_{0\le i<N}$ be the coordinate column. Let $\operatorname{Adj}(A)$ be the classical adjugate. The conjecture asserts all three cases for every such $D$.
    
    1. If $1\le e_1\le r-1$ and $e_2\ge1$, put $d_2=2^{2^{e_1}(p-1)}$. Then $D$ is inner if and only if $d_2^{-1}\operatorname{Adj}(A)C\in\mathbb Z^N$. Each of the conditions $d_2\mid c_i$ for every $i$ and $2\mid c_i$ for every $i$ suffices for innerness.
    2. If $e_1\ge r$ and $e_2=0$, put $d_p=p^{2^{r-1}}$. Then $D$ is inner if and only if $d_p^{-1}\operatorname{Adj}(A)C\in\mathbb Z^N$. Each of the conditions $d_p\mid c_i$ for every $i$ and $p\mid c_i$ for every $i$ suffices for innerness.
    3. In every other case, $D$ is inner.

## Source or original work

    Praveen Manju and Rajendra Kumar Sharma, “Twisted Derivations in Algebraic Number Fields,” arXiv:2412.03507v2 (9 April 2026), §4.1, Conjecture 4.2, pp. 12–13. In (i) and (ii) we use the column length $N=2^{r-1}(p-1)$ defined on p. 12 and used for the coordinate ranges on p. 13. The printed superscript on $\mathbb Z$ in those two tests is $2^r(p-1)$.

## Definitions and assumptions

    Let $n=2^r p$, where $r\ge 1$ and $p$ is an odd prime. Let $\zeta$ be a primitive $n$th root of unity, $K=\mathbb Q(\zeta)$ and $O=\mathcal O_K=\mathbb Z[\zeta]$. Put $N=\varphi(n)=2^{r-1}(p-1)$ and use the ordered integral basis $(1,\zeta,\ldots,\zeta^{N-1})$ of $O$.
    
    Let $\sigma,\tau:O\to O$ be distinct unital $\mathbb Z$-algebra endomorphisms with $\sigma(\zeta)=\zeta^u$ and $\tau(\zeta)=\zeta^v$, where $1\le u,v<n$ and both exponents are coprime to $n$. Suppose $v-u=2^{e_1}p^{e_2}m$ with $e_1,e_2\ge 0$, $m>0$, $2\nmid m$ and $p\nmid m$.
    
    Let $D:O\to O$ be $\mathbb Z$-linear and suppose $D(xy)=D(x)\tau(y)+\sigma(x)D(y)$ for all $x,y\in O$. Call $D$ inner if there exists $\gamma\in O$ such that $D(x)=\gamma\tau(x)-\sigma(x)\gamma$ for all $x\in O$.
