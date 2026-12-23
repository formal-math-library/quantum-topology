import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

universe u

open CategoryTheory Kronecker

/-- A finite-rank free factorization of `w` over `R`: a labelled basis `ι` (a `ℤ/2`-degree and an
internal degree per basis vector) and an odd matrix `d` (`d i j` is the `e i`-coefficient of
`d (e j)`) with `d² = w`. The internal degrees are labels, which the grading shifts `{k}` change;
that `d` is homogeneous for them is the condition that `GradedFactorization` adds.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization.

Convention: the factorization is given by the matrix of `d` in a finite basis. The degrees of the basis are labels, on which the shifts `{k}` act; the law that `d` is homogeneous for them is that of `GradedFactorization`. -/
structure FreeFactorization (R : Type u) [CommRing R] (w : R) where
  /-- The basis of `M⁰ ⊕ M¹`. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The `ℤ/2`-degree of each basis vector. -/
  parity : ι → ZMod 2
  /-- The internal degree of each basis vector. -/
  deg : ι → ℤ
  /-- The differential. -/
  d : Matrix ι ι R
  d_odd : ∀ i j, parity i ≠ parity j + 1 → d i j = 0
  d_mul_d : d * d = w • (1 : Matrix ι ι R)

attribute [instance] FreeFactorization.fintype FreeFactorization.decEq

namespace FreeFactorization

variable {R : Type u} [CommRing R] {w w' : R}

/-- The same factorization, viewed as a factorization of an equal potential.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def congrPotential (M : FreeFactorization R w) (h : w = w') : FreeFactorization R w' :=
  ⟨M.ι, M.parity, M.deg, M.d, M.d_odd, h ▸ M.d_mul_d⟩

/-- The grading shift `M{k}`: every internal degree raised by `k`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def regrade (k : ℤ) (M : FreeFactorization R w) : FreeFactorization R w :=
  ⟨M.ι, M.parity, fun i => M.deg i + k, M.d, M.d_odd, M.d_mul_d⟩

/-- The rank-one factorization `R --a--> R{k} --b--> R` of `a b`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def rankOne (a b : R) (k : ℤ) : FreeFactorization R (a * b) where
  ι := Fin 2
  parity := ![0, 1]
  deg := ![0, k]
  d := !![0, b; a, 0]
  d_odd i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) h | simp only [Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  d_mul_d := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp only [mul_zero, mul_comm, zero_add, add_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply,
      smul_eq_mul, mul_one]

/-- The Koszul sign matrix `(-1)^{parity}`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def sign (M : FreeFactorization R w) : Matrix M.ι M.ι R :=
  Matrix.diagonal fun i => if M.parity i = 0 then 1 else -1

/-- The sign matrix squares to `1`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose.
Catalogue: qt-def-category-h-i-s-of-ext-classes-of-matrix-factorizations. -/
theorem sign_mul_sign (M : FreeFactorization R w) : M.sign * M.sign = 1 := by
  rw [sign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; split_ifs <;> simp only [mul_one, mul_neg, neg_neg]

/-- Conjugating a matrix of parity `s` by the sign matrices multiplies it by `(-1)^s`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose.
Catalogue: qt-def-category-h-i-s-of-ext-classes-of-matrix-factorizations. -/
theorem sign_mul_mul_sign (M : FreeFactorization R w) (N : FreeFactorization R w')
    (F : Matrix N.ι M.ι R) (s : ZMod 2) (hF : ∀ i j, N.parity i ≠ M.parity j + s → F i j = 0) :
    N.sign * F * M.sign = if s = 0 then F else -F := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  ext i j
  simp only [sign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : N.parity i = M.parity j + s
  · rw [h]
    rcases h2 (M.parity j) with hj | hj <;> rcases h2 s with hs | hs <;>
      simp only [hj, hs, add_zero, zero_add, one_ne_zero, ↓reduceIte, one_mul, mul_one,
        neg_mul, mul_neg, neg_neg, Matrix.neg_apply, (by decide : (1 : ZMod 2) + 1 = 0)]
  · have e := hF i j h
    split_ifs <;> simp only [e, mul_zero, zero_mul, Matrix.neg_apply, neg_zero]

/-- The differential anticommutes with the sign matrix.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose.
Catalogue: qt-def-category-h-i-s-of-ext-classes-of-matrix-factorizations. -/
theorem d_mul_sign (M : FreeFactorization R w) : M.d * M.sign = -(M.sign * M.d) := by
  have h := congrArg (M.sign * ·) (sign_mul_mul_sign M M M.d 1 M.d_odd)
  simp only [one_ne_zero, ↓reduceIte, ← Matrix.mul_assoc, sign_mul_sign, Matrix.one_mul,
    Matrix.mul_neg] at h
  exact h

/-- `sign_mul_sign`, right-associated.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose.
Catalogue: qt-def-category-h-i-s-of-ext-classes-of-matrix-factorizations. -/
theorem sign_mul_sign_mul (M : FreeFactorization R w) {κ : Type} (A : Matrix M.ι κ R) :
    M.sign * (M.sign * A) = A := by
  rw [← Matrix.mul_assoc, sign_mul_sign, Matrix.one_mul]

/-- `d_mul_sign`, right-associated.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose.
Catalogue: qt-def-category-h-i-s-of-ext-classes-of-matrix-factorizations. -/
theorem d_mul_sign_mul (M : FreeFactorization R w) {κ : Type} (A : Matrix M.ι κ R) :
    M.d * (M.sign * A) = -(M.sign * (M.d * A)) := by
  rw [← Matrix.mul_assoc, d_mul_sign, Matrix.neg_mul, Matrix.mul_assoc]

/-- The tensor product `M ⊗ N`, with `d = d_M ⊗ 1 + (-1)^{|m|} ⊗ d_N`, a factorization of
`w + w'`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def tensor (M : FreeFactorization R w) (N : FreeFactorization R w') :
    FreeFactorization R (w + w') where
  ι := M.ι × N.ι
  parity x := M.parity x.1 + N.parity x.2
  deg x := M.deg x.1 + N.deg x.2
  d := M.d ⊗ₖ (1 : Matrix N.ι N.ι R) + M.sign ⊗ₖ N.d
  d_odd x y h := by
    have e1 : (M.d ⊗ₖ (1 : Matrix N.ι N.ι R)) x y = 0 := by
      rw [Matrix.kroneckerMap_apply]
      by_cases h2 : x.2 = y.2
      · rw [M.d_odd _ _ fun h' => h (by rw [h', h2]; ring)]; simp only [zero_mul]
      · rw [Matrix.one_apply_ne h2]; simp only [mul_zero]
    have e2 : (M.sign ⊗ₖ N.d) x y = 0 := by
      rw [Matrix.kroneckerMap_apply, sign]
      by_cases h1 : x.1 = y.1
      · rw [N.d_odd _ _ fun h' => h (by rw [h1, h']; ring)]; simp only [mul_zero]
      · rw [Matrix.diagonal_apply_ne _ h1]; simp only [zero_mul]
    rw [Matrix.add_apply, e1, e2, add_zero]
  d_mul_d := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have hSS : M.sign * M.sign = 1 := by
      rw [sign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; split_ifs <;> simp only [mul_one, mul_neg, neg_neg]
    have hAS : M.d * M.sign + M.sign * M.d = 0 := by
      ext i j
      simp only [sign, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.zero_apply]
      by_cases h : M.parity i = M.parity j + 1
      · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (M.parity j) with hj | hj <;>
          simp only [h, hj, h2, ↓reduceIte, one_ne_zero, mul_one, one_mul, zero_add,
            neg_mul, mul_neg, add_neg_cancel, neg_add_cancel]
      · simp only [M.d_odd i j h, mul_ite, mul_one, mul_neg, neg_zero, ite_self, mul_zero,
          add_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, M.d_mul_d,
      N.d_mul_d, hSS, Matrix.one_mul, Matrix.mul_one]
    rw [add_assoc, ← add_assoc ((M.sign * M.d) ⊗ₖ N.d), ← Matrix.add_kronecker,
      add_comm (M.sign * M.d), hAS,
      Matrix.zero_kronecker, zero_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, add_smul]

/-- The Koszul factorization `{a, b} = ⊗ᵢ (R --aᵢ--> R{kᵢ} --bᵢ--> R)` of `∑ aᵢ bᵢ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
def koszul : (m : ℕ) → (a b : Fin m → R) → (k : Fin m → ℤ) → FreeFactorization R (∑ i, a i * b i)
  | 0, _, _, _ => ⟨Unit, 0, 0, 0, fun _ _ _ => rfl, by
    simp only [mul_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_smul]⟩
  | m + 1, a, b, k =>
    ((koszul m (Fin.init a) (Fin.init b) (Fin.init k)).tensor
      (rankOne (a (Fin.last m)) (b (Fin.last m)) (k (Fin.last m)))).congrPotential
      (Fin.sum_univ_castSucc fun i => a i * b i).symm

/-- The base change of a factorization along a ring map `f`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, p. 104, prose.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
def map {S : Type u} [CommRing S] (f : R →+* S) (M : FreeFactorization R w) :
    FreeFactorization S (f w) where
  ι := M.ι
  parity := M.parity
  deg := M.deg
  d := M.d.map f
  d_odd i j h := by rw [Matrix.map_apply, M.d_odd i j h, map_zero]
  d_mul_d := by
    rw [← Matrix.map_mul, M.d_mul_d]; ext i j
    by_cases h : i = j <;>
      simp only [h, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, map_zero]

/-- The tensor product of the factorizations `M i` along a list, of potential `∑ w i`: the
operation that joins the factorizations of the vertices of a graph, once all of them are taken over
one ring `R`. The product is nested to the right, the empty list gives the unit `R`, and the signs
are those of `tensor`; another order of the list gives an isomorphic factorization
(`FreeFactorization.tensorList_perm`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, p. 104, prose.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph.

Convention: of the passage this is the tensor product of several factorizations, over one ring. The rings `S(e)` of the edges, the factors of the loops and the homology of the graph are in `MOYGraph.gradedHomology`. -/
def tensorList {ι : Type} (w : ι → R) (M : ∀ i, FreeFactorization R (w i)) :
    (l : List ι) → FreeFactorization R (l.map w).sum
  | [] => ⟨Unit, 0, 0, 0, fun _ _ _ => rfl, by
    simp only [mul_zero, List.map_nil, List.sum_nil, zero_smul]⟩
  | i :: l => ((M i).tensor (tensorList w M l)).congrPotential
    (by rw [List.map_cons, List.sum_cons])

end FreeFactorization

namespace Polynomial






/-- The difference quotient `(p(a) - p(b)) / (a - b)`, computed by division by `X - b`.
At `a = b` its value is the derivative `p'(a)` (`Polynomial.differenceQuotient_self`).
`(a - b) * differenceQuotient p a b = p(a) - p(b)` (`Polynomial.sub_mul_differenceQuotient_eq`).
Wider than the source: `A`, the polynomial and the points are free; the source prints it within
the telescoping quotients of m = 3 with h (pp. 65-66) and m = 2 with g (p. 49, (18)-(19)).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
noncomputable def differenceQuotient {A : Type*} [CommRing A] (p : A[X]) (a b : A) : A :=
  ((p - C (p.eval b)) /ₘ (X - C b)).eval a

end Polynomial

namespace MvPolynomial

variable (k : Type u) [CommRing k]

/-- The telescoping quotients `vᵢ` of `h` between points `a`, `b`: the difference quotient in the
`i`-th slot, slots `< i` at `b`, slots `> i` at `a`, so `h(a) - h(b) = ∑ vᵢ (aᵢ - bᵢ)`.
Where `aᵢ = bᵢ` its value is the derivative in slot `i` at `aᵢ`, the other slots fixed as above
(`MvPolynomial.telescopingQuotient_of_eq`).
Identities: `MvPolynomial.telescopingQuotient_mul_sub_eq` and
`MvPolynomial.sum_telescopingQuotient_mul_sub_eq`.
Wider than the source: `A`, the polynomial, the points and `m` are free; the source prints m = 3
with h (pp. 65-66) and m = 2 with g (p. 49, (18)-(19)).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing.

See more: khovanov-rozansky-matrix-factorizations-i p.65
See more: khovanov-rozansky-matrix-factorizations-i p.64
Convention: the quotients `vᵢ` for any polynomial `h` in `m` variables and any points `a`, `b` of a `k`-algebra; the page's `v₁, v₂, v₃` are the case of its `h` with `a = (s₁, s₂, s₃)`, `b = (s₄, s₅, s₆)`, which is `KhovanovRozansky.powerSumQuotient`. Where `aᵢ = bᵢ` the value is the derivative in slot `i`. -/
noncomputable def telescopingQuotient {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m) : A :=
  (aeval (fun j => if j < i then Polynomial.C (b j) else if j = i then Polynomial.X
    else Polynomial.C (a j)) h).differenceQuotient (a i) (b i)

/-- The polynomial `h` with `h(e₁, …, e_r) = x₁^{n+1} + ⋯ + x_r^{n+1}`.
The rank `r` is free; its case r = 2 is g of pp. 48-49, with s1 = X 0 and s2 = X 1;
the source's h is r = 3.
Wider than the source: the coefficient ring `k` is more general than in the source.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
noncomputable def powerSumInElementary (r n : ℕ) : MvPolynomial (Fin r) k :=
  (esymmAlgEquiv (Fin r) k (Fintype.card_fin r)).symm
    ⟨psum (Fin r) k (n + 1), psum_isSymmetric _ _ _⟩

/-- `w(I, s) = ∑ᵢ s(i) xᵢ^{n+1}` in `R_I = k[xᵢ : i ∈ I]`.
The signs `s i` are arbitrary units of `ℤ`, one for each `i : I`; balance is not imposed.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered.
Catalogue: qt-def-polynomial-ring-r-i-and-potential-w-i-s. -/
noncomputable def orientedPotential {I : Type*} [Fintype I] (n : ℕ) (s : I → ℤˣ) :
    MvPolynomial I k :=
  ∑ i, ((s i : ℤ) : MvPolynomial I k) * X i ^ (n + 1)

/-- The weighted homogeneous submodules form a graded monoid (Mathlib's lemma
`WeightedHomogeneousSubmodule.gradedMonoid`, registered as an instance), as the category of
graded factorizations over a polynomial ring needs. -/
instance instGradedMonoidWeightedHomogeneousSubmodule {σ M : Type*} [AddCommMonoid M]
    {w : σ → M} : SetLike.GradedMonoid (weightedHomogeneousSubmodule k w) :=
  WeightedHomogeneousSubmodule.gradedMonoid

end MvPolynomial

namespace KhovanovRozansky

open MvPolynomial

variable (k : Type u) [CommRing k]

/-- `s_{i+1}` (`f = Fin.castAdd 3`) or `s_{i+4}` (`f = Fin.natAdd 3`) (1-indexed as printed;
`i : Fin 3` is 0-based): `e_{i+1}` of `x₁, x₂, x₃` (`f = Fin.castAdd 3`) or of
`x₄, x₅, x₆` (`f = Fin.natAdd 3`).
For an `f` whose image is neither `{0, 1, 2}` nor `{3, 4, 5}`, the value is no printed s_j
(`k` nontrivial).
Wider than the source: the coefficient ring `k` is more general than in the source.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
noncomputable def blockEsymm (f : Fin 3 → Fin 6) (i : Fin 3) : MvPolynomial (Fin 6) k :=
  rename f (esymm (Fin 3) k ((i : ℕ) + 1))

/-- `α_{i+1} = s_{i+1} - s_{i+4}` (1-indexed as printed; `i : Fin 3` is 0-based).
Wider than the source: the coefficient ring `k` is more general than in the source.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
noncomputable def esymmDifference (i : Fin 3) : MvPolynomial (Fin 6) k :=
  blockEsymm k (Fin.castAdd 3) i - blockEsymm k (Fin.natAdd 3) i

/-- `v_{i+1}` (1-indexed as printed; `i : Fin 3` is 0-based): the telescoping quotients of `h`
between `(s₁, s₂, s₃)` and `(s₄, s₅, s₆)`.
Wider than the source: the coefficient ring `k` is more general than in the source.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 65-66, prose.
Catalogue: qt-con-the-telescoping-symmetric-function-data-s-i-h-i-v-i-writing. -/
noncomputable def powerSumQuotient (n : ℕ) (i : Fin 3) : MvPolynomial (Fin 6) k :=
  telescopingQuotient k (powerSumInElementary k 3 n) (blockEsymm k (Fin.castAdd 3))
    (blockEsymm k (Fin.natAdd 3)) i

/-- `Υ = {(v₁, v₂, v₃), (α₁, α₂, α₃)}{-3}`, `R' --vᵢ--> R'{2i-1-n} --αᵢ--> R'` (1-indexed).
Wider than the source: the coefficient ring `k` is more general than in the source.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, pp. 66-67, prose.
Catalogue: qt-con-the-koszul-factorization. -/
noncomputable def upsilonFactorization (n : ℕ) :
    FreeFactorization (MvPolynomial (Fin 6) k)
      (∑ i, powerSumQuotient k n i * esymmDifference k i) :=
  (FreeFactorization.koszul 3 (powerSumQuotient k n) (esymmDifference k)
    fun i => 2 * (i : ℤ) + 1 - n).regrade (-3)

end KhovanovRozansky

/-- A graded free factorization of finite rank: a free factorization whose entry `d i j` is
homogeneous of degree `deg j - deg i + δ` for the family `𝒜` of homogeneous pieces (for Koszul
factorizations of `sl(n)` homology, `δ = n + 1` and every variable has degree `2`).
If `𝒜` is a grading of `R`, then `w` has degree `2δ`, unless the rank is zero. No condition on the
cohomology is asked: the source asks it of the objects of `hmf_w`, not of a factorization.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, pp. 103-104, prose.

Convention: `𝒜` is the grading of `R` and `w` is in `𝒜 (2δ)`, `δ` the source's `n + 1`; neither is a hypothesis: for any other family or potential the same data are a stated default, which is read only when `𝒜` grades `R` and `w` has degree `2δ`. -/
structure GradedFactorization {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
    (𝒜 : ℤ → σ) (δ : ℤ) (w : R) extends FreeFactorization R w where
  d_mem : ∀ i j, d i j ∈ 𝒜 (deg j - deg i + δ)

namespace GradedFactorization

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R}

/-- The matrices from `M` to `N` of parity `s` and internal degree `k`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 22, prose. -/
def homSpace (M N : GradedFactorization 𝒜 δ w) (s : ZMod 2) (k : ℤ) :
    AddSubgroup (Matrix N.ι M.ι R) where
  carrier := {F | ∀ i j, (N.parity i ≠ M.parity j + s → F i j = 0) ∧
    F i j ∈ 𝒜 (M.deg j - N.deg i + k)}
  zero_mem' i j := ⟨fun _ => rfl, zero_mem _⟩
  add_mem' hF hG i j := ⟨fun h => by simp only [Matrix.add_apply, (hF i j).1 h,
    (hG i j).1 h, add_zero],
    add_mem (hF i j).2 (hG i j).2⟩
  neg_mem' hF i j := ⟨fun h => by simp only [Matrix.neg_apply, (hF i j).1 h, neg_zero],
    neg_mem (hF i j).2⟩

/-- The matrices that commute with the differentials of `M` and `N`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 19, prose. -/
def commSubgroup (M N : GradedFactorization 𝒜 δ w) : AddSubgroup (Matrix N.ι M.ι R) where
  carrier := {F | N.d * F = F * M.d}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Matrix.mul_zero, Matrix.zero_mul]
  add_mem' {F G} (hF : N.d * F = F * M.d) (hG : N.d * G = G * M.d) :=
    show N.d * (F + G) = (F + G) * M.d by rw [Matrix.mul_add, Matrix.add_mul, hF, hG]
  neg_mem' {F} (hF : N.d * F = F * M.d) :=
    show N.d * -F = -F * M.d by rw [Matrix.mul_neg, Matrix.neg_mul, hF]

variable [SetLike.GradedMonoid 𝒜]

/-- Product of homogeneous matrices: parities and degrees add. -/
def homMul {M N P : GradedFactorization 𝒜 δ w} {s t u : ZMod 2} {k l m : ℤ} (hs : s + t = u)
    (hk : k + l = m) (G : homSpace N P s k) (F : homSpace M N t l) : homSpace M P u m :=
  ⟨G.1 * F.1, fun i j => ⟨fun h => Finset.sum_eq_zero fun x _ => by
      show G.1 i x * F.1 x j = 0
      by_cases hx : P.parity i = N.parity x + s
      · rw [(F.2 x j).1 fun h' => h (by rw [hx, h', ← hs]; ring), mul_zero]
      · rw [(G.2 i x).1 hx, zero_mul],
    sum_mem fun x _ => by
      have := SetLike.GradedMul.mul_mem (G.2 i x).2 (F.2 x j).2
      convert this using 2; omega⟩⟩

/-- Graded free factorizations of finite rank form a category: a morphism is an even matrix of
degree zero that commutes with the differentials, and composition is the matrix product. -/
instance : Category (GradedFactorization 𝒜 δ w) where
  Hom M N := ↥(homSpace M N 0 0 ⊓ commSubgroup M N)
  id M := ⟨1, fun i j => ⟨fun h => Matrix.one_apply_ne (by rintro rfl; simp only [add_zero, ne_eq,
      not_true_eq_false] at h), by
      rcases eq_or_ne i j with rfl | h
      · simpa only [sub_self, add_zero, Matrix.one_apply_eq] using
          SetLike.GradedOne.one_mem (A := 𝒜)
      · rw [Matrix.one_apply_ne h]; exact zero_mem _⟩, show M.d * 1 = 1 * M.d by
      simp only [mul_one, one_mul]⟩
  comp f g := ⟨(homMul (add_zero _) (add_zero _) ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).1,
    (homMul (add_zero _) (add_zero _) ⟨g.1, g.2.1⟩ ⟨f.1, f.2.1⟩).2,
    show _ * (g.1 * f.1) = (g.1 * f.1) * _ by
      rw [← Matrix.mul_assoc, g.2.2, Matrix.mul_assoc, f.2.2, Matrix.mul_assoc]⟩
  id_comp f := Subtype.ext (Matrix.mul_one _)
  comp_id f := Subtype.ext (Matrix.one_mul _)
  assoc f g h := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- The shift `M⟨s⟩{k}` of graded factorizations: parities are shifted by `s`, internal degrees
raised by `k`, and `d` is negated when `s = 1`; maps are unchanged.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 19, prose. -/
def twist (s : ZMod 2) (k : ℤ) : GradedFactorization 𝒜 δ w ⥤ GradedFactorization 𝒜 δ w where
  obj M := ⟨⟨M.ι, fun i => M.parity i + s, fun i => M.deg i + k, if s = 0 then M.d else -M.d,
    fun i j h => by
      have e := M.d_odd i j fun h' => h (by rw [h']; ring)
      split_ifs <;> simp only [e, Matrix.neg_apply, neg_zero],
    by split_ifs <;> simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, M.d_mul_d]⟩,
    fun i j => by
      simp only [add_sub_add_right_eq_sub]
      split_ifs
      · exact M.d_mem i j
      · exact neg_mem (M.d_mem i j)⟩
  map {M N} f := ⟨f.1, fun i j => ⟨fun h => (f.2.1 i j).1 fun h' =>
      h (show N.parity i + s = M.parity j + s + 0 by rw [h']; ring),
    show f.1 i j ∈ 𝒜 ((M.deg j + k) - (N.deg i + k) + 0) by
      rw [add_sub_add_right_eq_sub]; exact (f.2.1 i j).2⟩,
    show (if s = 0 then N.d else -N.d) * f.1 = f.1 * (if s = 0 then M.d else -M.d) by
      have hf : N.d * f.1 = f.1 * M.d := f.2.2
      split_ifs <;> simp only [Matrix.neg_mul, Matrix.mul_neg, hf]⟩
  map_id M := Subtype.ext (show (1 : Matrix M.ι M.ι R) = 1 from rfl)
  map_comp f g := Subtype.ext (show g.1 * f.1 = g.1 * f.1 from rfl)

end GradedFactorization

namespace GradedFactorization

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w w' : R}

/-- The same graded factorization, viewed as one of an equal potential.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, pp. 103-104, prose.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
def congrPotential (M : GradedFactorization 𝒜 δ w) (h : w = w') : GradedFactorization 𝒜 δ w' :=
  ⟨M.toFreeFactorization.congrPotential h, M.d_mem⟩

/-- The base change of a graded factorization along a ring map `f` sending `𝒜 j` into
`ℬ j`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, p. 104, prose.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph. -/
def map {S : Type u} [CommRing S] {τ : Type*} [SetLike τ S] {ℬ : ℤ → τ} (f : R →+* S)
    (hf : ∀ j x, x ∈ 𝒜 j → f x ∈ ℬ j) (M : GradedFactorization 𝒜 δ w) :
    GradedFactorization ℬ δ (f w) :=
  ⟨M.toFreeFactorization.map f, fun i j => hf _ _ (M.d_mem i j)⟩

/-- The graded rank-one factorization `R --a--> R{k} --b--> R`: `a` of degree `δ - k`,
`b` of degree `k + δ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, pp. 103-104, prose.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
def rankOne (a b : R) (k : ℤ) (ha : a ∈ 𝒜 (δ - k)) (hb : b ∈ 𝒜 (k + δ)) :
    GradedFactorization 𝒜 δ (a * b) where
  toFreeFactorization := FreeFactorization.rankOne a b k
  d_mem i j := by
    fin_cases i <;> fin_cases j
    · exact zero_mem _
    · simpa only [FreeFactorization.rankOne, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero] using hb
    · simpa only [FreeFactorization.rankOne, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_sub, neg_add_eq_sub] using ha
    · exact zero_mem _

/-- The tensor product of graded factorizations (internal degrees add).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, pp. 103-104, prose.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
def tensor (M : GradedFactorization 𝒜 δ w) (N : GradedFactorization 𝒜 δ w') :
    GradedFactorization 𝒜 δ (w + w') where
  toFreeFactorization := M.toFreeFactorization.tensor N.toFreeFactorization
  d_mem := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    show M.d x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + M.sign x₁ y₁ * N.d x₂ y₂ ∈
      𝒜 (M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg x₂) + δ)
    refine add_mem ?_ ?_
    · by_cases h : x₂ = y₂
      · rw [h, Matrix.one_apply_eq, mul_one]
        have e : M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg y₂) + δ = M.deg y₁ - M.deg x₁ + δ := by
          ring
        rw [e]; exact M.d_mem x₁ y₁
      · rw [Matrix.one_apply_ne h, mul_zero]; exact zero_mem _
    · by_cases h : x₁ = y₁
      · have e : M.deg y₁ + N.deg y₂ - (M.deg y₁ + N.deg x₂) + δ = N.deg y₂ - N.deg x₂ + δ := by
          ring
        rw [h, FreeFactorization.sign, Matrix.diagonal_apply_eq, e]
        split_ifs
        · rw [one_mul]; exact N.d_mem x₂ y₂
        · rw [neg_one_mul]; exact neg_mem (N.d_mem x₂ y₂)
      · rw [FreeFactorization.sign, Matrix.diagonal_apply_ne _ h, zero_mul]; exact zero_mem _

/-- The graded Koszul factorization `{a, b}` with shifts `kᵢ` (`aᵢ` of degree `δ - kᵢ`,
`bᵢ` of degree `kᵢ + δ`): `FreeFactorization.koszul`, graded as the iterated `tensor` of the
graded `rankOne` factors.
For the factorization `C_v` of a vertex with the edges `out` and `in`, `aₖ` is the polynomial
`gₖ(v)` and `bₖ` the difference of the `k`-th elementary symmetric polynomials of the two sides,
with the shift `kₖ = 2k - 1 - n`, since `deg xⱼ = 2`, `deg σₖ = 2k` and `deg w_v = 2n + 2`. §11
prints no shifts and no order of the factors. The factors here are nested to the left by
increasing index, with the signs of `FreeFactorization.tensor`, and `m = 0` gives the unit
factorization. A reordering of the factors gives an isomorphic graded factorization, with the
Koszul sign (`GradedFactorization.koszul_perm`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, pp. 103-104, prose.
Catalogue: qt-con-the-matrix-factorization-cv-assigned-to-a-vertex-of-a-moy-gr. -/
def koszul (m : ℕ) (a b : Fin m → R) (k : Fin m → ℤ) (ha : ∀ i, a i ∈ 𝒜 (δ - k i))
    (hb : ∀ i, b i ∈ 𝒜 (k i + δ)) : GradedFactorization 𝒜 δ (∑ i, a i * b i) :=
  ⟨FreeFactorization.koszul m a b k, by
    induction m with
    | zero => exact fun _ _ => zero_mem _
    | succ m ih =>
      exact (tensor ⟨FreeFactorization.koszul m (Fin.init a) (Fin.init b) (Fin.init k),
        ih (Fin.init a) (Fin.init b) (Fin.init k) (fun _ => ha _) (fun _ => hb _)⟩
        (rankOne _ _ _ (ha (Fin.last m)) (hb (Fin.last m)))).d_mem⟩

/-- The graded tensor product of the factorizations `M i` along a list:
`FreeFactorization.tensorList`, graded as the iterated `tensor`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §11, p. 104, prose.
Catalogue: qt-def-matrix-factorization-homology-of-a-moy-graph.

Convention: of the passage this is the tensor product of several factorizations, over one ring. The rings `S(e)` of the edges, the factors of the loops and the homology of the graph are in `MOYGraph.gradedHomology`. -/
def tensorList {ι : Type} (w : ι → R) (M : ∀ i, GradedFactorization 𝒜 δ (w i)) (l : List ι) :
    GradedFactorization 𝒜 δ (l.map w).sum :=
  ⟨FreeFactorization.tensorList w (fun i => (M i).toFreeFactorization) l, by
    induction l with
    | nil => exact fun _ _ => zero_mem _
    | cons i l ih => exact ((M i).tensor ⟨_, ih⟩).d_mem⟩

end GradedFactorization
