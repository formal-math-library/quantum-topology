/-
Plane algebraic sets, upper triangular matrices of SL(2) and the eigenvalue pairs of some explicit
groups: the lemmas behind the tests of the A-polynomial.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.AlgebraicSet.PlaneCurve
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Lemmas.Knot.TubeLoops
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples for the A-polynomial

The lemmas behind the tests of the A-polynomial, in six parts: zero sets and Zariski closures of
some explicit subsets of the complex plane; upper triangular matrices in the special linear group
of degree two; the eigenvalue pairs of the representations of the trivial group, the infinite
cyclic group and the free abelian group of rank two; the group `⟨x, y | x ^ 2 = y ^ 3⟩` of the
trefoil knot,
with its eigenvalue pairs for an arbitrary meridian and the polynomial that cuts out their closure;
the group of the figure-eight knot, with its eigenvalue pairs and the polynomial that cuts out
their closure;
and the trefoil knot `T(2, 3)` in the 3-sphere, with the meridian and the preferred longitude of
one of its tubes.
-/

section

/-!
## Plane algebraic sets over the complex numbers

Facts about `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal` in the complex plane that
serve the tests of the A-polynomial: the Zariski closures of a punctured line and of the
complement of the axes, and the polynomials `X 0 - 1` and `X 0 - X 1`.
-/

open MvPolynomial

namespace PlaneLocus

/-- A polynomial in two variables that vanishes at the points `(f t, g t)` of a polynomial curve
for all `t ≠ 0` vanishes at `(f t, g t)` for all `t`. -/
theorem aeval_eq_zero_of_forall_ne_zero {p : MvPolynomial (Fin 2) ℂ} (f g : Polynomial ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → aeval ![f.eval t, g.eval t] p = 0) (t : ℂ) :
    aeval ![f.eval t, g.eval t] p = 0 := by
  have key : ∀ s : ℂ, Polynomial.eval s (aeval ![f, g] p) = aeval ![f.eval s, g.eval s] p := by
    intro s
    have h1 : (Polynomial.evalRingHom s).comp
        (aeval ![f, g] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom
        = (aeval ![f.eval s, g.eval s] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        fin_cases i <;> simp
    exact congrArg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ => f p) h1
  have hq : aeval ![f, g] p = (0 : Polynomial ℂ) := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs' : s ≠ 0 := hs
    show Polynomial.IsRoot _ s
    rw [Polynomial.IsRoot, key]
    exact h s hs'
  rw [← key, hq, Polynomial.eval_zero]

/-- The zero set of `X 0 - 1` is the line of the points with first coordinate one. -/
theorem zeroLocus_span_X_sub_one :
    zeroLocus ℂ (Ideal.span {(X 0 - 1 : MvPolynomial (Fin 2) ℂ)}) = {x | x 0 = 1} := by
  ext x
  rw [zeroLocus_span]
  simp [sub_eq_zero]

/-- A point of the plane is the pair of its coordinates. -/
theorem eq_cons (x : Fin 2 → ℂ) : x = ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

/-- The Zariski closure of the line `x 0 = 1` without its point on the axis `x 1 = 0` is the whole
line. -/
theorem zeroLocus_vanishingIdeal_puncturedLine :
    zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 ≠ 0}) = {x | x 0 = 1} := by
  ext y
  constructor
  · intro hy
    have h1 : (X 0 - 1 : MvPolynomial (Fin 2) ℂ) ∈
        vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 ≠ 0} := by
      rw [mem_vanishingIdeal_iff]
      rintro x ⟨hx, -⟩
      simp [hx]
    have h2 := hy _ h1
    simpa [sub_eq_zero] using h2
  · intro hy p hp
    have hy0 : y 0 = 1 := hy
    rw [mem_vanishingIdeal_iff] at hp
    have h3 := aeval_eq_zero_of_forall_ne_zero (p := p) (Polynomial.C 1) Polynomial.X
      (fun t ht => by
        rw [Polynomial.eval_C, Polynomial.eval_X]
        exact hp ![1, t] ⟨by simp, by simpa using ht⟩) (y 1)
    rw [Polynomial.eval_C, Polynomial.eval_X] at h3
    rw [eq_cons y, hy0]
    exact h3

/-- The zero set of `X 0 - X 1` is the diagonal. -/
theorem zeroLocus_span_X_sub_X :
    zeroLocus ℂ (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) ℂ)}) = {x | x 0 = x 1} := by
  ext x
  rw [zeroLocus_span]
  simp [sub_eq_zero]

/-- The Zariski closure of the diagonal without the origin is the whole diagonal. -/
theorem zeroLocus_vanishingIdeal_puncturedDiagonal :
    zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = x 1 ∧ x 1 ≠ 0}) = {x | x 0 = x 1} := by
  ext y
  constructor
  · intro hy
    have h1 : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ∈
        vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = x 1 ∧ x 1 ≠ 0} := by
      rw [mem_vanishingIdeal_iff]
      rintro x ⟨hx, -⟩
      simp [hx]
    have h2 := hy _ h1
    simpa [sub_eq_zero] using h2
  · intro hy p hp
    have hy0 : y 0 = y 1 := hy
    rw [mem_vanishingIdeal_iff] at hp
    have h3 := aeval_eq_zero_of_forall_ne_zero (p := p) Polynomial.X Polynomial.X
      (fun t ht => by
        rw [Polynomial.eval_X]
        exact hp ![t, t] ⟨by simp, by simpa using ht⟩) (y 1)
    rw [Polynomial.eval_X] at h3
    rw [eq_cons y, hy0]
    exact h3

/-- Only the zero polynomial vanishes at all points of the plane with both coordinates different
from zero. -/
theorem vanishingIdeal_torus :
    vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0} = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [mem_vanishingIdeal_iff] at hp
  have h1 : X 0 * X 1 * p ∈ vanishingIdeal ℂ (Set.univ : Set (Fin 2 → ℂ)) := by
    rw [mem_vanishingIdeal_iff]
    intro x _
    by_cases h0 : x 0 = 0
    · simp [h0]
    by_cases h1 : x 1 = 0
    · simp [h1]
    rw [map_mul, hp x ⟨h0, h1⟩, mul_zero]
  rw [vanishingIdeal_univ, Ideal.mem_bot] at h1
  rw [Ideal.mem_bot]
  have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  exact (mul_eq_zero.1 h1).resolve_left h2

/-- The Zariski closure of the set of the points of the plane with both coordinates different
from zero is the whole plane. -/
theorem zeroLocus_vanishingIdeal_torus :
    zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0}) = Set.univ := by
  rw [vanishingIdeal_torus]
  ext x
  simp

/-- An integer polynomial that takes the value `1` or `-1` at some integer point is primitive. -/
theorem isUnit_of_C_dvd_of_isUnit_eval {P : MvPolynomial (Fin 2) ℤ} (x : Fin 2 → ℤ)
    (hx : IsUnit (eval x P)) {d : ℤ} (h : C d ∣ P) : IsUnit d := by
  have h1 := map_dvd (eval x) h
  rw [eval_C] at h1
  exact isUnit_of_dvd_unit h1 hx

/-- The polynomial `X 0 - 1` over the integers is primitive. -/
theorem isUnit_of_C_dvd_X_sub_one {d : ℤ} (h : C d ∣ (X 0 - 1 : MvPolynomial (Fin 2) ℤ)) :
    IsUnit d :=
  isUnit_of_C_dvd_of_isUnit_eval ![2, 0] (by simp) h

/-- The polynomial `X 0 - 1` with integer coefficients, read over the complex numbers. -/
theorem map_X_sub_one :
    map (Int.castRingHom ℂ) (X 0 - 1 : MvPolynomial (Fin 2) ℤ) = X 0 - 1 := by
  simp

/-- A polynomial of total degree at most one in which some variable has coefficient one is
irreducible. -/
theorem irreducible_of_coeff_single_eq_one {p : MvPolynomial (Fin 2) ℂ} (hdeg : p.totalDegree ≤ 1)
    (i : Fin 2) (hc : coeff (Finsupp.single i 1) p = 1) : Irreducible p := by
  have hmem : Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff, hc]
    exact one_ne_zero
  have hge : 1 ≤ p.totalDegree := by
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_single_index rfl] at h
  apply irreducible_of_totalDegree_eq_one (le_antisymm hdeg hge)
  intro x hx
  have h1 := hx (Finsupp.single i 1)
  rw [hc] at h1
  exact isUnit_of_dvd_one h1

/-- The unit exponent vectors are not zero. -/
theorem zero_ne_single (i : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
  intro h0
  have := DFunLike.congr_fun h0 i
  simp at this

/-- The polynomial `X 0 - 1` over the complex numbers is irreducible. -/
theorem irreducible_X_sub_one : Irreducible (X 0 - 1 : MvPolynomial (Fin 2) ℂ) := by
  refine irreducible_of_coeff_single_eq_one ?_ 0 ?_
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact max_le le_rfl (Nat.zero_le _)
  · rw [coeff_sub, coeff_one, if_neg (zero_ne_single 0), sub_zero, coeff_X, if_pos rfl]

/-- The polynomial `X 0 - X 1` over the complex numbers is irreducible. -/
theorem irreducible_X_sub_X : Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) := by
  refine irreducible_of_coeff_single_eq_one ?_ 0 ?_
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    exact max_le le_rfl le_rfl
  · have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h0
      have := DFunLike.congr_fun h0 0
      simp at this
    rw [coeff_sub, coeff_X, if_pos rfl, coeff_X, if_neg hne, sub_zero]

/-- The polynomial `X 0 - X 1` over the complex numbers has no repeated factor. -/
theorem squarefree_X_sub_X : Squarefree (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) :=
  irreducible_X_sub_X.squarefree

/-- The polynomial `X 0 - X 1` over the integers is primitive. -/
theorem isUnit_of_C_dvd_X_sub_X {d : ℤ} (h : C d ∣ (X 0 - X 1 : MvPolynomial (Fin 2) ℤ)) :
    IsUnit d :=
  isUnit_of_C_dvd_of_isUnit_eval ![1, 0] (by simp) h

/-- The polynomial `X 0 - X 1` with integer coefficients, read over the complex numbers. -/
theorem map_X_sub_X :
    map (Int.castRingHom ℂ) (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) = X 0 - X 1 := by
  simp

/-- The polynomial `X 0 - 1` over the complex numbers has no repeated factor. -/
theorem squarefree_X_sub_one : Squarefree (X 0 - 1 : MvPolynomial (Fin 2) ℂ) :=
  irreducible_X_sub_one.squarefree

end PlaneLocus


end

section

/-!
## Upper triangular matrices in `SL₂`

A matrix `A` of `SL₂(K)` is upper triangular when its entry `A 1 0` vanishes; then `e₁` is an
eigenvector and its eigenvalue is the upper left entry `A 0 0`.  On upper triangular matrices the
upper left entry is multiplicative and never zero.  A matrix with a given eigenvector is conjugate
to an upper triangular one whose upper left entry is the eigenvalue.  These facts serve the tests
of the eigenvalue set of a group with two marked elements.
-/

open Matrix

namespace SL2Triangular

variable {K : Type*} [Field K]

/-- The entries of a product of two matrices of `SL₂`. -/
theorem coe_mul_apply (A B : SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant of a matrix of `SL₂`, written with its entries, is one. -/
theorem det_eq (P : SpecialLinearGroup (Fin 2) K) : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
  have hdet := P.det_coe
  rw [Matrix.det_fin_two] at hdet
  exact hdet

/-- The upper left entry of the inverse is the lower right entry. -/
theorem inv_apply_zero_zero (A : SpecialLinearGroup (Fin 2) K) : A⁻¹ 0 0 = A 1 1 := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

/-- The upper right entry of the inverse is the opposite of the upper right entry. -/
theorem inv_apply_zero_one (A : SpecialLinearGroup (Fin 2) K) : A⁻¹ 0 1 = -A 0 1 := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

/-- The lower left entry of the inverse is the opposite of the lower left entry. -/
theorem inv_apply_one_zero (A : SpecialLinearGroup (Fin 2) K) : A⁻¹ 1 0 = -A 1 0 := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

/-- The lower right entry of the inverse is the upper left entry. -/
theorem inv_apply_one_one (A : SpecialLinearGroup (Fin 2) K) : A⁻¹ 1 1 = A 0 0 := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

/-- The product of two upper triangular matrices is upper triangular. -/
theorem mul_apply_one_zero {A B : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0)
    (hB : B 1 0 = 0) : (A * B) 1 0 = 0 := by
  rw [coe_mul_apply, hA, hB, zero_mul, mul_zero, add_zero]

/-- The upper left entry of a product with an upper triangular second factor is the product of
the upper left entries. -/
theorem mul_apply_zero_zero (A : SpecialLinearGroup (Fin 2) K) {B : SpecialLinearGroup (Fin 2) K}
    (hB : B 1 0 = 0) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [coe_mul_apply, hB, mul_zero, add_zero]

/-- The diagonal entries of an upper triangular matrix of `SL₂` are inverse to each other. -/
theorem apply_zero_zero_mul_apply_one_one {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) :
    A 0 0 * A 1 1 = 1 := by
  have h := det_eq A
  rw [hA, mul_zero, sub_zero] at h
  exact h

/-- The upper left entry of an upper triangular matrix of `SL₂` is not zero. -/
theorem apply_zero_zero_ne_zero {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) :
    A 0 0 ≠ 0 := by
  intro h
  have h1 := apply_zero_zero_mul_apply_one_one hA
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The inverse of an upper triangular matrix is upper triangular. -/
theorem inv_apply_one_zero_eq_zero {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) :
    A⁻¹ 1 0 = 0 := by
  rw [inv_apply_one_zero, hA, neg_zero]

/-- The upper left entry of the inverse of an upper triangular matrix of `SL₂` is the inverse of
its upper left entry. -/
theorem inv_apply_zero_zero_eq_inv {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  rw [inv_apply_zero_zero]
  exact eq_inv_of_mul_eq_one_right (apply_zero_zero_mul_apply_one_one hA)

/-- A power of an upper triangular matrix is upper triangular, with upper left entry the power of
the upper left entry. -/
theorem pow_apply {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) (n : ℕ) :
    (A ^ n) 1 0 = 0 ∧ (A ^ n) 0 0 = A 0 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ⟨mul_apply_one_zero ih.1 hA, by rw [mul_apply_zero_zero _ hA, ih.2, pow_succ]⟩

/-- An integer power of an upper triangular matrix is upper triangular, with upper left entry the
power of the upper left entry. -/
theorem zpow_apply {A : SpecialLinearGroup (Fin 2) K} (hA : A 1 0 = 0) (n : ℤ) :
    (A ^ n) 1 0 = 0 ∧ (A ^ n) 0 0 = A 0 0 ^ n := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact pow_apply hA n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have h := pow_apply hA (n + 1)
    exact ⟨inv_apply_one_zero_eq_zero h.1, by rw [inv_apply_zero_zero_eq_inv h.1, h.2]⟩

/-- The diagonal matrix with entries `u` and `u⁻¹`. -/
def diagMat (u : Kˣ) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![(u : K), 0; 0, ((u⁻¹ : Kˣ) : K)], by simp [Matrix.det_fin_two]⟩

/-- The upper left entry of `diagMat u` is `u`. -/
theorem diagMat_apply_zero_zero (u : Kˣ) : diagMat u 0 0 = (u : K) := rfl

/-- The upper right entry of `diagMat u` is zero. -/
theorem diagMat_apply_zero_one (u : Kˣ) : diagMat u 0 1 = 0 := rfl

/-- The lower left entry of `diagMat u` is zero. -/
theorem diagMat_apply_one_zero (u : Kˣ) : diagMat u 1 0 = 0 := rfl

/-- The lower right entry of `diagMat u` is `u⁻¹`. -/
theorem diagMat_apply_one_one (u : Kˣ) : diagMat u 1 1 = ((u⁻¹ : Kˣ) : K) := rfl

/-- The diagonal matrices with entries `u` and `u⁻¹`, as a homomorphism from the units of the
field to `SL₂`. -/
def diag : Kˣ →* SpecialLinearGroup (Fin 2) K where
  toFun := diagMat
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply_zero_zero, diagMat_apply_zero_one, diagMat_apply_one_zero,
        diagMat_apply_one_one]
  map_mul' u v := by
    ext i j
    rw [coe_mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [diagMat_apply_zero_zero, diagMat_apply_zero_one, diagMat_apply_one_zero,
        diagMat_apply_one_one, mul_comm]

/-- The matrix `diag u` is upper triangular. -/
theorem diag_apply_one_zero (u : Kˣ) : diag u 1 0 = 0 := rfl

/-- The upper left entry of `diag u` is `u`. -/
theorem diag_apply_zero_zero (u : Kˣ) : diag u 0 0 = (u : K) := rfl

/-- Every non-zero vector is the first column of a matrix of determinant one. -/
theorem exists_first_column (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ P : SpecialLinearGroup (Fin 2) K, P 0 0 = x ∧ P 1 0 = y := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (not_not.2 hy)
    exact ⟨⟨!![x, 0; y, x⁻¹], by simp [Matrix.det_fin_two, hx]⟩, rfl, rfl⟩
  · exact ⟨⟨!![x, -y⁻¹; y, 0], by simp [Matrix.det_fin_two, hy]⟩, rfl, rfl⟩

/-- If the first column of `P` is an eigenvector of `A` with eigenvalue `a`, then `P⁻¹ * A * P`
is upper triangular with upper left entry `a`. -/
theorem conj_apply_of_eigenvector (A P : SpecialLinearGroup (Fin 2) K) (a : K)
    (h0 : A 0 0 * P 0 0 + A 0 1 * P 1 0 = a * P 0 0)
    (h1 : A 1 0 * P 0 0 + A 1 1 * P 1 0 = a * P 1 0) :
    (P⁻¹ * A * P) 1 0 = 0 ∧ (P⁻¹ * A * P) 0 0 = a := by
  have hdet := det_eq P
  constructor
  · rw [coe_mul_apply, coe_mul_apply, coe_mul_apply, inv_apply_one_zero, inv_apply_one_one]
    linear_combination (-(P 1 0)) * h0 + P 0 0 * h1
  · rw [coe_mul_apply, coe_mul_apply, coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one]
    linear_combination P 1 1 * h0 - P 0 1 * h1 + a * hdet

end SL2Triangular


end

section

/-!
## Parts of dimension one, and eigenvalue pairs of abelian groups

The parts of dimension one of the Zariski closures of a punctured line, of the complement of the
axes and of a point in the complex plane, and the pairs of upper left entries of upper triangular
images of two marked elements under the representations in `SL₂(ℂ)` of the infinite cyclic group
and of the free abelian group of rank two.  Everything is stated over Mathlib and the part of pure
dimension `d`, so that it applies to the eigenvalue set whatever name it carries.
-/

open Matrix MvPolynomial

namespace PlaneLocus

/-- The polynomial `X 0 - 1` over the complex numbers is not zero. -/
theorem X_sub_one_ne_zero : (X 0 - 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
  irreducible_X_sub_one.ne_zero

/-- The part of dimension one of the Zariski closure of the punctured line `x 0 = 1`, `x 1 ≠ 0`
is the zero set of `X 0 - 1`. -/
theorem purePart_one_puncturedLine :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 ≠ 0})) =
      zeroLocus ℂ (Ideal.span {(X 0 - 1 : MvPolynomial (Fin 2) ℂ)}) := by
  rw [zeroLocus_vanishingIdeal_puncturedLine, ← zeroLocus_span_X_sub_one,
    purePart_one_zeroLocus_span_singleton X_sub_one_ne_zero]

/-- The polynomial `X 0 - X 1` over the complex numbers is not zero. -/
theorem X_sub_X_ne_zero : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
  irreducible_X_sub_X.ne_zero

/-- The part of dimension one of the Zariski closure of the diagonal without the origin is the
zero set of `X 0 - X 1`. -/
theorem purePart_one_puncturedDiagonal :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = x 1 ∧ x 1 ≠ 0})) =
      zeroLocus ℂ (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) ℂ)}) := by
  rw [zeroLocus_vanishingIdeal_puncturedDiagonal, ← zeroLocus_span_X_sub_X,
    purePart_one_zeroLocus_span_singleton X_sub_X_ne_zero]

/-- The Zariski closure of the complement of the axes has no part of dimension one. -/
theorem purePart_one_torus :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ x 1 ≠ 0})) = ∅ := by
  rw [zeroLocus_vanishingIdeal_torus, purePart_univ_of_ne_two (by norm_num)]

/-- The set of the points with both coordinates one is a single point. -/
theorem setOf_eq_one_eq_singleton :
    {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 = 1} = {![1, 1]} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rw [eq_cons x, h0, h1]
  · rintro rfl
    simp

/-- A point is Zariski closed. -/
theorem zeroLocus_vanishingIdeal_point :
    zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 = 1}) =
      {x | x 0 = 1 ∧ x 1 = 1} := by
  rw [setOf_eq_one_eq_singleton, zeroLocus_vanishingIdeal_singleton]

/-- The Zariski closure of a point has no part of dimension one. -/
theorem purePart_one_point :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ {x : Fin 2 → ℂ | x 0 = 1 ∧ x 1 = 1})) = ∅ := by
  rw [purePart_zeroLocus_vanishingIdeal, setOf_eq_one_eq_singleton,
    purePart_singleton_of_ne_zero _ one_ne_zero]

/-- The constant polynomial one has no zero. -/
theorem zeroLocus_span_one :
    zeroLocus ℂ (Ideal.span {(1 : MvPolynomial (Fin 2) ℂ)}) = ∅ := by
  ext x
  rw [zeroLocus_span]
  simp

end PlaneLocus

namespace SL2Triangular

/-- The pairs of upper left entries of the image of the unit element, taken twice, under the
representations of a group: only the pair `(1, 1)` occurs. -/
theorem exists_hom_one_one_iff (G : Type*) [Group G] (x : Fin 2 → ℂ) :
    (∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ 1) 1 0 = 0 ∧ (ρ 1) 1 0 = 0 ∧ (ρ 1) 0 0 = x 0 ∧ (ρ 1) 0 0 = x 1) ↔
      x 0 = 1 ∧ x 1 = 1 := by
  constructor
  · rintro ⟨ρ, -, -, h3, h4⟩
    rw [map_one] at h3 h4
    exact ⟨h3.symm.trans (by simp), h4.symm.trans (by simp)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨1, by simp, by simp, by simp [h0], by simp [h1]⟩

/-- The pairs of upper left entries of the images of the unit element and of a generator under
the representations of the infinite cyclic group that make both upper triangular: the first
entry is one and the second is any non-zero number. -/
theorem exists_hom_int_iff (x : Fin 2 → ℂ) :
    (∃ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ 1) 1 0 = 0 ∧ (ρ (Multiplicative.ofAdd 1)) 1 0 = 0 ∧ (ρ 1) 0 0 = x 0 ∧
        (ρ (Multiplicative.ofAdd 1)) 0 0 = x 1) ↔ x 0 = 1 ∧ x 1 ≠ 0 := by
  constructor
  · rintro ⟨ρ, -, h2, h3, h4⟩
    rw [map_one] at h3
    exact ⟨h3.symm.trans (by simp), h4 ▸ apply_zero_zero_ne_zero h2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨diag.comp (zpowersHom ℂˣ (Units.mk0 (x 1) h1)), ?_, ?_, ?_, ?_⟩
    · rw [map_one]; simp
    · exact diag_apply_one_zero _
    · rw [map_one]; simp [h0]
    · simp [diag_apply_zero_zero]

/-- The pairs of upper left entries of the image of a generator, taken twice, under the
representations of the infinite cyclic group that make it upper triangular: the two entries are
equal and not zero. -/
theorem exists_hom_int_self_iff (x : Fin 2 → ℂ) :
    (∃ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ (Multiplicative.ofAdd 1)) 1 0 = 0 ∧ (ρ (Multiplicative.ofAdd 1)) 1 0 = 0 ∧
        (ρ (Multiplicative.ofAdd 1)) 0 0 = x 0 ∧ (ρ (Multiplicative.ofAdd 1)) 0 0 = x 1) ↔
      x 0 = x 1 ∧ x 1 ≠ 0 := by
  constructor
  · rintro ⟨ρ, -, h2, h3, h4⟩
    exact ⟨h3.symm.trans h4, h4 ▸ apply_zero_zero_ne_zero h2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨diag.comp (zpowersHom ℂˣ (Units.mk0 (x 1) h1)), ?_, ?_, ?_, ?_⟩
    · exact diag_apply_one_zero _
    · exact diag_apply_one_zero _
    · simp [diag_apply_zero_zero, h0]
    · simp [diag_apply_zero_zero]

/-- The pairs of upper left entries of the images of the two generators under the representations
of the free abelian group of rank two that make both upper triangular: any two non-zero
numbers. -/
theorem exists_hom_int_prod_int_iff (x : Fin 2 → ℂ) :
    (∃ ρ : Multiplicative ℤ × Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ (Multiplicative.ofAdd 1, 1)) 1 0 = 0 ∧ (ρ (1, Multiplicative.ofAdd 1)) 1 0 = 0 ∧
        (ρ (Multiplicative.ofAdd 1, 1)) 0 0 = x 0 ∧ (ρ (1, Multiplicative.ofAdd 1)) 0 0 = x 1) ↔
      x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    exact ⟨h3 ▸ apply_zero_zero_ne_zero h1, h4 ▸ apply_zero_zero_ne_zero h2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨diag.comp ((zpowersHom ℂˣ (Units.mk0 (x 0) h0)).coprod
      (zpowersHom ℂˣ (Units.mk0 (x 1) h1))), ?_, ?_, ?_, ?_⟩
    · exact diag_apply_one_zero _
    · exact diag_apply_one_zero _
    · simp [diag_apply_zero_zero]
    · simp [diag_apply_zero_zero]

end SL2Triangular


end

section

/-!
## The trefoil group and its eigenvalue curve

The group of the trefoil knot has the presentation `⟨x, y | x ^ 2 = y ^ 3⟩`.  Its abelianisation
is infinite cyclic, with `x ↦ 3` and `y ↦ 2`, and `x ^ 2` is central.  For an element `g` of
abelianisation `1`, such as the meridian `y⁻¹ * x`, the element `x ^ 2 * g⁻¹ ^ 6` commutes with
`g` and has abelianisation `0`: it is the longitude when `g` is a meridian.  This part determines
the pairs `(l, m)` of upper left entries of upper triangular images of `x ^ 2 * g⁻¹ ^ 6` and `g`
under the representations of this group in `SL₂(ℂ)`: they are the points with `m ≠ 0` of the two
curves `l = 1` and `l * m ^ 6 = -1`.

* If a representation does not send `x ^ 2` to `-1`, then the images of `x` and `y` commute or are
  both upper triangular, the upper left entry factors through the abelianisation, and `l = 1`.
  If it sends `x ^ 2` to `-1`, then `l * m ^ 6 = -1`.
* The points of the line `l = 1` come from the representations through the abelianisation.
* The points of the curve come from the family `x ↦ (i, 0; 0, -i)`,
  `y ↦ (s, 1; -(s ^ 2 - s + 1), 1 - s)` with parameter `s`: the trace of the image of `g` is a
  polynomial in `s`, which takes the two different values `± i (1 - 2 ω)` at the two roots `ω`
  and `1 - ω` of `s ^ 2 - s + 1`, where the representation is upper triangular; so it takes every
  value, in particular `m + m⁻¹`.

The part also gives the facts about the polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` that the
tests of the A-polynomial need.  Everything is stated over Mathlib, without the eigenvalue set.
-/

open Matrix MvPolynomial

namespace SL2Triangular

variable {K : Type*} [Field K]

/-- A matrix that commutes with an upper triangular matrix `Z` of `SL₂` which is not `±1` is
upper triangular. -/
theorem apply_one_zero_eq_zero_of_commute {A Z : SpecialLinearGroup (Fin 2) K} (hZ : Z 1 0 = 0)
    (hc : A * Z = Z * A) (h : Z 0 0 ≠ Z 1 1 ∨ Z 0 1 ≠ 0) : A 1 0 = 0 := by
  have h00 : (A * Z) 0 0 = (Z * A) 0 0 := by rw [hc]
  have h10 : (A * Z) 1 0 = (Z * A) 1 0 := by rw [hc]
  rw [coe_mul_apply, coe_mul_apply, hZ] at h00 h10
  rcases h with h | h
  · have h1 : A 1 0 * (Z 0 0 - Z 1 1) = 0 := by linear_combination h10
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 h)
  · have h1 : Z 0 1 * A 1 0 = 0 := by linear_combination -h00
    exact (mul_eq_zero.1 h1).resolve_left h

/-- A homomorphism to `SL₂` with upper triangular values gives the character of the upper left
entries. -/
def upperLeft {G : Type*} [Group G] (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (h : ∀ g, (ρ g) 1 0 = 0) : G →* Kˣ where
  toFun g := Units.mk0 ((ρ g) 0 0) (apply_zero_zero_ne_zero (h g))
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    simp [mul_apply_zero_zero _ (h b)]

theorem coe_upperLeft {G : Type*} [Group G] (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (h : ∀ g, (ρ g) 1 0 = 0) (g : G) : (upperLeft ρ h g : K) = (ρ g) 0 0 := rfl

/-- A matrix of `SL₂` whose trace is `a + a⁻¹` is conjugate to an upper triangular matrix with
upper left entry `a`. -/
theorem exists_conj_of_trace (A : SpecialLinearGroup (Fin 2) K) {a : K} (ha : a ≠ 0)
    (htr : A 0 0 + A 1 1 = a + a⁻¹) :
    ∃ P : SpecialLinearGroup (Fin 2) K, (P⁻¹ * A * P) 1 0 = 0 ∧ (P⁻¹ * A * P) 0 0 = a := by
  have hdet := det_eq A
  have hq : a * (A 0 0 + A 1 1) = a ^ 2 + 1 := by
    rw [htr]
    field_simp
  by_cases h1 : A 0 1 ≠ 0 ∨ a - A 0 0 ≠ 0
  · obtain ⟨P, hP0, hP1⟩ := exists_first_column _ _ h1
    refine ⟨P, conj_apply_of_eigenvector A P a ?_ ?_⟩
    · rw [hP0, hP1]
      ring
    · rw [hP0, hP1]
      linear_combination hq - hdet
  · by_cases h2 : a - A 1 1 ≠ 0 ∨ A 1 0 ≠ 0
    · obtain ⟨P, hP0, hP1⟩ := exists_first_column _ _ h2
      refine ⟨P, conj_apply_of_eigenvector A P a ?_ ?_⟩
      · rw [hP0, hP1]
        linear_combination hq - hdet
      · rw [hP0, hP1]
        ring
    · simp only [not_or, not_not] at h1 h2
      obtain ⟨P, hP0, hP1⟩ := exists_first_column (1 : K) 0 (Or.inl one_ne_zero)
      refine ⟨P, conj_apply_of_eigenvector A P a ?_ ?_⟩
      · rw [hP0, hP1]
        linear_combination -h1.2
      · rw [hP0, hP1, h2.2]
        ring

/-- A matrix of `SL₂` whose square is the identity commutes with every matrix, when `2 ≠ 0`. -/
theorem commute_of_sq_eq_one (h2 : (2 : K) ≠ 0) {X : SpecialLinearGroup (Fin 2) K}
    (hX : X ^ 2 = 1) (Y : SpecialLinearGroup (Fin 2) K) : Commute X Y := by
  have hinv : X⁻¹ = X := by
    rw [inv_eq_iff_mul_eq_one, ← pow_two, hX]
  have h01 : X 0 1 = 0 := by
    have h := inv_apply_zero_one X
    rw [hinv] at h
    have h3 : (2 : K) * X 0 1 = 0 := by linear_combination h
    exact (mul_eq_zero.1 h3).resolve_left h2
  have h10 : X 1 0 = 0 := by
    have h := inv_apply_one_zero X
    rw [hinv] at h
    have h3 : (2 : K) * X 1 0 = 0 := by linear_combination h
    exact (mul_eq_zero.1 h3).resolve_left h2
  have h11 : X 1 1 = X 0 0 := by
    have h := inv_apply_zero_zero X
    rw [hinv] at h
    exact h.symm
  show X * Y = Y * X
  ext i j
  rw [coe_mul_apply, coe_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h11, mul_comm]

/-- There is a complex number `ω` with `ω ^ 2 - ω + 1 = 0`, a primitive sixth root of unity. -/
theorem exists_omega : ∃ ω : ℂ, ω ^ 2 - ω + 1 = 0 := by
  refine ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, ?_⟩
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [pow_two]
    nlinarith
  · simp [pow_two]
    ring

/-- Conjugate matrices of `SL₂` have the same trace. -/
theorem conj_trace (X A : SpecialLinearGroup (Fin 2) K) :
    (X * A * X⁻¹) 0 0 + (X * A * X⁻¹) 1 1 = A 0 0 + A 1 1 := by
  have hdet := det_eq X
  simp only [coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one, inv_apply_one_zero,
    inv_apply_one_one]
  linear_combination (A 0 0 + A 1 1) * hdet

/-- A homomorphism from a presented group to `SL₂` that is upper triangular on the generators is
upper triangular on every element. -/
theorem apply_one_zero_of_forall_of {ι : Type*} {rels : Set (FreeGroup ι)}
    (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin 2) K)
    (h : ∀ i, (ρ (PresentedGroup.of i)) 1 0 = 0) (g : PresentedGroup rels) : (ρ g) 1 0 = 0 := by
  have hmem : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : ι → PresentedGroup rels)) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hmem using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact h i
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_apply_one_zero ha hb
  | inv a _ ha =>
    rw [map_inv]
    exact inv_apply_one_zero_eq_zero ha

end SL2Triangular

namespace TrefoilPresentation

open SL2Triangular

/-- The relator `x ^ 2 * (y ^ 3)⁻¹` on two generators `x = of 0` and `y = of 1`. -/
def relator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹

/-- The group `⟨x, y | x ^ 2 = y ^ 3⟩`, a presentation of the group of the trefoil knot. -/
abbrev Grp : Type :=
  PresentedGroup ({relator} : Set (FreeGroup (Fin 2)))

/-- The generator `x` of the trefoil group. -/
def x : Grp := PresentedGroup.of 0

/-- The generator `y` of the trefoil group. -/
def y : Grp := PresentedGroup.of 1

/-- The meridian `y⁻¹ * x` of the trefoil group. -/
def meridian : Grp := y⁻¹ * x

/-- The longitude `x ^ 2 * meridian⁻¹ ^ 6` of the trefoil group. -/
def longitude : Grp := x ^ 2 * meridian⁻¹ ^ 6

/-- The defining relation `x ^ 2 = y ^ 3`. -/
theorem x_sq_eq_y_cube : x ^ 2 = y ^ 3 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := ({relator} : Set (FreeGroup (Fin 2)))) (x := FreeGroup.of 0 ^ 2)
    (y := FreeGroup.of 1 ^ 3) (Set.mem_singleton _)
  rw [map_pow, map_pow] at h
  exact h

/-- The homomorphism from the trefoil group to a group `H` that sends `x` to `a` and `y` to `b`,
for `a ^ 2 = b ^ 3`. -/
def lift {H : Type*} [Group H] (a b : H) (h : a ^ 2 = b ^ 3) : Grp →* H :=
  PresentedGroup.toGroup (f := ![a, b]) (by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, relator]
    simp [h])

/-- The homomorphism `lift a b h` sends `x` to `a`. -/
theorem lift_x {H : Type*} [Group H] (a b : H) (h : a ^ 2 = b ^ 3) : lift a b h x = a :=
  PresentedGroup.toGroup.of _

/-- The homomorphism `lift a b h` sends `y` to `b`. -/
theorem lift_y {H : Type*} [Group H] (a b : H) (h : a ^ 2 = b ^ 3) : lift a b h y = b :=
  PresentedGroup.toGroup.of _

/-- The abelianisation of the trefoil group, onto the integers: `x ↦ 3` and `y ↦ 2`. -/
def ab : Grp →* Multiplicative ℤ :=
  lift (Multiplicative.ofAdd 3) (Multiplicative.ofAdd 2) rfl

/-- The abelianisation sends `x` to `3`. -/
theorem ab_x : ab x = Multiplicative.ofAdd 3 := lift_x _ _ _

/-- The abelianisation sends `y` to `2`. -/
theorem ab_y : ab y = Multiplicative.ofAdd 2 := lift_y _ _ _

/-- A homomorphism from the trefoil group under which `x` and `y` commute factors through the
abelianisation: it sends `g` to the power of the image of `x * y⁻¹` with exponent `ab g`. -/
theorem map_eq_zpow {H : Type*} [Group H] (φ : Grp →* H) (hc : Commute (φ x) (φ y)) (g : Grp) :
    φ g = (φ x * (φ y)⁻¹) ^ (Multiplicative.toAdd (ab g)) := by
  have hrel : φ x ^ 2 = φ y ^ 3 := by rw [← map_pow, ← map_pow, x_sq_eq_y_cube]
  have h : φ = (zpowersHom H (φ x * (φ y)⁻¹)).comp ab := by
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · show φ x = zpowersHom H (φ x * (φ y)⁻¹) (ab x)
      rw [ab_x, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, hc.inv_right.mul_pow, inv_pow, ← hrel]
      group
    · show φ y = zpowersHom H (φ x * (φ y)⁻¹) (ab y)
      rw [ab_y, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, hc.inv_right.mul_pow, inv_pow, hrel]
      group
  conv_lhs => rw [h]
  rfl

/-- The element `x ^ 2` of the trefoil group is central. -/
theorem commute_x_sq (g : Grp) : Commute (x ^ 2) g := by
  have h : (MulAut.conj (x ^ 2)).toMonoidHom = MonoidHom.id Grp := by
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · show x ^ 2 * x * (x ^ 2)⁻¹ = x
      group
    · show x ^ 2 * y * (x ^ 2)⁻¹ = y
      rw [x_sq_eq_y_cube]
      group
  have h1 : x ^ 2 * g * (x ^ 2)⁻¹ = g := DFunLike.congr_fun h g
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- A homomorphism from the trefoil group to `SL₂` that is upper triangular on `x` and `y` is upper
triangular on every element. -/
theorem apply_one_zero_of_generators {K : Type*} [Field K]
    (ρ : Grp →* SpecialLinearGroup (Fin 2) K) (hx : (ρ x) 1 0 = 0) (hy : (ρ y) 1 0 = 0)
    (g : Grp) : (ρ g) 1 0 = 0 :=
  apply_one_zero_of_forall_of ρ (fun i => by
    fin_cases i
    · exact hx
    · exact hy) g

/-- For an element `g` of abelianisation `1`, the element `x ^ 2 * g⁻¹ ^ 6` has abelianisation
`0`. -/
theorem ab_longitude {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) :
    ab (x ^ 2 * g⁻¹ ^ 6) = 1 := by
  rw [map_mul, map_pow, map_pow, map_inv, ab_x, hg]
  rfl

/-- The relation of the trefoil group in `SL₂(ℂ)`, for an arbitrary meridian.  Let `g` be an
element of the trefoil group of abelianisation `1`, and let a representation send `g` and
`x ^ 2 * g⁻¹ ^ 6` to upper triangular matrices with upper left entries `m` and `l`.  Then `l = 1`
or `l * m ^ 6 = -1`. -/
theorem relation_of_ab {g : Grp} (hg : ab g = Multiplicative.ofAdd 1)
    (ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ) (hM : (ρ g) 1 0 = 0)
    (hL : (ρ (x ^ 2 * g⁻¹ ^ 6)) 1 0 = 0) :
    (ρ (x ^ 2 * g⁻¹ ^ 6)) 0 0 = 1 ∨ (ρ (x ^ 2 * g⁻¹ ^ 6)) 0 0 * (ρ g) 0 0 ^ 6 = -1 := by
  have hab := ab_longitude hg
  have hZeq : ρ (x ^ 2) = ρ (x ^ 2 * g⁻¹ ^ 6) * ρ g ^ 6 := by
    rw [← map_pow, ← map_mul, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  have hZ : (ρ (x ^ 2)) 1 0 = 0 := by
    rw [hZeq]
    exact mul_apply_one_zero hL (pow_apply hM 6).1
  have hZ0 : (ρ (x ^ 2)) 0 0 = (ρ (x ^ 2 * g⁻¹ ^ 6)) 0 0 * (ρ g) 0 0 ^ 6 := by
    rw [hZeq, mul_apply_zero_zero _ (pow_apply hM 6).1, (pow_apply hM 6).2]
  have hcomm : ∀ h : Grp, ρ h * ρ (x ^ 2) = ρ (x ^ 2) * ρ h := fun h => by
    rw [← map_mul, ← map_mul, (commute_x_sq h).eq]
  by_cases hcase : (ρ (x ^ 2)) 0 0 ≠ (ρ (x ^ 2)) 1 1 ∨ (ρ (x ^ 2)) 0 1 ≠ 0
  · left
    have hup : ∀ h : Grp, (ρ h) 1 0 = 0 := fun h =>
      apply_one_zero_eq_zero_of_commute hZ (hcomm h) hcase
    have h1 := map_eq_zpow (upperLeft ρ hup) (Commute.all _ _) (x ^ 2 * g⁻¹ ^ 6)
    rw [hab, toAdd_one, zpow_zero] at h1
    have h2 := congrArg Units.val h1
    rwa [coe_upperLeft, Units.val_one] at h2
  · simp only [not_or, not_not] at hcase
    obtain ⟨h11, h01⟩ := hcase
    have hdet := det_eq (ρ (x ^ 2))
    rw [hZ, mul_zero, sub_zero, ← h11] at hdet
    have hsq : ((ρ (x ^ 2)) 0 0 - 1) * ((ρ (x ^ 2)) 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 hsq with h1 | h1
    · left
      have hone : ρ x ^ 2 = 1 := by
        rw [← map_pow]
        ext i j
        fin_cases i <;> fin_cases j
        · simpa using sub_eq_zero.1 h1
        · simpa using h01
        · simpa using hZ
        · simpa using h11.symm.trans (sub_eq_zero.1 h1)
      have h3 := map_eq_zpow ρ (commute_of_sq_eq_one two_ne_zero hone _) (x ^ 2 * g⁻¹ ^ 6)
      rw [hab, toAdd_one, zpow_zero] at h3
      rw [h3]
      simp
    · right
      rw [← hZ0]
      linear_combination h1


/-- The matrix with rows `(i, 0)` and `(0, -i)` over the polynomial ring. -/
noncomputable def polyX : SpecialLinearGroup (Fin 2) (Polynomial ℂ) :=
  ⟨!![Polynomial.C Complex.I, 0; 0, -Polynomial.C Complex.I], by
    rw [Matrix.det_fin_two_of, mul_neg, ← Polynomial.C_mul, Complex.I_mul_I]
    simp⟩

/-- The matrix with rows `(s, 1)` and `(-(s ^ 2 - s + 1), 1 - s)` over the polynomial ring in
`s`. -/
noncomputable def polyY : SpecialLinearGroup (Fin 2) (Polynomial ℂ) :=
  ⟨!![Polynomial.X, 1; -(Polynomial.X ^ 2 - Polynomial.X + 1), 1 - Polynomial.X], by
    rw [Matrix.det_fin_two_of]
    ring⟩

theorem polyX_sq_eq_polyY_cube : polyX ^ 2 = polyY ^ 3 := by
  have hI : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
    rw [← Polynomial.C_mul, Complex.I_mul_I]
    simp
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_pow]
  show (!![Polynomial.C Complex.I, 0; 0, -Polynomial.C Complex.I] :
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) ^ 2 =
    !![Polynomial.X, 1; -(Polynomial.X ^ 2 - Polynomial.X + 1), 1 - Polynomial.X] ^ 3
  rw [pow_two, pow_succ, pow_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hI] <;> ring


/-- The representation of the trefoil group over the polynomial ring `ℂ[s]` that sends `x` to
`polyX` and `y` to `polyY`: a family of representations with parameter `s`. -/
noncomputable def polyHom : Grp →* SpecialLinearGroup (Fin 2) (Polynomial ℂ) :=
  lift polyX polyY polyX_sq_eq_polyY_cube

/-- The member of the family `polyHom` with parameter `s`. -/
noncomputable def evalHom (s : ℂ) : Grp →* SpecialLinearGroup (Fin 2) ℂ :=
  (SpecialLinearGroup.map (Polynomial.evalRingHom s)).comp polyHom

/-- The entries of `evalHom s g` are the values at `s` of the entries of `polyHom g`. -/
theorem evalHom_apply (s : ℂ) (g : Grp) (i j : Fin 2) :
    (evalHom s g) i j = ((polyHom g) i j).eval s := rfl

/-- The matrix `evalHom s x` is upper triangular with upper left entry `i`. -/
theorem evalHom_x (s : ℂ) : (evalHom s x) 1 0 = 0 ∧ (evalHom s x) 0 0 = Complex.I := by
  rw [evalHom_apply, evalHom_apply, polyHom, lift_x]
  simp [polyX]

/-- For a root `s` of `s ^ 2 - s + 1`, the matrix `evalHom s y` is upper triangular with upper
left entry `s`. -/
theorem evalHom_y {s : ℂ} (hs : s ^ 2 - s + 1 = 0) :
    (evalHom s y) 1 0 = 0 ∧ (evalHom s y) 0 0 = s := by
  rw [evalHom_apply, evalHom_apply, polyHom, lift_y]
  constructor
  · simp only [polyY, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero, cons_val_one,
      Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    linear_combination -hs
  · simp [polyY]

/-- The matrix `evalHom s (x ^ 2)` is minus the identity. -/
theorem evalHom_x_sq (s : ℂ) : (evalHom s (x ^ 2)) 0 0 = -1 ∧ (evalHom s (x ^ 2)) 0 1 = 0 ∧
    (evalHom s (x ^ 2)) 1 0 = 0 ∧ (evalHom s (x ^ 2)) 1 1 = -1 := by
  have h : (polyHom (x ^ 2) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) = !![-1, 0; 0, -1] := by
    rw [map_pow, polyHom, lift_x, SpecialLinearGroup.coe_pow]
    show (!![Polynomial.C Complex.I, 0; 0, -Polynomial.C Complex.I] :
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) ^ 2 = _
    rw [pow_two, Matrix.mul_fin_two]
    have hI : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
      rw [← Polynomial.C_mul, Complex.I_mul_I]
      simp
    simp [hI]
  have e : ∀ i j, (evalHom s (x ^ 2)) i j =
      ((!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) i j).eval s := fun i j => by
    rw [evalHom_apply, h]
  rw [e, e, e, e]
  simp

/-- For an element `g` of abelianisation `1` and a root `s` of `s ^ 2 - s + 1`, the trace of
`evalHom s g` is `i * (1 - 2 * s)`. -/
theorem evalHom_trace_of_root {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) {s : ℂ}
    (hs : s ^ 2 - s + 1 = 0) :
    (evalHom s g) 0 0 + (evalHom s g) 1 1 = Complex.I * (1 - 2 * s) := by
  have hup : ∀ h, (evalHom s h) 1 0 = 0 :=
    apply_one_zero_of_generators _ (evalHom_x s).1 (evalHom_y hs).1
  have h1 := map_eq_zpow (upperLeft (evalHom s) hup) (Commute.all _ _) g
  rw [hg, toAdd_ofAdd, zpow_one] at h1
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hinv : s⁻¹ = 1 - s := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -hs)
  have h2 : (evalHom s g) 0 0 = Complex.I * (1 - s) := by
    have h := congrArg Units.val h1
    rw [coe_upperLeft, Units.val_mul, Units.val_inv_eq_inv_val, coe_upperLeft, coe_upperLeft,
      (evalHom_x s).2, (evalHom_y hs).2, hinv] at h
    exact h
  have h3 := apply_zero_zero_mul_apply_one_one (hup g)
  have h4 : (evalHom s g) 1 1 = -(Complex.I * s) := by
    rw [h2] at h3
    have hI : Complex.I * (1 - s) ≠ 0 := by
      rw [← hinv]
      exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hs0)
    apply mul_left_cancel₀ hI
    rw [h3]
    linear_combination (s * (1 - s)) * Complex.I_sq + hs
  rw [h2, h4]
  ring

/-- For an element `g` of abelianisation `1`, every complex number is the trace of `evalHom s g`
for some `s`: the trace is a polynomial in `s` that takes two different values. -/
theorem exists_evalHom_trace_eq {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) (c : ℂ) :
    ∃ s : ℂ, (evalHom s g) 0 0 + (evalHom s g) 1 1 = c := by
  obtain ⟨ω, hω⟩ := exists_omega
  have hω' : (1 - ω) ^ 2 - (1 - ω) + 1 = 0 := by linear_combination hω
  set T : Polynomial ℂ := (polyHom g) 0 0 + (polyHom g) 1 1 with hT
  have hTs : ∀ s, T.eval s = (evalHom s g) 0 0 + (evalHom s g) 1 1 := fun s => by
    rw [hT, Polynomial.eval_add]
    rfl
  have hne : T.eval ω ≠ T.eval (1 - ω) := by
    rw [hTs, hTs, evalHom_trace_of_root hg hω, evalHom_trace_of_root hg hω']
    intro h
    have h1 : (1 - 2 * ω) = 0 := by
      have h2 : Complex.I * (2 * (1 - 2 * ω)) = 0 := by linear_combination h
      simpa [Complex.I_ne_zero] using h2
    have h2 : (3 : ℂ) = 0 := by linear_combination 4 * hω - (1 - 2 * ω) * h1
    norm_num at h2
  have hdeg : (T - Polynomial.C c).degree ≠ 0 := by
    intro hd
    have h1 := Polynomial.eq_C_of_degree_eq_zero hd
    have e1 := congrArg (Polynomial.eval ω) h1
    have e2 := congrArg (Polynomial.eval (1 - ω)) h1
    simp only [Polynomial.eval_sub, Polynomial.eval_C] at e1 e2
    exact hne (by linear_combination e1 - e2)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨s, ?_⟩
  rw [← hTs]
  simpa [sub_eq_zero] using hs

/-- The abelian representations of the trefoil group, for an arbitrary meridian `g`: for `m ≠ 0`
some representation kills `x ^ 2 * g⁻¹ ^ 6` and sends `g` to an upper triangular matrix with
upper left entry `m`. -/
theorem exists_hom_of_line {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) {m : ℂ} (hm : m ≠ 0) :
    ∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      ρ (x ^ 2 * g⁻¹ ^ 6) = 1 ∧ (ρ g) 1 0 = 0 ∧ (ρ g) 0 0 = m := by
  refine ⟨SL2Triangular.diag.comp ((zpowersHom ℂˣ (Units.mk0 m hm)).comp ab), ?_, ?_, ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ab_longitude hg, map_one, map_one]
  · exact diag_apply_one_zero _
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg, zpowersHom_apply, toAdd_ofAdd, zpow_one,
      diag_apply_zero_zero, Units.val_mk0]

/-- The representations of the trefoil group with `x ^ 2 ↦ -1`, for an arbitrary meridian `g`: for
`l * m ^ 6 = -1` some representation sends `x ^ 2 * g⁻¹ ^ 6` and `g` to upper triangular matrices
with upper left entries `l` and `m`. -/
theorem exists_hom_of_curve {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) {l m : ℂ} (hm : m ≠ 0)
    (h : l * m ^ 6 = -1) :
    ∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ, (ρ (x ^ 2 * g⁻¹ ^ 6)) 1 0 = 0 ∧ (ρ g) 1 0 = 0 ∧
      (ρ (x ^ 2 * g⁻¹ ^ 6)) 0 0 = l ∧ (ρ g) 0 0 = m := by
  obtain ⟨s, hs⟩ := exists_evalHom_trace_eq hg (m + m⁻¹)
  obtain ⟨P, hP1, hP0⟩ := exists_conj_of_trace (evalHom s g) hm hs
  let ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ := (MulAut.conj P⁻¹).toMonoidHom.comp (evalHom s)
  have hρ : ∀ h, ρ h = P⁻¹ * evalHom s h * P := fun h => by
    show P⁻¹ * evalHom s h * P⁻¹⁻¹ = _
    rw [inv_inv]
  have hx2 : (ρ (x ^ 2)) 1 0 = 0 ∧ (ρ (x ^ 2)) 0 0 = -1 := by
    rw [hρ]
    obtain ⟨e00, e01, e10, e11⟩ := evalHom_x_sq s
    have hdet := det_eq P
    constructor
    · rw [coe_mul_apply, coe_mul_apply, coe_mul_apply, inv_apply_one_zero, inv_apply_one_one,
        e00, e01, e10, e11]
      ring
    · rw [coe_mul_apply, coe_mul_apply, coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one,
        e00, e01, e10, e11]
      linear_combination -hdet
  have hg1 : (ρ g) 1 0 = 0 := by
    rw [hρ]
    exact hP1
  have hg0 : (ρ g) 0 0 = m := by
    rw [hρ]
    exact hP0
  have hgi : ((ρ g)⁻¹ ^ 6) 1 0 = 0 := (pow_apply (inv_apply_one_zero_eq_zero hg1) 6).1
  have hgi0 : ((ρ g)⁻¹ ^ 6) 0 0 = m⁻¹ ^ 6 := by
    rw [(pow_apply (inv_apply_one_zero_eq_zero hg1) 6).2, inv_apply_zero_zero_eq_inv hg1, hg0]
  have hL : ρ (x ^ 2 * g⁻¹ ^ 6) = ρ (x ^ 2) * (ρ g)⁻¹ ^ 6 := by
    rw [map_mul, map_pow _ g⁻¹, map_inv]
  refine ⟨ρ, ?_, hg1, ?_, hg0⟩
  · rw [hL]
    exact mul_apply_one_zero hx2.1 hgi
  · rw [hL, mul_apply_zero_zero _ hgi, hx2.2, hgi0]
    field_simp
    linear_combination -h

/-- The pairs of upper left entries for the trefoil group with an arbitrary meridian.  Let `g` be
an element of the trefoil group of abelianisation `1`.  The pairs `(l, m)` of upper left entries
of the images of `x ^ 2 * g⁻¹ ^ 6` and `g` under the representations in `SL₂(ℂ)` that make both
upper triangular are the pairs with `m ≠ 0` and `l = 1` or `l * m ^ 6 = -1`. -/
theorem exists_hom_iff_of_ab {g : Grp} (hg : ab g = Multiplicative.ofAdd 1) (v : Fin 2 → ℂ) :
    (∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ (x ^ 2 * g⁻¹ ^ 6)) 1 0 = 0 ∧ (ρ g) 1 0 = 0 ∧ (ρ (x ^ 2 * g⁻¹ ^ 6)) 0 0 = v 0 ∧
        (ρ g) 0 0 = v 1) ↔ v 1 ≠ 0 ∧ (v 0 = 1 ∨ v 0 * v 1 ^ 6 = -1) := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨h4 ▸ apply_zero_zero_ne_zero h2, ?_⟩
    have h := relation_of_ab hg ρ h2 h1
    rwa [h3, h4] at h
  · rintro ⟨hm, h | h⟩
    · obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_hom_of_line hg hm
      refine ⟨ρ, ?_, hρ2, ?_, hρ3⟩
      · rw [hρ1]
        simp
      · rw [hρ1, h]
        simp
    · exact exists_hom_of_curve hg hm h

/-- The same for a group `G` with an isomorphism `Θ` onto the trefoil group: if `Θ` sends `ℓ₀` to
`x ^ 2` and a homomorphism from `G` to the integers sends `ℓ₀` to `6` and `μ` to `1`, then the
pairs `(l, m)` of upper left entries of the images of `ℓ₀ * μ⁻¹ ^ 6` and `μ` under the
representations of `G` in `SL₂(ℂ)` that make both upper triangular are the pairs with `m ≠ 0` and
`l = 1` or `l * m ^ 6 = -1`. -/
theorem exists_hom_iff_of_mulEquiv {G : Type*} [Group G] (Θ : G ≃* Grp)
    (w : G →* Multiplicative ℤ) {ℓ₀ μ : G} (hℓ₀ : Θ ℓ₀ = x ^ 2)
    (hwℓ₀ : w ℓ₀ = Multiplicative.ofAdd 6) (hwμ : w μ = Multiplicative.ofAdd 1)
    (v : Fin 2 → ℂ) :
    (∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ (ℓ₀ * μ⁻¹ ^ 6)) 1 0 = 0 ∧ (ρ μ) 1 0 = 0 ∧ (ρ (ℓ₀ * μ⁻¹ ^ 6)) 0 0 = v 0 ∧
        (ρ μ) 0 0 = v 1) ↔ v 1 ≠ 0 ∧ (v 0 = 1 ∨ v 0 * v 1 ^ 6 = -1) := by
  have hw : ∀ h : Grp, w (Θ.symm h) = ab h := by
    have h1 := map_eq_zpow (w.comp Θ.symm.toMonoidHom) (Commute.all _ _)
    set c := (w.comp Θ.symm.toMonoidHom) x * ((w.comp Θ.symm.toMonoidHom) y)⁻¹ with hc
    have h2 := h1 (x ^ 2)
    have h3 : (w.comp Θ.symm.toMonoidHom) (x ^ 2) = Multiplicative.ofAdd 6 := by
      show w (Θ.symm (x ^ 2)) = _
      rw [← hℓ₀, Θ.symm_apply_apply, hwℓ₀]
    have h4 : ab (x ^ 2) = Multiplicative.ofAdd 6 := by
      rw [map_pow, ab_x]
      rfl
    rw [h3, h4, toAdd_ofAdd] at h2
    have h5 : c = Multiplicative.ofAdd 1 := by
      have h6 := congrArg Multiplicative.toAdd h2
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h6
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      omega
    intro h
    have h7 := h1 h
    rw [h5] at h7
    show (w.comp Θ.symm.toMonoidHom) h = _
    rw [h7]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  have hg : ab (Θ μ) = Multiplicative.ofAdd 1 := by rw [← hw, Θ.symm_apply_apply, hwμ]
  rw [← exists_hom_iff_of_ab hg v]
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ.comp Θ.symm.toMonoidHom, ?_, ?_, ?_, ?_⟩
    · simpa [← hℓ₀] using h1
    · simpa using h2
    · simpa [← hℓ₀] using h3
    · simpa using h4
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ.comp Θ.toMonoidHom, ?_, ?_, ?_, ?_⟩
    · simpa [hℓ₀] using h1
    · simpa using h2
    · simpa [hℓ₀] using h3
    · simpa using h4

/-- The pairs of upper left entries of the images of the longitude and the meridian of the trefoil
group under the representations in `SL₂(ℂ)` that make both upper triangular: the second entry `m`
is not zero, and the first entry `l` is `1` or satisfies `l * m ^ 6 = -1`. -/
theorem exists_hom_iff (v : Fin 2 → ℂ) :
    (∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ longitude) 1 0 = 0 ∧ (ρ meridian) 1 0 = 0 ∧ (ρ longitude) 0 0 = v 0 ∧
        (ρ meridian) 0 0 = v 1) ↔ v 1 ≠ 0 ∧ (v 0 = 1 ∨ v 0 * v 1 ^ 6 = -1) :=
  exists_hom_iff_of_ab (g := meridian) (by
    rw [meridian, map_mul, map_inv, ab_x, ab_y]
    rfl) v

end TrefoilPresentation

namespace PlaneLocus

/-- The zero set of `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`. -/
theorem zeroLocus_span_trefoil :
    zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ)}) =
      {x | x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1} := by
  ext x
  rw [zeroLocus_span]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The Zariski closure of the points with `x 1 ≠ 0` of the curves `x 0 = 1` and
`x 0 * x 1 ^ 6 = -1` is the union of the two curves. -/
theorem zeroLocus_vanishingIdeal_trefoil :
    zeroLocus ℂ (vanishingIdeal ℂ
      {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)}) =
      {x | x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1} := by
  ext y
  constructor
  · intro hy
    have h1 : ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ) ∈
        vanishingIdeal ℂ {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)} := by
      rw [mem_vanishingIdeal_iff]
      rintro x ⟨-, hx | hx⟩
      · simp [hx]
      · simp [hx]
    have h2 := hy _ h1
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using h2
  · intro hy p hp
    rw [mem_vanishingIdeal_iff] at hp
    rcases hy with hy | hy
    · have h3 := aeval_eq_zero_of_forall_ne_zero (p := p) (Polynomial.C 1) Polynomial.X
        (fun t ht => by
          rw [Polynomial.eval_C, Polynomial.eval_X]
          exact hp ![1, t] ⟨by simpa using ht, Or.inl (by simp)⟩) (y 1)
      rw [Polynomial.eval_C, Polynomial.eval_X] at h3
      rw [eq_cons y, hy]
      exact h3
    · refine hp y ⟨?_, Or.inr hy⟩
      intro h0
      rw [h0] at hy
      norm_num at hy

/-- A polynomial whose square divides `f` divides every partial derivative of `f`. -/
theorem dvd_pderiv_of_mul_self_dvd {d f : MvPolynomial (Fin 2) ℂ} (h : d * d ∣ f) (i : Fin 2) :
    d ∣ pderiv i f := by
  obtain ⟨e, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]
  exact ⟨d * pderiv i e + e * (pderiv i d + pderiv i d), by ring⟩

/-- The polynomial `X 0 * X 1 ^ 6 + 1` has no repeated factor. -/
theorem squarefree_X_mul_X_pow_add_one :
    Squarefree (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℂ) := by
  intro d hd
  have h1 : d ∣ X 0 * X 1 ^ 6 + 1 := (dvd_mul_right d d).trans hd
  have h2 := dvd_pderiv_of_mul_self_dvd hd 0
  have h3 : pderiv 0 (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℂ) = X 1 ^ 6 := by
    simp [pderiv_X]
  rw [h3] at h2
  have h4 : d ∣ (X 0 * X 1 ^ 6 + 1) - X 0 * X 1 ^ 6 := dvd_sub h1 (h2.mul_left _)
  rw [add_sub_cancel_left] at h4
  exact isUnit_of_dvd_one h4

/-- The product of `X 0 - 1` and a polynomial without repeated factor that does not vanish at some
point of the line `x 0 = 1` has no repeated factor. -/
theorem squarefree_X_sub_one_mul {p : MvPolynomial (Fin 2) ℂ} (hp : Squarefree p) (t : ℂ)
    (ht : aeval ![1, t] p ≠ 0) : Squarefree ((X 0 - 1) * p) := by
  rw [squarefree_mul_iff]
  refine ⟨?_, squarefree_X_sub_one, hp⟩
  intro d hda hdb
  obtain ⟨c, hc⟩ := hda
  rcases irreducible_X_sub_one.isUnit_or_isUnit hc with hd | hcu
  · exact hd
  · exfalso
    obtain ⟨e, he⟩ := hdb
    obtain ⟨c', hc'⟩ := hcu.exists_left_inv
    have hdvd : (X 0 - 1 : MvPolynomial (Fin 2) ℂ) ∣ p :=
      ⟨c' * e, by rw [he, hc]; linear_combination (-(d * e)) * hc'⟩
    have h5 := map_dvd (aeval (![1, t] : Fin 2 → ℂ)) hdvd
    simp only [map_sub, aeval_X, map_one, Matrix.cons_val_zero, sub_self, zero_dvd_iff] at h5
    exact ht h5

/-- The polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` has no repeated factor. -/
theorem squarefree_trefoil :
    Squarefree ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ) :=
  squarefree_X_sub_one_mul squarefree_X_mul_X_pow_add_one 1 (by simp)

/-- The polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` over the integers is primitive. -/
theorem isUnit_of_C_dvd_trefoil {d : ℤ}
    (h : C d ∣ ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℤ)) : IsUnit d :=
  isUnit_of_C_dvd_of_isUnit_eval ![2, 0] (by simp) h

/-- The polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` with integer coefficients, read over the
complex numbers. -/
theorem map_trefoil :
    map (Int.castRingHom ℂ) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℤ) =
      (X 0 - 1) * (X 0 * X 1 ^ 6 + 1) := by
  simp

/-- The part of dimension one of the Zariski closure of the points with `x 1 ≠ 0` of the curves
`x 0 = 1` and `x 0 * x 1 ^ 6 = -1` is the zero set of `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`. -/
theorem purePart_one_trefoil :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ
      {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)})) =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ)}) := by
  rw [zeroLocus_vanishingIdeal_trefoil, ← zeroLocus_span_trefoil,
    purePart_one_zeroLocus_span_singleton squarefree_trefoil.ne_zero]

/-- A subset of the plane that becomes the zero set of a non-zero polynomial `f` after adding
finitely many points has the zero set of `f` as the part of dimension one of its Zariski
closure. -/
theorem purePart_one_of_union_finite {V F : Set (Fin 2 → ℂ)} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hF : F.Finite) (h : V ∪ F = zeroLocus ℂ (Ideal.span {f})) :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ V)) = zeroLocus ℂ (Ideal.span {f}) := by
  rw [purePart_zeroLocus_vanishingIdeal, ← purePart_union_finite one_ne_zero V hF, h,
    purePart_one_zeroLocus_span_singleton hf]

/-- A subset of the plane that becomes the zero set of a non-zero polynomial `f` after adding
finitely many points has the zero set of `f` as its Zariski closure. -/
theorem zeroLocus_vanishingIdeal_of_union_finite {V F : Set (Fin 2 → ℂ)}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) (hF : F.Finite)
    (h : V ∪ F = zeroLocus ℂ (Ideal.span {f})) :
    zeroLocus ℂ (vanishingIdeal ℂ V) = zeroLocus ℂ (Ideal.span {f}) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine zeroLocus_anti_mono ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show f ∈ vanishingIdeal ℂ V
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx' : x ∈ zeroLocus ℂ (Ideal.span {f}) := h ▸ Set.mem_union_left F hx
    rw [zeroLocus_span] at hx'
    exact hx' f (Set.mem_singleton f)
  · rw [← purePart_one_of_union_finite hf hF h, purePart_zeroLocus_vanishingIdeal]
    exact purePart_subset_zeroLocus_vanishingIdeal (K := ℂ) 1 _

/-- The zero set of `(X 0 - 1) * (X 0 + X 1 ^ 6)`. -/
theorem zeroLocus_span_trefoil_mirror :
    zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℂ)}) =
      {x | x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0} := by
  ext x
  rw [zeroLocus_span]
  simp [sub_eq_zero]

/-- The polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)` has no repeated factor. -/
theorem squarefree_trefoil_mirror :
    Squarefree ((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℂ) := by
  refine squarefree_X_sub_one_mul (fun d hd => ?_) 0 (by simp)
  have h2 := dvd_pderiv_of_mul_self_dvd hd 0
  have h3 : pderiv 0 (X 0 + X 1 ^ 6 : MvPolynomial (Fin 2) ℂ) = 1 := by
    simp [pderiv_X]
  rw [h3] at h2
  exact isUnit_of_dvd_one h2

/-- The polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)` over the integers is primitive. -/
theorem isUnit_of_C_dvd_trefoil_mirror {d : ℤ}
    (h : C d ∣ ((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℤ)) : IsUnit d :=
  isUnit_of_C_dvd_of_isUnit_eval ![0, 1] (by simp) h

/-- The polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)` with integer coefficients, read over the complex
numbers. -/
theorem map_trefoil_mirror :
    map (Int.castRingHom ℂ) ((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℤ) =
      (X 0 - 1) * (X 0 + X 1 ^ 6) := by
  simp

/-- The points with `x 1 ≠ 0` of the curves `x 0 = 1` and `x 0 + x 1 ^ 6 = 0`, together with the
two points `(1, 0)` and `(0, 0)`, form the zero set of `(X 0 - 1) * (X 0 + X 1 ^ 6)`. -/
theorem union_pair_eq_zeroLocus_trefoil_mirror :
    {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)} ∪ {![1, 0], ![0, 0]} =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℂ)}) := by
  rw [zeroLocus_span_trefoil_mirror]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨-, h⟩ | rfl | rfl)
    · exact h
    · left
      simp
    · right
      simp
  · intro h
    by_cases hm : x 1 = 0
    · right
      rw [eq_cons x, hm]
      rw [hm] at h
      rcases h with h | h
      · left
        rw [h]
      · right
        have h0 : x 0 = 0 := by
          norm_num at h
          exact h
        rw [h0]
    · exact Or.inl ⟨hm, h⟩

/-- The part of dimension one of the Zariski closure of the points with `x 1 ≠ 0` of the curves
`x 0 = 1` and `x 0 + x 1 ^ 6 = 0` is the zero set of `(X 0 - 1) * (X 0 + X 1 ^ 6)`. -/
theorem purePart_one_trefoil_mirror :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ
      {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)})) =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 + X 1 ^ 6) : MvPolynomial (Fin 2) ℂ)}) :=
  purePart_one_of_union_finite squarefree_trefoil_mirror.ne_zero
    ((Set.finite_singleton ![0, 0]).insert ![1, 0]) union_pair_eq_zeroLocus_trefoil_mirror

end PlaneLocus


end

section

/-!
## The figure-eight group and its eigenvalue curve

The group of the figure-eight knot has the presentation `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩`, in
which `a` is a meridian and `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹` the longitude that commutes with it.  This
part determines the pairs `(l, m)` of upper left entries of upper triangular images of the
longitude and of `a` under the representations of this group in `SL₂(ℂ)`: they are the points with
`m ≠ 0` of the line `l = 1` and of the curve
`m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) + l ^ 2 * m ^ 4 = 0`.

* The generator `b` is conjugate to `a`.  A representation that is upper triangular on `a` and on
  `b` has `l = 1`.  Any other one that is upper triangular on `a` is conjugate, by a matrix that
  fixes the first basis vector, to `a ↦ (m, n; 0, m⁻¹)`, `b ↦ (m, 0; t, m⁻¹)` with `t ≠ 0`.  For
  these two matrices the two sides of the relation differ by a non-zero matrix times the value at
  `y = n * t` of Riley's polynomial `y ^ 2 + (m ^ 2 + m⁻¹ ^ 2 - 3) * (y - 1)`, and where it
  vanishes the upper left entry of the longitude is
  `m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2 + (m⁻¹ ^ 2 - m ^ 2) * y`; eliminating `y` gives the curve.
* The points of the line come from the representations through the abelianisation, and the points
  of the curve from the two matrices above with `n = 1` and `t` a root of Riley's polynomial.  For
  `m = 1` these are the parabolic matrices with rows `(1, 1), (0, 1)` and `(1, 0), (ω, 1)`, for a
  primitive sixth root of unity `ω`, which generate the holonomy group of the complete hyperbolic
  structure of the knot complement; they give the point `(-1, 1)`.

The part also gives the facts about the polynomial `(X 0 - 1) * P`, with
`P = X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4`, that the
tests of the A-polynomial need; a repeated factor of `P` would divide its discriminant in `X 0`,
a non-zero polynomial in `X 1` alone, and so vanish at finitely many points of the curve only.
Everything is stated over Mathlib, without the eigenvalue set.
-/

open Matrix MvPolynomial

namespace FigureEightPresentation

open SL2Triangular

/-- The relator `a⁻¹ b a b⁻¹ a b (b a⁻¹ b a)⁻¹` on two generators `a = of 0` and `b = of 1`. -/
def relator : FreeGroup (Fin 2) :=
  (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 *
    FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹

/-- The group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩`, a presentation of the group of the
figure-eight knot. -/
abbrev Grp : Type :=
  PresentedGroup ({relator} : Set (FreeGroup (Fin 2)))

/-- The generator `a` of the figure-eight group, a meridian. -/
def a : Grp := PresentedGroup.of 0

/-- The generator `b` of the figure-eight group. -/
def b : Grp := PresentedGroup.of 1

/-- The longitude `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹` of the figure-eight group. -/
def longitude : Grp := b⁻¹ * a * b * a⁻¹ * a⁻¹ * b * a * b⁻¹

/-- The defining relation `a⁻¹ b a b⁻¹ a b = b a⁻¹ b a`. -/
theorem rel : a⁻¹ * b * a * b⁻¹ * a * b = b * a⁻¹ * b * a := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := ({relator} : Set (FreeGroup (Fin 2))))
    (x := (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      FreeGroup.of 0 * FreeGroup.of 1)
    (y := FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)
    (Set.mem_singleton _)
  simp only [map_mul, map_inv] at h
  exact h

/-- The relation `(a⁻¹ b a b⁻¹) a = b (a⁻¹ b a b⁻¹)` of the figure-eight group. -/
theorem word_mul_a : a⁻¹ * b * a * b⁻¹ * a = b * (a⁻¹ * b * a * b⁻¹) := by
  have h := congrArg (· * b⁻¹) rel
  have e1 : a⁻¹ * b * a * b⁻¹ * a * b * b⁻¹ = a⁻¹ * b * a * b⁻¹ * a := by group
  have e2 : b * a⁻¹ * b * a * b⁻¹ = b * (a⁻¹ * b * a * b⁻¹) := by group
  exact e1.symm.trans (h.trans e2)

/-- The longitude commutes with the meridian `a`. -/
theorem commute_longitude : Commute longitude a := by
  have h2 : b⁻¹ * a * b * a⁻¹ * b = a * (b⁻¹ * a * b * a⁻¹) := by
    have h := congrArg (fun g => b⁻¹ * (a * g) * a⁻¹) rel
    have e1 : b⁻¹ * (a * (b * a⁻¹ * b * a)) * a⁻¹ = b⁻¹ * a * b * a⁻¹ * b := by group
    have e2 : b⁻¹ * (a * (a⁻¹ * b * a * b⁻¹ * a * b)) * a⁻¹ = a * (b⁻¹ * a * b * a⁻¹) := by group
    exact e1.symm.trans (h.symm.trans e2)
  show longitude * a = a * longitude
  calc longitude * a = (b⁻¹ * a * b * a⁻¹) * (a⁻¹ * b * a * b⁻¹ * a) := by
        rw [longitude]
        group
    _ = (b⁻¹ * a * b * a⁻¹) * (b * (a⁻¹ * b * a * b⁻¹)) := by rw [word_mul_a]
    _ = (b⁻¹ * a * b * a⁻¹ * b) * (a⁻¹ * b * a * b⁻¹) := by group
    _ = (a * (b⁻¹ * a * b * a⁻¹)) * (a⁻¹ * b * a * b⁻¹) := by rw [h2]
    _ = a * longitude := by
        rw [longitude]
        group

/-- The generator `b` is conjugate to `a`. -/
theorem b_eq_conj : b = (a⁻¹ * b * a * b⁻¹) * a * (a⁻¹ * b * a * b⁻¹)⁻¹ := by
  rw [word_mul_a]
  group

/-- The homomorphism from the figure-eight group to a group `H` that sends `a` to `x` and `b` to
`y`, for `x⁻¹ y x y⁻¹ x y = y x⁻¹ y x`. -/
def lift {H : Type*} [Group H] (x y : H) (h : x⁻¹ * y * x * y⁻¹ * x * y = y * x⁻¹ * y * x) :
    Grp →* H :=
  PresentedGroup.toGroup (f := ![x, y]) (by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, relator]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact mul_inv_eq_one.2 h)

/-- The homomorphism `lift x y h` sends `a` to `x`. -/
theorem lift_a {H : Type*} [Group H] (x y : H)
    (h : x⁻¹ * y * x * y⁻¹ * x * y = y * x⁻¹ * y * x) : lift x y h a = x :=
  PresentedGroup.toGroup.of _

/-- The homomorphism `lift x y h` sends `b` to `y`. -/
theorem lift_b {H : Type*} [Group H] (x y : H)
    (h : x⁻¹ * y * x * y⁻¹ * x * y = y * x⁻¹ * y * x) : lift x y h b = y :=
  PresentedGroup.toGroup.of _

/-- The abelianisation of the figure-eight group, onto the integers: `a ↦ 1` and `b ↦ 1`. -/
def ab : Grp →* Multiplicative ℤ :=
  lift (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) rfl

/-- The abelianisation sends `a` to `1`. -/
theorem ab_a : ab a = Multiplicative.ofAdd 1 := lift_a _ _ _

/-- The abelianisation sends `b` to `1`. -/
theorem ab_b : ab b = Multiplicative.ofAdd 1 := lift_b _ _ _

/-- The longitude has abelianisation `0`. -/
theorem ab_longitude : ab longitude = 1 := by
  rw [longitude]
  simp only [map_mul, map_inv, ab_a, ab_b]
  rfl

section Matrices

variable {K : Type*} [Field K]

/-- The upper triangular matrix with rows `(m, n)` and `(0, m⁻¹)`. -/
def upp (m n : K) (hm : m ≠ 0) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![m, n; 0, m⁻¹], by simp [Matrix.det_fin_two, hm]⟩

/-- The lower triangular matrix with rows `(m, 0)` and `(t, m⁻¹)`. -/
def lop (m t : K) (hm : m ≠ 0) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![m, 0; t, m⁻¹], by simp [Matrix.det_fin_two, hm]⟩

/-- The entries of `upp m n`. -/
theorem coe_upp (m n : K) (hm : m ≠ 0) :
    (upp m n hm : Matrix (Fin 2) (Fin 2) K) = !![m, n; 0, m⁻¹] := rfl

/-- The entries of `lop m t`. -/
theorem coe_lop (m t : K) (hm : m ≠ 0) :
    (lop m t hm : Matrix (Fin 2) (Fin 2) K) = !![m, 0; t, m⁻¹] := rfl

/-- Riley's polynomial of the figure-eight knot. -/
def riley (m y : K) : K := y ^ 2 + (m ^ 2 + m⁻¹ ^ 2 - 3) * (y - 1)

/-- The entries of the word `a⁻¹ b a b⁻¹` at `upp m n` and `lop m t`. -/
theorem coe_word (m n t : K) (hm : m ≠ 0) :
    (((upp m n hm)⁻¹ * lop m t hm * upp m n hm * (lop m t hm)⁻¹ :
      SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1 + m⁻¹ ^ 2 * n * t - 2 * n * t + n ^ 2 * t ^ 2, -m⁻¹ * n + m * n - m * n ^ 2 * t;
        -m⁻¹ * t - m * n * t ^ 2 + m * t, 1 + m ^ 2 * n * t] := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upp, coe_lop,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The entries of the word `b⁻¹ a b a⁻¹` at `upp m n` and `lop m t`. -/
theorem coe_word' (m n t : K) (hm : m ≠ 0) :
    (((lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹ :
      SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1 + m⁻¹ ^ 2 * n * t, m⁻¹ * n - m⁻¹ * n ^ 2 * t - m * n;
        -m⁻¹ * n * t ^ 2 + m⁻¹ * t - m * t, 1 + m ^ 2 * n * t - 2 * n * t + n ^ 2 * t ^ 2] := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upp, coe_lop,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The two sides of the relation of the figure-eight group, evaluated at `upp m n` and
`lop m t`, differ by a multiple of Riley's polynomial. -/
theorem coe_relation (m n t : K) (hm : m ≠ 0) :
    (((upp m n hm)⁻¹ * lop m t hm * upp m n hm * (lop m t hm)⁻¹ * upp m n hm * lop m t hm :
      SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      ((lop m t hm * (upp m n hm)⁻¹ * lop m t hm * upp m n hm :
        SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) +
      riley m (n * t) • !![n * t, m⁻¹ * n; -(m * t), 0] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_word]
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_upp, coe_lop,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, riley]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The image of the longitude word at `upp m n` and `lop m t`. -/
theorem coe_longitude (m n t : K) (hm : m ≠ 0) :
    (((lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹ * (upp m n hm)⁻¹ * lop m t hm *
      upp m n hm * (lop m t hm)⁻¹ : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1 + m⁻¹ ^ 2 * n * t, m⁻¹ * n - m⁻¹ * n ^ 2 * t - m * n;
        -m⁻¹ * n * t ^ 2 + m⁻¹ * t - m * t, 1 + m ^ 2 * n * t - 2 * n * t + n ^ 2 * t ^ 2] *
      !![1 + m⁻¹ ^ 2 * n * t - 2 * n * t + n ^ 2 * t ^ 2, -m⁻¹ * n + m * n - m * n ^ 2 * t;
        -m⁻¹ * t - m * n * t ^ 2 + m * t, 1 + m ^ 2 * n * t] := by
  have hg : (lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹ * (upp m n hm)⁻¹ *
      lop m t hm * upp m n hm * (lop m t hm)⁻¹ =
      ((lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹) *
        ((upp m n hm)⁻¹ * lop m t hm * upp m n hm * (lop m t hm)⁻¹) := by
    simp only [mul_assoc]
  rw [hg, SpecialLinearGroup.coe_mul, coe_word, coe_word']

/-- The lower left entry of the image of the longitude word at `upp m n` and `lop m t` is a
multiple of Riley's polynomial. -/
theorem longitude_apply_one_zero (m n t : K) (hm : m ≠ 0) :
    ((lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹ * (upp m n hm)⁻¹ * lop m t hm *
      upp m n hm * (lop m t hm)⁻¹ : SpecialLinearGroup (Fin 2) K) 1 0 =
      -(t * (n * t) * (m + m⁻¹) * riley m (n * t)) := by
  rw [coe_longitude]
  simp only [Matrix.mul_fin_two, riley]
  simp
  field_simp
  ring

/-- The upper left entry of the image of the longitude word at `upp m n` and `lop m t`, up to a
multiple of Riley's polynomial. -/
theorem longitude_apply_zero_zero (m n t : K) (hm : m ≠ 0) :
    ((lop m t hm)⁻¹ * upp m n hm * lop m t hm * (upp m n hm)⁻¹ * (upp m n hm)⁻¹ * lop m t hm *
      upp m n hm * (lop m t hm)⁻¹ : SpecialLinearGroup (Fin 2) K) 0 0 =
      m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2 + (m⁻¹ ^ 2 - m ^ 2) * (n * t) +
        (1 + m⁻¹ ^ 2 + m⁻¹ ^ 2 * (n * t) + n * t) * riley m (n * t) := by
  rw [coe_longitude]
  simp only [Matrix.mul_fin_two, riley]
  simp
  field_simp
  ring

/-- The polynomial `m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴` of the figure-eight knot. -/
def curve (l m : K) : K :=
  m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) + l ^ 2 * m ^ 4

/-- The polynomial `curve` in terms of Riley's polynomial. -/
theorem curve_eq (l m : K) (hm : m ≠ 0) :
    curve l m = m ^ 4 * ((l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) ^ 2 +
      (m ^ 2 + m⁻¹ ^ 2 - 3) * (m⁻¹ ^ 2 - m ^ 2) * (l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) -
      (m ^ 2 + m⁻¹ ^ 2 - 3) * (m⁻¹ ^ 2 - m ^ 2) ^ 2) := by
  unfold curve
  field_simp
  ring

/-- On the upper left entry of the longitude, `curve` is a multiple of Riley's polynomial. -/
theorem curve_add_mul (m y : K) (hm : m ≠ 0) :
    curve (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2 + (m⁻¹ ^ 2 - m ^ 2) * y) m =
      m ^ 4 * (m⁻¹ ^ 2 - m ^ 2) ^ 2 * riley m y := by
  rw [curve_eq _ _ hm]
  unfold riley
  ring

end Matrices

/-- The abelian representations of the figure-eight group: for `m ≠ 0` some representation kills
the longitude and sends `a` to an upper triangular matrix with upper left entry `m`. -/
theorem exists_hom_of_line {m : ℂ} (hm : m ≠ 0) :
    ∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      ρ longitude = 1 ∧ (ρ a) 1 0 = 0 ∧ (ρ a) 0 0 = m := by
  refine ⟨SL2Triangular.diag.comp ((zpowersHom ℂˣ (Units.mk0 m hm)).comp ab), ?_, ?_, ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ab_longitude, map_one, map_one]
  · exact diag_apply_one_zero _
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ab_a, zpowersHom_apply, toAdd_ofAdd, zpow_one,
      diag_apply_zero_zero, Units.val_mk0]

/-- The non-abelian representations of the figure-eight group: for `m ≠ 0` and a point `(l, m)`
of the curve some representation sends the longitude and `a` to upper triangular matrices with
upper left entries `l` and `m`. -/
theorem exists_hom_of_curve {l m : ℂ} (hm : m ≠ 0) (h : curve l m = 0) :
    ∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ, (ρ longitude) 1 0 = 0 ∧ (ρ a) 1 0 = 0 ∧
      (ρ longitude) 0 0 = l ∧ (ρ a) 0 0 = m := by
  obtain ⟨y, hy, hly⟩ : ∃ y : ℂ, riley m y = 0 ∧
      m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2 + (m⁻¹ ^ 2 - m ^ 2) * y = l := by
    have hc := curve_eq l m hm
    rw [h] at hc
    have hc' := (mul_eq_zero.1 hc.symm).resolve_left (pow_ne_zero 4 hm)
    by_cases hβ : m⁻¹ ^ 2 - m ^ 2 = 0
    · rw [hβ] at hc'
      have hl : l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2) = 0 := by
        have h2 : (l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) ^ 2 = 0 := by
          linear_combination hc'
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
        (discrim (1 : ℂ) (m ^ 2 + m⁻¹ ^ 2 - 3) (-(m ^ 2 + m⁻¹ ^ 2 - 3)))
      obtain ⟨y, hy⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, hs⟩
      refine ⟨y, ?_, ?_⟩
      · unfold riley
        linear_combination hy
      · rw [hβ]
        linear_combination -hl
    · have hy : (m⁻¹ ^ 2 - m ^ 2) *
          ((l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) / (m⁻¹ ^ 2 - m ^ 2)) =
          l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2) := by
        rw [mul_comm, div_mul_cancel₀ _ hβ]
      generalize (l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) / (m⁻¹ ^ 2 - m ^ 2) = y at hy
      refine ⟨y, ?_, by linear_combination hy⟩
      have h2 : (m⁻¹ ^ 2 - m ^ 2) ^ 2 * riley m y = 0 := by
        unfold riley
        linear_combination hc' + ((m⁻¹ ^ 2 - m ^ 2) * y +
          (l - (m⁻¹ ^ 4 - 2 * m⁻¹ ^ 2 - 1 + m ^ 2)) +
          (m ^ 2 + m⁻¹ ^ 2 - 3) * (m⁻¹ ^ 2 - m ^ 2)) * hy
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hβ)
  have hrel : (upp m 1 hm)⁻¹ * lop m y hm * upp m 1 hm * (lop m y hm)⁻¹ * upp m 1 hm * lop m y hm =
      lop m y hm * (upp m 1 hm)⁻¹ * lop m y hm * upp m 1 hm := by
    apply Subtype.ext
    rw [coe_relation, one_mul, hy, zero_smul, add_zero]
  have hL : lift _ _ hrel longitude = (lop m y hm)⁻¹ * upp m 1 hm * lop m y hm * (upp m 1 hm)⁻¹ *
      (upp m 1 hm)⁻¹ * lop m y hm * upp m 1 hm * (lop m y hm)⁻¹ := by
    rw [longitude]
    simp only [map_mul, map_inv, lift_a, lift_b]
  refine ⟨lift _ _ hrel, ?_, ?_, ?_, ?_⟩
  · rw [hL, longitude_apply_one_zero, one_mul, hy]
    ring
  · rw [lift_a]
    rfl
  · rw [hL, longitude_apply_zero_zero, one_mul, hy, mul_zero, add_zero]
    exact hly
  · rw [lift_a]
    rfl

/-- The upper left entries of upper triangular images of the longitude and of `a` under a
representation of the figure-eight group in `SL₂`: the entry `l` of the longitude is one, or the
pair `(l, m)` lies on the curve. -/
theorem eq_one_or_curve_eq_zero {K : Type*} [Field K]
    (ρ : Grp →* SpecialLinearGroup (Fin 2) K)
    (ha : (ρ a) 1 0 = 0) (hl : (ρ longitude) 1 0 = 0) :
    (ρ longitude) 0 0 = 1 ∨ curve ((ρ longitude) 0 0) ((ρ a) 0 0) = 0 := by
  by_cases hb : (ρ b) 1 0 = 0
  · left
    have hall : ∀ g, (ρ g) 1 0 = 0 := apply_one_zero_of_forall_of ρ fun i => by
      fin_cases i
      · exact ha
      · exact hb
    have h1 : upperLeft ρ hall longitude = 1 := by
      rw [longitude]
      simp only [map_mul, map_inv]
      rw [mul_comm ((upperLeft ρ hall b)⁻¹) (upperLeft ρ hall a)]
      simp [mul_assoc]
    have h2 := congrArg Units.val h1
    rwa [coe_upperLeft, Units.val_one] at h2
  · right
    have hm : (ρ a) 0 0 ≠ 0 := apply_zero_zero_ne_zero ha
    generalize hmdef : (ρ a) 0 0 = m at hm ⊢
    have ha11 : (ρ a) 1 1 = m⁻¹ := by
      have h := apply_zero_zero_mul_apply_one_one ha
      rw [hmdef] at h
      exact eq_inv_of_mul_eq_one_right h
    have htr : (ρ b) 0 0 + (ρ b) 1 1 = m + m⁻¹ := by
      have h := conj_trace (ρ (a⁻¹ * b * a * b⁻¹)) (ρ a)
      rw [← map_inv, ← map_mul, ← map_mul, ← b_eq_conj, hmdef, ha11] at h
      exact h
    obtain ⟨s, hs⟩ : ∃ s : K, s * (ρ b) 1 0 = m⁻¹ - (ρ b) 1 1 :=
      ⟨(m⁻¹ - (ρ b) 1 1) / (ρ b) 1 0, div_mul_cancel₀ _ hb⟩
    let P : SpecialLinearGroup (Fin 2) K := ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩
    have h00 : ∀ X : SpecialLinearGroup (Fin 2) K, (P⁻¹ * X * P) 0 0 = X 0 0 - s * X 1 0 := by
      intro X
      simp only [coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one]
      show (1 * X 0 0 + -s * X 1 0) * 1 + (1 * X 0 1 + -s * X 1 1) * 0 = _
      ring
    have h01 : ∀ X : SpecialLinearGroup (Fin 2) K,
        (P⁻¹ * X * P) 0 1 = (X 0 0 - s * X 1 0) * s + (X 0 1 - s * X 1 1) := by
      intro X
      simp only [coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one]
      show (1 * X 0 0 + -s * X 1 0) * s + (1 * X 0 1 + -s * X 1 1) * 1 = _
      ring
    have h10 : ∀ X : SpecialLinearGroup (Fin 2) K, (P⁻¹ * X * P) 1 0 = X 1 0 := by
      intro X
      simp only [coe_mul_apply, inv_apply_one_zero, inv_apply_one_one]
      show (-0 * X 0 0 + 1 * X 1 0) * 1 + (-0 * X 0 1 + 1 * X 1 1) * 0 = _
      ring
    have h11 : ∀ X : SpecialLinearGroup (Fin 2) K, (P⁻¹ * X * P) 1 1 = X 1 0 * s + X 1 1 := by
      intro X
      simp only [coe_mul_apply, inv_apply_one_zero, inv_apply_one_one]
      show (-0 * X 0 0 + 1 * X 1 0) * s + (-0 * X 0 1 + 1 * X 1 1) * 1 = _
      ring
    let ρ' : Grp →* SpecialLinearGroup (Fin 2) K := (MulAut.conj P⁻¹).toMonoidHom.comp ρ
    have hρ' : ∀ g, ρ' g = P⁻¹ * ρ g * P := fun g => by
      show P⁻¹ * ρ g * P⁻¹⁻¹ = _
      rw [inv_inv]
    have hdet := det_eq (ρ b)
    have hA : ρ' a = upp m (m * s + (ρ a) 0 1 - s * m⁻¹) hm := by
      refine SpecialLinearGroup.ext _ _ fun i j => ?_
      rw [hρ']
      fin_cases i <;> fin_cases j
      · show (P⁻¹ * ρ a * P) 0 0 = m
        rw [h00, ha, hmdef]
        ring
      · show (P⁻¹ * ρ a * P) 0 1 = m * s + (ρ a) 0 1 - s * m⁻¹
        rw [h01, ha, hmdef, ha11]
        ring
      · show (P⁻¹ * ρ a * P) 1 0 = 0
        rw [h10, ha]
      · show (P⁻¹ * ρ a * P) 1 1 = m⁻¹
        rw [h11, ha, ha11]
        ring
    have hB : ρ' b = lop m ((ρ b) 1 0) hm := by
      refine SpecialLinearGroup.ext _ _ fun i j => ?_
      rw [hρ']
      fin_cases i <;> fin_cases j
      · show (P⁻¹ * ρ b * P) 0 0 = m
        rw [h00]
        linear_combination htr - hs
      · show (P⁻¹ * ρ b * P) 0 1 = 0
        rw [h01]
        have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
        have key : (ρ b) 1 0 *
            (((ρ b) 0 0 - s * (ρ b) 1 0) * s + ((ρ b) 0 1 - s * (ρ b) 1 1)) = 0 := by
          linear_combination ((ρ b) 0 0 - s * (ρ b) 1 0 - m⁻¹) * hs + m⁻¹ * htr + hm1 - hdet
        exact (mul_eq_zero.1 key).resolve_left hb
      · show (P⁻¹ * ρ b * P) 1 0 = (ρ b) 1 0
        rw [h10]
      · show (P⁻¹ * ρ b * P) 1 1 = m⁻¹
        rw [h11]
        linear_combination hs
    have hrel := congrArg ρ' rel
    simp only [map_mul, map_inv, hA, hB] at hrel
    have hmat := coe_relation m (m * s + (ρ a) 0 1 - s * m⁻¹) ((ρ b) 1 0) hm
    rw [hrel] at hmat
    have hr : riley m ((m * s + (ρ a) 0 1 - s * m⁻¹) * (ρ b) 1 0) = 0 := by
      have h := congrFun (congrFun hmat 1) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      have h' : riley m ((m * s + (ρ a) 0 1 - s * m⁻¹) * (ρ b) 1 0) * (m * (ρ b) 1 0) = 0 := by
        simp at h
        rcases h with h | h | h
        · rw [h, zero_mul]
        · exact absurd h hm
        · exact absurd h hb
      exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero hm hb)
    have hL : ρ' longitude = (lop m ((ρ b) 1 0) hm)⁻¹ * upp m (m * s + (ρ a) 0 1 - s * m⁻¹) hm *
        lop m ((ρ b) 1 0) hm * (upp m (m * s + (ρ a) 0 1 - s * m⁻¹) hm)⁻¹ *
        (upp m (m * s + (ρ a) 0 1 - s * m⁻¹) hm)⁻¹ * lop m ((ρ b) 1 0) hm *
        upp m (m * s + (ρ a) 0 1 - s * m⁻¹) hm * (lop m ((ρ b) 1 0) hm)⁻¹ := by
      rw [longitude]
      simp only [map_mul, map_inv, hA, hB]
    have hl0 : (ρ' longitude) 0 0 = (ρ longitude) 0 0 := by
      rw [hρ', h00, hl]
      ring
    have hval := longitude_apply_zero_zero m (m * s + (ρ a) 0 1 - s * m⁻¹) ((ρ b) 1 0) hm
    rw [← hL, hl0, hr, mul_zero, add_zero] at hval
    rw [hval, curve_add_mul _ _ hm, hr, mul_zero]

/-- The pairs of upper left entries for the figure-eight group: the pairs `(l, m)` of upper left
entries of the images of the longitude and of the meridian `a` under the representations in
`SL₂(ℂ)` that make both upper triangular are the pairs with `m ≠ 0` and `l = 1` or
`m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴ = 0`. -/
theorem exists_hom_iff (v : Fin 2 → ℂ) :
    (∃ ρ : Grp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ longitude) 1 0 = 0 ∧ (ρ a) 1 0 = 0 ∧ (ρ longitude) 0 0 = v 0 ∧ (ρ a) 0 0 = v 1) ↔
      v 1 ≠ 0 ∧ (v 0 = 1 ∨ curve (v 0) (v 1) = 0) := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨h4 ▸ apply_zero_zero_ne_zero h2, ?_⟩
    have h := eq_one_or_curve_eq_zero ρ h2 h1
    rwa [h3, h4] at h
  · rintro ⟨hm, h | h⟩
    · obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_hom_of_line hm
      refine ⟨ρ, ?_, hρ2, ?_, hρ3⟩
      · rw [hρ1]
        simp
      · rw [hρ1, h]
        simp
    · exact exists_hom_of_curve hm h

end FigureEightPresentation

namespace PlaneLocus

/-- A non-zero polynomial in two variables with finitely many zeros is a unit. -/
theorem isUnit_of_finite_zeroLocus {d : MvPolynomial (Fin 2) ℂ} (hd : d ≠ 0)
    (hfin : (zeroLocus ℂ (Ideal.span {d})).Finite) : IsUnit d := by
  by_contra hu
  have hne : (zeroLocus ℂ (Ideal.span {d})).Nonempty :=
    zeroLocus_nonempty_of_ne_top (by rwa [Ne, Ideal.span_singleton_eq_top])
  have h1 := purePart_one_zeroLocus_span_singleton hd
  rw [purePart_finite one_ne_zero hfin] at h1
  exact hne.ne_empty h1.symm

/-- The zero set of `(X 0 - 1) * P` for the polynomial `P` of the figure-eight knot. -/
theorem zeroLocus_span_figureEight :
    zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 1 ^ 4 +
      X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4) :
      MvPolynomial (Fin 2) ℂ)}) =
      {x | x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0} := by
  ext x
  rw [zeroLocus_span]
  simp [sub_eq_zero]

/-- The points of the curve of the figure-eight knot over the finitely many values of `m` at which
the discriminant in `l` vanishes form a finite set. -/
theorem finite_figureEight_discriminant :
    {x : Fin 2 → ℂ | x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
      x 0 ^ 2 * x 1 ^ 4 = 0 ∧
      4 * x 1 ^ 8 - (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) ^ 2 = 0}.Finite := by
  have hM : {m : ℂ | 4 * m ^ 8 - (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) ^ 2 = 0}.Finite := by
    have hp : (4 * Polynomial.X ^ 8 - (-1 + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 6 - Polynomial.X ^ 8) ^ 2 : Polynomial ℂ) ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      norm_num at h0
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun m hm => ?_
    simpa [Polynomial.IsRoot] using hm
  have hL : ∀ m : ℂ, {l : ℂ | m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) +
      l ^ 2 * m ^ 4 = 0}.Finite := by
    intro m
    have hp : (Polynomial.C (m ^ 4) + Polynomial.X * Polynomial.C (-1 + m ^ 2 + 2 * m ^ 4 +
        m ^ 6 - m ^ 8) + Polynomial.X ^ 2 * Polynomial.C (m ^ 4) : Polynomial ℂ) ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      have h1 := congrArg (Polynomial.eval 1) h
      simp at h0 h1
      rw [h0] at h1
      norm_num at h1
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun l hl => ?_
    simpa [Polynomial.IsRoot] using hl
  refine ((hM.biUnion fun m _ => (hL m).prod (Set.finite_singleton m)).image
    fun p : ℂ × ℂ => ![p.1, p.2]).subset ?_
  rintro x ⟨h1, h2⟩
  refine ⟨(x 0, x 1), ?_, (eq_cons x).symm⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop]
  exact ⟨x 1, h2, h1, rfl⟩

/-- The polynomial of the figure-eight knot has no repeated factor. -/
theorem squarefree_figureEight_curve :
    Squarefree (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
      X 0 ^ 2 * X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) := by
  intro d hd
  have h1 : d ∣ X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
      X 0 ^ 2 * X 1 ^ 4 := (dvd_mul_right d d).trans hd
  have h2 := dvd_pderiv_of_mul_self_dvd hd 0
  have h3 : pderiv 0 (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
      X 0 ^ 2 * X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) =
      -1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8 + 2 * X 0 * X 1 ^ 4 := by
    have h2' : pderiv 0 (2 : MvPolynomial (Fin 2) ℂ) = 0 := by
      have h := (pderiv (R := ℂ) (0 : Fin 2)).map_natCast 2
      exact_mod_cast h
    simp [pderiv_X, h2']
    ring
  rw [h3] at h2
  have h4 : d ∣ (4 * X 1 ^ 8 - (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) ^ 2 :
      MvPolynomial (Fin 2) ℂ) := by
    have h5 := dvd_sub (h1.mul_left (4 * X 1 ^ 4)) (h2.mul_left
      (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8 + 2 * X 0 * X 1 ^ 4))
    have h6 : (4 * X 1 ^ 4 * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
        X 0 ^ 2 * X 1 ^ 4) - (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8 + 2 * X 0 * X 1 ^ 4) *
        (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8 + 2 * X 0 * X 1 ^ 4) :
        MvPolynomial (Fin 2) ℂ) =
        4 * X 1 ^ 8 - (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) ^ 2 := by
      ring
    rwa [h6] at h5
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h7 := map_dvd (aeval (![0, 0] : Fin 2 → ℂ)) h4
    simp at h7
  refine isUnit_of_finite_zeroLocus hd0 (finite_figureEight_discriminant.subset fun x hx => ?_)
  rw [zeroLocus_span] at hx
  have hx' : aeval x d = 0 := hx d (Set.mem_singleton d)
  have h8 := map_dvd (aeval x) h1
  have h9 := map_dvd (aeval x) h4
  rw [hx', zero_dvd_iff] at h8 h9
  constructor
  · simpa using h8
  · simpa using h9

/-- The polynomial `(X 0 - 1) * P`, for the polynomial `P` of the figure-eight knot, has no repeated
factor. -/
theorem squarefree_figureEight :
    Squarefree ((X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
      X 0 ^ 2 * X 1 ^ 4) : MvPolynomial (Fin 2) ℂ) :=
  squarefree_X_sub_one_mul squarefree_figureEight_curve 0 (by simp)

/-- The polynomial `(X 0 - 1) * P` over the integers, for the polynomial `P` of the figure-eight
knot, is primitive. -/
theorem isUnit_of_C_dvd_figureEight {d : ℤ}
    (h : C d ∣ ((X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
      X 0 ^ 2 * X 1 ^ 4) : MvPolynomial (Fin 2) ℤ)) : IsUnit d :=
  isUnit_of_C_dvd_of_isUnit_eval ![0, 1] (by simp) h

/-- The polynomial `(X 0 - 1) * P` with integer coefficients, for the polynomial `P` of the
figure-eight knot, read over the complex numbers. -/
theorem map_figureEight :
    map (Int.castRingHom ℂ) ((X 0 - 1) * (X 1 ^ 4 +
      X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4) :
      MvPolynomial (Fin 2) ℤ) =
      (X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
        X 0 ^ 2 * X 1 ^ 4) := by
  simp

/-- The points with `x 1 ≠ 0` of the line `x 0 = 1` and of the curve of the figure-eight knot,
together with the two points `(1, 0)` and `(0, 0)`, form the zero set of `(X 0 - 1) * P`. -/
theorem union_pair_eq_zeroLocus_figureEight :
    {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 +
      x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) + x 0 ^ 2 * x 1 ^ 4 = 0)} ∪
      {![1, 0], ![0, 0]} =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 1 ^ 4 +
        X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4) :
        MvPolynomial (Fin 2) ℂ)}) := by
  rw [zeroLocus_span_figureEight]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨-, h⟩ | rfl | rfl)
    · exact h
    · left
      simp
    · right
      simp
  · intro h
    by_cases hm : x 1 = 0
    · right
      rw [eq_cons x, hm]
      rw [hm] at h
      rcases h with h | h
      · left
        rw [h]
      · right
        have h0 : x 0 = 0 := by
          norm_num at h
          exact h
        rw [h0]
    · exact Or.inl ⟨hm, h⟩

/-- The part of dimension one of the Zariski closure of the points with `x 1 ≠ 0` of the line
`x 0 = 1` and of the curve of the figure-eight knot is the zero set of `(X 0 - 1) * P`. -/
theorem purePart_one_figureEight :
    purePart ℂ 1 (zeroLocus ℂ (vanishingIdeal ℂ
      {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 +
        x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) + x 0 ^ 2 * x 1 ^ 4 = 0)})) =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 1 ^ 4 +
        X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4) :
        MvPolynomial (Fin 2) ℂ)}) :=
  purePart_one_of_union_finite squarefree_figureEight.ne_zero
    ((Set.finite_singleton ![0, 0]).insert ![1, 0]) union_pair_eq_zeroLocus_figureEight

/-- The Zariski closure of the points with `x 1 ≠ 0` of the line `x 0 = 1` and of the curve of the
figure-eight knot is the union of the line and the curve. -/
theorem zeroLocus_vanishingIdeal_figureEight :
    zeroLocus ℂ (vanishingIdeal ℂ
      {x : Fin 2 → ℂ | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 +
        x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) + x 0 ^ 2 * x 1 ^ 4 = 0)}) =
      {x | x 0 = 1 ∨ x 1 ^ 4 + x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) +
        x 0 ^ 2 * x 1 ^ 4 = 0} := by
  rw [← zeroLocus_span_figureEight]
  exact zeroLocus_vanishingIdeal_of_union_finite squarefree_figureEight.ne_zero
    ((Set.finite_singleton ![0, 0]).insert ![1, 0]) union_pair_eq_zeroLocus_figureEight

end PlaneLocus

end

section

/-!
## The trefoil knot in the 3-sphere

The trefoil knot is the torus knot `Knot.torusKnot 2 3` of the 3-sphere.  Its tube
`Knot.TorusKnotTube.tube 2 3 h (-6)`, twisted `-6` times relative to the Clifford torus, is
zero-framed, so that its parallel class is the preferred longitude.  The group of the complement
is `⟨x, y | x ^ 2 = y ^ 3⟩`, by an isomorphism that sends the class of the untwisted parallel to
`x ^ 2` (`Knot.TorusKnotTube.exists_mulEquiv_presentedGroup_parallel_two_three`); the winding
homomorphism sends this class to `6` and the meridian class to `1`; and the parallel class of the
tube is the class of the untwisted parallel times the `-6`-th power of the meridian class.  So
`TrefoilPresentation.exists_hom_iff_of_mulEquiv` gives the pairs of upper left entries for the
knot itself.  The statement is over the knots of this library, without the eigenvalue set.
-/

open scoped Manifold
open Metric Real unitInterval Knot Knot.TorusKnotTube

namespace TrefoilKnot

/-- The pairs `(l, m)` of upper left entries of the images of the parallel class and of the
meridian class of the zero-framed tube of the trefoil knot `T(2, 3)` in the 3-sphere, under the
representations of the group of the knot in `SL₂(ℂ)` that make both upper triangular: the pairs
with `m ≠ 0` and `l = 1` or `l * m ^ 6 = -1`. -/
theorem exists_hom_iff (h : Int.gcd 2 3 = 1) (v : Fin 2 → ℂ) :
    (∃ ρ : FundamentalGroup (torusKnot 2 3 h).complement ((tube 2 3 h (-6)).basePoint 0) →*
        Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (ρ ((tube 2 3 h (-6)).parallelClass 0)) 1 0 = 0 ∧
        (ρ ((tube 2 3 h (-6)).meridianClass 0)) 1 0 = 0 ∧
        (ρ ((tube 2 3 h (-6)).parallelClass 0)) 0 0 = v 0 ∧
        (ρ ((tube 2 3 h (-6)).meridianClass 0)) 0 0 = v 1) ↔
      v 1 ≠ 0 ∧ (v 0 = 1 ∨ v 0 * v 1 ^ 6 = -1) := by
  -- the complement of the knot as the complement of the image of its component
  let hom : (torusKnot 2 3 h).complement ≃ₜ ↥(Set.range (torusKnot 2 3 h 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot _)
  let e : FundamentalGroup (torusKnot 2 3 h).complement ((tube 2 3 h (-6)).basePoint 0) ≃*
      FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ ((tube 2 3 h (-6)).framingBase 0) :=
    MulEquiv.ofBijective (FundamentalGroup.map
      (hom : C((torusKnot 2 3 h).complement, ↥(Set.range (torusKnot 2 3 h 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective hom _)
  have heℓ : e ((tube 2 3 h (-6)).parallelClass 0) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((tube 2 3 h (-6)).parallelLoop 0)) := by
    have hp : ((tube 2 3 h (-6)).torusLoop 0 0 1).map hom.continuous =
        (tube 2 3 h (-6)).parallelLoop 0 := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      show tube 2 3 h (-6) 0 (_, _) = tube 2 3 h (-6) 0 (_, _)
      congr 2
      · simp
      · simp
    rw [← hp]
    rfl
  have heμ : e ((tube 2 3 h (-6)).meridianClass 0) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((tube 2 3 h (-6)).meridianLoop 0)) := by
    have hp : ((tube 2 3 h (-6)).torusLoop 0 1 0).map hom.continuous =
        (tube 2 3 h (-6)).meridianLoop 0 := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      show tube 2 3 h (-6) 0 (_, _) = tube 2 3 h (-6) 0 (_, _)
      congr 2
      · simp
      · push_cast
        ring_nf
    rw [← hp]
    rfl
  -- the loops of the boundary torus of the untwisted tube
  have hx : torusPlane 2 3 h (0, 0) = (tube 2 3 h (-6)).framingBase 0 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show _ = tubeFun 2 3 (-6) (0, 1)
    rw [tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  have hpar : (tube 2 3 h (-6)).parallelLoop 0 =
      FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h) (torusPlane_add_one_left 2 3 h)
        (torusPlane_add_one_right 2 3 h) hx 1 (-6) := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show tubeFun 2 3 (-6) (2 * π * s, 1) = _
    rw [tubeFun_eq_tubeFun_zero 2 3 (-6)]
    congr 2
    · simp
    · simp only [zero_add, mul_one]
      congr 1
      push_cast
      ring
  have hmer : (tube 2 3 h (-6)).meridianLoop 0 =
      FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h) (torusPlane_add_one_left 2 3 h)
        (torusPlane_add_one_right 2 3 h) hx 0 1 := by
    refine Path.ext (funext fun s => ?_)
    rw [FundamentalGroup.gridLoop_apply]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_torusPlane]
    show tubeFun 2 3 (-6) (0, Complex.exp (2 * π * s * Complex.I)) = _
    rw [tubeFun_eq_tubeFun_zero 2 3 (-6)]
    simp
  have hL : ∀ s : I, (((FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
      (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 1 0 s :
        ↥(Set.range (torusKnot 2 3 h 0))ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 2 3 0 (2 * π * s, 1) := fun s => by
    rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
    simp
  obtain ⟨Θ, hΘ⟩ := exists_mulEquiv_presentedGroup_parallel_two_three h _ hL
  have hw0 := windingHom_parallel_zero 2 3 h _ hL
  have hw1 := windingHom_meridian 2 3 h 0 (FundamentalGroup.gridLoop (continuous_torusPlane 2 3 h)
    (torusPlane_add_one_left 2 3 h) (torusPlane_add_one_right 2 3 h) hx 0 1) (fun s => by
      rw [FundamentalGroup.gridLoop_apply, coe_torusPlane]
      simp)
  -- the presentation `⟨x, y | x ^ 2 = y ^ 3⟩` of the group of the complement
  have hrel : ({FreeGroup.zpowRelator 2 3} : Set (FreeGroup (Fin 2))) =
      {TrefoilPresentation.relator} := by
    rw [FreeGroup.zpowRelator, TrefoilPresentation.relator, zpow_ofNat, zpow_ofNat]
  obtain ⟨Θ', hΘ'⟩ : ∃ Θ' : FundamentalGroup ↥(Set.range (torusKnot 2 3 h 0))ᶜ
      ((tube 2 3 h (-6)).framingBase 0) ≃* PresentedGroup {TrefoilPresentation.relator},
      Θ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.gridLoop
        (continuous_torusPlane 2 3 h) (torusPlane_add_one_left 2 3 h)
        (torusPlane_add_one_right 2 3 h) hx 1 0))) = PresentedGroup.of 0 ^ 2 := by
    rw [← hrel]
    exact ⟨Θ, hΘ⟩
  have hℓ : (tube 2 3 h (-6)).parallelClass 0 =
      e.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.gridLoop
        (continuous_torusPlane 2 3 h) (torusPlane_add_one_left 2 3 h)
        (torusPlane_add_one_right 2 3 h) hx 1 0))) *
        ((tube 2 3 h (-6)).meridianClass 0)⁻¹ ^ 6 := by
    apply e.injective
    rw [map_mul, map_pow, map_inv, e.apply_symm_apply, heℓ, heμ, hpar, hmer,
      FundamentalGroup.gridLoop_eq_zpow_mul_zpow, zpow_one, zpow_neg, ← inv_zpow, zpow_ofNat]
  rw [hℓ]
  refine TrefoilPresentation.exists_hom_iff_of_mulEquiv (e.trans Θ')
    ((windingHom 2 3 h _).comp e.toMonoidHom) ?_ ?_ ?_ v
  · rw [MulEquiv.trans_apply, e.apply_symm_apply, hΘ']
    rfl
  · show windingHom 2 3 h _ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact hw0
  · show windingHom 2 3 h _ (e _) = _
    rw [heμ, hmer]
    exact hw1

end TrefoilKnot

end
