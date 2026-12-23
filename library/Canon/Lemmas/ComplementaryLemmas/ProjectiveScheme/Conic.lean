/-
The conic `x y = c z²` over a ring.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Basic

/-!
# A degenerating conic

The conic `x y = c z²` in the projective plane over a ring `R`.  It is covered by the curve
`t₀ t₁ = c` and two affine lines.

## Main definitions

* `ComplementaryLemmas.ProjectiveScheme.conicIdeal`.
* `ComplementaryLemmas.ProjectiveScheme.ProductRing`.

## Main statements

* `ComplementaryLemmas.ProjectiveScheme.exists_chartEquiv`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

universe u

namespace ComplementaryLemmas.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (c : R)

section Product

variable {n : ℕ} (s : Finset (Fin n))

/-- The functions on the zero locus in affine space of `∏ tᵢ - c`, for the variables in `s`. -/
abbrev ProductRing : Type u :=
  MvPolynomial (Fin n) R ⧸ Ideal.span {∏ i ∈ s, X i - C c}

/-- The coordinates on the zero locus of `∏ tᵢ - c`. -/
def productCoord (i : Fin n) : ProductRing c s :=
  Ideal.Quotient.mk _ (X i)

theorem prod_productCoord : ∏ i ∈ s, productCoord c s i = algebraMap R _ c := by
  have := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (∏ i ∈ s, X i) (C c)).2
    (Ideal.mem_span_singleton_self (∏ i ∈ s, X i - C c))
  rwa [map_prod] at this

variable {c s} {B : Type*} [CommRing B] [Algebra R B]

/-- Maps out of the functions on the zero locus are determined by the coordinates. -/
theorem product_algHom_ext {f g : ProductRing c s →ₐ[R] B}
    (h : ∀ i, f (productCoord c s i) = g (productCoord c s i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- Elements with product `c` are a map out of the functions on the zero locus of `∏ tᵢ - c`. -/
def productLift (t : Fin n → B) (ht : ∏ i ∈ s, t i = algebraMap R B c) : ProductRing c s →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (aeval t) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_sub, map_prod, aeval_C, ← ht]
    simp

theorem productLift_productCoord (t : Fin n → B) (ht : ∏ i ∈ s, t i = algebraMap R B c)
    (i : Fin n) : productLift t ht (productCoord c s i) = t i :=
  aeval_X _ _

end Product

/-- The equation `x y = c z²`. -/
def conicIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin 3) R) :=
  ⟨Ideal.span {X 0 * X 1 - C c * X 2 ^ 2}, Ideal.homogeneous_span _ _ (by
    rintro _ rfl
    exact ⟨2, ((isHomogeneous_X R 0).mul (isHomogeneous_X R 1)).sub
      ((isHomogeneous_C_mul_X_pow c 2 2))⟩)⟩

theorem conicIdeal_le_ker {B : Type*} [CommRing B] [Algebra R B] {P : Fin 3 → B}
    (hP : P 0 * P 1 = algebraMap R B c * P 2 ^ 2) :
    (conicIdeal c).toIdeal ≤ RingHom.ker (aeval (R := R) P) :=
  Ideal.span_le.2 (by
    rintro _ rfl
    simp [RingHom.mem_ker, hP])

theorem coord_mul_coord (j : Fin 3) : coord (conicIdeal c) j 0 * coord (conicIdeal c) j 1 =
    algebraMap R _ c * coord (conicIdeal c) j 2 ^ 2 := by
  have := aeval_coord_eq_zero (I := conicIdeal c) (j := j) (p := X 0 * X 1 - C c * X 2 ^ 2)
    (Ideal.subset_span rfl)
  simpa [sub_eq_zero] using this

variable {c} in
/-- A chart of the conic is described by coordinates in both directions. -/
theorem nonempty_chartEquiv {j : Fin 3} {s : Finset (Fin 2)} (P : Fin 3 → ProductRing c s)
    (hP : P 0 * P 1 = algebraMap R _ c * P 2 ^ 2) (hj : P j = 1)
    (t : Fin 2 → ChartRing (conicIdeal c) j) (ht : ∏ i ∈ s, t i = algebraMap R _ c)
    (h : ∀ i, chartLift P (conicIdeal_le_ker c hP) hj (t i) = productCoord c s i)
    (h' : ∀ i, productLift t ht (P i) = coord _ j i) :
    Nonempty (ChartRing (conicIdeal c) j ≃ₐ[R] ProductRing c s) :=
  ⟨AlgEquiv.ofAlgHom (chartLift P (conicIdeal_le_ker c hP) hj) (productLift t ht)
    (product_algHom_ext fun i => by rw [AlgHom.comp_apply, productLift_productCoord, h]; rfl)
    (chart_algHom_ext fun i => by rw [AlgHom.comp_apply, chartLift_coord, h']; rfl)⟩

/-- **The charts of the conic** are of the form `∏ tᵢ = c`: the chart `z ≠ 0` is `t₀ t₁ = c` and the
other two are the line `t₀ = c` in the plane. -/
theorem exists_chartEquiv (j : Fin 3) : ∃ s : Finset (Fin 2), s.Nonempty ∧
    Nonempty (ChartRing (conicIdeal c) j ≃ₐ[R] ProductRing c s) := by
  have h0 := prod_productCoord c ({0} : Finset (Fin 2))
  rw [Finset.prod_singleton] at h0
  have h1 := coord_mul_coord c j
  match j with
  | 0 =>
    rw [coord_self, one_mul] at h1
    refine ⟨{0}, by simp, nonempty_chartEquiv
      ![1, algebraMap R _ c * productCoord c _ 1 ^ 2, productCoord c _ 1] (by simp) rfl
      ![algebraMap R _ c, coord _ 0 2] (by simp) (fun i => ?_) fun i => ?_⟩
    · match i with
      | 0 => simp [h0]
      | 1 => exact chartLift_coord _ _ _ 2
    · match i with
      | 0 => simp [coord_self]
      | 1 => simp [productLift_productCoord, h1]
      | 2 => exact productLift_productCoord _ _ 1
  | 1 =>
    rw [coord_self, mul_one] at h1
    refine ⟨{0}, by simp, nonempty_chartEquiv
      ![algebraMap R _ c * productCoord c _ 1 ^ 2, 1, productCoord c _ 1] (by simp) rfl
      ![algebraMap R _ c, coord _ 1 2] (by simp) (fun i => ?_) fun i => ?_⟩
    · match i with
      | 0 => simp [h0]
      | 1 => exact chartLift_coord _ _ _ 2
    · match i with
      | 0 => simp [productLift_productCoord, h1]
      | 1 => simp [coord_self]
      | 2 => exact productLift_productCoord _ _ 1
  | 2 =>
    have h2 := prod_productCoord c (Finset.univ : Finset (Fin 2))
    rw [Fin.prod_univ_two] at h2
    rw [coord_self, one_pow, mul_one] at h1
    refine ⟨Finset.univ, by simp, nonempty_chartEquiv
      ![productCoord c _ 0, productCoord c _ 1, 1] (by simp [h2]) rfl
      ![coord _ 2 0, coord _ 2 1] (by simp [h1]) (fun i => ?_) fun i => ?_⟩
    · match i with
      | 0 => exact chartLift_coord _ _ _ 0
      | 1 => exact chartLift_coord _ _ _ 1
    · match i with
      | 0 => exact productLift_productCoord _ _ 0
      | 1 => exact productLift_productCoord _ _ 1
      | 2 => simp [coord_self]

end ComplementaryLemmas.ProjectiveScheme
