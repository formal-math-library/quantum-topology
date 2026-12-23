import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.Frobenius.NondegenerateTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for `LinearMap.IsAmbialgebra`

* A nonzero multiple of the identity of a field and the trace of matrices make ambialgebras.
* The weighted trace of `2 × 2` matrices is nondegenerate and not symmetric; the real numbers
  over the rationals are symmetric and nondegenerate and not finite: neither is an ambialgebra.
* On a finite-dimensional algebra the ambialgebra functionals are exactly the nondegenerate
  traces of `Frobenius.IsNondegenerateTrace`.

# Tests for `LinearMap.IsCStarFrobenius`

* Strict positivity alone gives the nondegeneracy of the form `(a, b) ↦ μ (a * b)`; a
  C*-Frobenius functional is faithful, positive at `1` and compatible with the involution;
  positive multiples and sums stay C*-Frobenius; the zero functional and the opposite of a
  C*-Frobenius functional are not.
* On the algebra `ℂ` the functional `x ↦ x / l` is C*-Frobenius exactly for `l > 0`; for `l = 2`
  this is the example `x ↦ x / 2`, and for `l = -1` the form is nondegenerate without being
  positive.
* On square matrices the trace is C*-Frobenius; the upper left entry of a `2 × 2` matrix is a
  positive functional that is not.
* No functional on the bounded operators of an infinite-dimensional Hilbert space is
  C*-Frobenius.

# Tests for the tensor product of Hilbert spaces

* On pure tensors: the inner product and the norm are multiplicative, the tensor product of
  morphisms acts factorwise, the associator rebrackets, the unitors multiply by the scalar and
  the symmetry swaps; the unit object is a line; the isomorphism of an isometric isomorphism is
  unitary.
-/

namespace LinearMap.IsAmbialgebra

/-- On a field `K` the multiple `l • id` of the identity makes an ambialgebra exactly for `l ≠ 0`. -/
theorem smul_id_field_iff {K : Type*} [Field K] (l : K) :
    (l • (LinearMap.id : K →ₗ[K] K)).IsAmbialgebra K ↔ l ≠ 0 := by
  constructor
  · rintro h rfl
    exact one_ne_zero (h.nondegenerate.1 1 fun y => by simp)
  · intro hl
    refine ⟨inferInstance, ⟨fun a ha => ?_, fun b hb => ?_⟩, fun a b => by simp [mul_comm]⟩
    · simpa [hl] using ha 1
    · simpa [hl] using hb 1

/-- The trace makes the square matrices over a field an ambialgebra, commutative or not. -/
theorem matrix_trace (K : Type*) [Field K] (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.traceLinearMap n K K).IsAmbialgebra K := by
  refine ⟨inferInstance, ⟨fun a ha => ?_, fun b hb => ?_⟩, fun a b => Matrix.trace_mul_comm a b⟩
  · ext i j
    have h := ha (Matrix.single j i 1)
    simpa [Matrix.trace_mul_single] using h
  · ext i j
    have h := hb (Matrix.single j i 1)
    simpa [Matrix.trace_single_mul] using h

/-- The trace weighted by `1` and `2` on the rational `2 × 2` matrices has a nondegenerate form
and is not symmetric, so it makes no ambialgebra. -/
theorem not_weightedTrace :
    ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      ((Matrix.traceLinearMap (Fin 2) ℚ ℚ).comp
        (LinearMap.mulLeft ℚ (Matrix.diagonal ![1, 2])))).Nondegenerate ∧
    ¬ ((Matrix.traceLinearMap (Fin 2) ℚ ℚ).comp
      (LinearMap.mulLeft ℚ (Matrix.diagonal ![1, 2]))).IsAmbialgebra ℚ := by
  refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, fun h => ?_⟩
  · ext i j
    have h := ha (Matrix.single j i 1)
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    have h := hb (Matrix.single j i 1)
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · have h' := h.symm (Matrix.single 0 1 1) (Matrix.single 1 0 1)
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- The real numbers over the rationals carry a symmetric nondegenerate form `(a, b) ↦ μ (a * b)`
and are no ambialgebra, being infinite-dimensional. -/
theorem exists_not_real : ∃ μ : ℝ →ₗ[ℚ] ℚ, ((LinearMap.mul ℚ ℝ).compr₂ μ).Nondegenerate ∧
    (∀ a b : ℝ, μ (a * b) = μ (b * a)) ∧ ¬ μ.IsAmbialgebra ℚ := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨μ, ⟨fun a ha => ?_, fun b hb => ?_⟩, fun a b => by rw [mul_comm], fun h => ?_⟩
  · by_contra hne
    exact hμ (by simpa [mul_inv_cancel₀ hne] using ha a⁻¹)
  · by_contra hne
    exact hμ (by simpa [inv_mul_cancel₀ hne] using hb b⁻¹)
  · have := h.finite
    have h1 : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      rw [Cardinal.mk_congr (Module.finBasis ℚ ℝ).equivFun.toEquiv]
      exact Cardinal.mk_le_aleph0
    exact Cardinal.aleph0_lt_continuum.not_ge (Cardinal.mk_real ▸ h1)

/-- On a finite-dimensional algebra the ambialgebra functionals are exactly the nondegenerate
traces of `Frobenius.IsNondegenerateTrace`. -/
theorem iff_isNondegenerateTrace {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (μ : A →ₗ[K] K) :
    μ.IsAmbialgebra K ↔ Frobenius.IsNondegenerateTrace μ := by
  have hdim : Module.finrank K A = Module.finrank K (Module.Dual K A) :=
    Subspace.dual_finrank_eq.symm
  constructor
  · rintro ⟨-, hn, hs⟩
    refine ⟨fun a a' => by rw [map_sub, hs, sub_self], ?_⟩
    have hinj : Function.Injective ((LinearMap.mul K A).compr₂ μ) := by
      rw [injective_iff_map_eq_zero]
      exact fun a ha => hn.1 a fun b => LinearMap.congr_fun ha b
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  · rintro ⟨hc, hb⟩
    have hs : ∀ a b : A, μ (a * b) = μ (b * a) := fun a b =>
      sub_eq_zero.1 (by rw [← map_sub]; exact hc a b)
    have h₁ : ∀ a : A, (∀ b, μ (a * b) = 0) → a = 0 := fun a ha =>
      hb.1 (LinearMap.ext fun b => by simpa using ha b)
    exact ⟨inferInstance, ⟨h₁, fun b hb' => h₁ b fun a => by rw [hs]; exact hb' a⟩, hs⟩

end LinearMap.IsAmbialgebra

namespace LinearMap.IsCStarFrobenius

open scoped ComplexOrder ComplexConjugate

section General

variable {A : Type*} [CStarAlgebra A] {μ ν : A →ₗ[ℂ] ℂ}

/-- On a finite-dimensional C*-algebra strict positivity is enough: it makes the form
`(a, b) ↦ μ (a * b)` nondegenerate. -/
theorem of_pos [FiniteDimensional ℂ A] (h : ∀ a : A, a ≠ 0 → 0 < μ (star a * a)) :
    μ.IsCStarFrobenius := by
  refine ⟨inferInstance, ⟨fun a ha => ?_, fun b hb => ?_⟩, h⟩
  · by_contra hne
    have h1 := h (star a) (star_ne_zero.mpr hne)
    have h2 : μ (a * star a) = 0 := ha (star a)
    rw [star_star, h2] at h1
    exact lt_irrefl _ h1
  · by_contra hne
    have h1 := h b hne
    have h2 : μ (star b * b) = 0 := hb (star b)
    rw [h2] at h1
    exact lt_irrefl _ h1

/-- The values `μ (star a * a)` are nonnegative real numbers. -/
theorem apply_star_mul_self_nonneg (h : μ.IsCStarFrobenius) (a : A) : 0 ≤ μ (star a * a) := by
  by_cases ha : a = 0
  · rw [ha, mul_zero, map_zero]
  · exact (h.pos a ha).le

/-- A C*-Frobenius functional is faithful: `μ (star a * a) = 0` only for `a = 0`. -/
theorem eq_zero_of_apply_star_mul_self (h : μ.IsCStarFrobenius) {a : A}
    (ha : μ (star a * a) = 0) : a = 0 := by
  by_contra hne
  exact (h.pos a hne).ne' ha

/-- Also the values `μ (a * star a)` are positive. -/
theorem apply_mul_star_self_pos (h : μ.IsCStarFrobenius) {a : A} (ha : a ≠ 0) :
    0 < μ (a * star a) := by
  have h1 := h.pos (star a) (star_ne_zero.mpr ha)
  rwa [star_star] at h1

/-- The value at the unit is positive. -/
theorem apply_one_pos [Nontrivial A] (h : μ.IsCStarFrobenius) : 0 < μ 1 := by
  have h1 := h.pos 1 one_ne_zero
  rwa [star_one, one_mul] at h1

/-- The form `(a, b) ↦ μ (a * b)` is nondegenerate in the first variable. -/
theorem eq_zero_of_forall_apply_mul (h : μ.IsCStarFrobenius) {a : A}
    (ha : ∀ b, μ (a * b) = 0) : a = 0 :=
  h.nondegenerate.1 a ha

/-- The form `(a, b) ↦ μ (a * b)` is nondegenerate in the second variable. -/
theorem eq_zero_of_forall_apply_mul' (h : μ.IsCStarFrobenius) {b : A}
    (hb : ∀ a, μ (a * b) = 0) : b = 0 :=
  h.nondegenerate.2 b hb

/-- A positive real multiple of a C*-Frobenius functional is C*-Frobenius. -/
theorem smul (h : μ.IsCStarFrobenius) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • μ).IsCStarFrobenius := by
  have := h.finite
  refine of_pos fun a ha => ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (Complex.zero_lt_real.mpr hc) (h.pos a ha)

/-- A sum of C*-Frobenius functionals is C*-Frobenius. -/
theorem add (h₁ : μ.IsCStarFrobenius) (h₂ : ν.IsCStarFrobenius) :
    (μ + ν).IsCStarFrobenius := by
  have := h₁.finite
  refine of_pos fun a ha => ?_
  rw [LinearMap.add_apply]
  exact add_pos (h₁.pos a ha) (h₂.pos a ha)

/-- The zero functional on a nonzero algebra is not C*-Frobenius. -/
theorem not_zero [Nontrivial A] : ¬ (0 : A →ₗ[ℂ] ℂ).IsCStarFrobenius := fun h =>
  lt_irrefl (0 : ℂ) (by simpa using h.pos 1 one_ne_zero)

/-- The opposite of a C*-Frobenius functional on a nonzero algebra is not C*-Frobenius. -/
theorem not_neg [Nontrivial A] (h : μ.IsCStarFrobenius) : ¬ (-μ).IsCStarFrobenius := fun h' => by
  have h1 := apply_one_pos h
  have h2 := apply_one_pos h'
  rw [LinearMap.neg_apply, neg_pos] at h2
  exact lt_irrefl _ (h1.trans h2)

/-- A C*-Frobenius functional lives on a finite-dimensional algebra only. -/
theorem not_of_not_finiteDimensional (hA : ¬ FiniteDimensional ℂ A) : ¬ μ.IsCStarFrobenius :=
  fun h => hA h.finite

end General

/-! ### The algebra `ℂ` -/

/-- The functional `cLambdaCounit l` divides by `l`. -/
theorem cLambdaCounit_apply (l : ℝ) (x : ℂ) : cLambdaCounit l x = x / l := by
  rw [cLambdaCounit, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, div_eq_inv_mul]

/-- On the algebra `ℂ` the functional `x ↦ x / l` is C*-Frobenius exactly when `l > 0`. -/
theorem cLambdaCounit_iff (l : ℝ) : (cLambdaCounit l).IsCStarFrobenius ↔ 0 < l := by
  constructor
  · intro h
    have h1 := apply_one_pos h
    rw [cLambdaCounit_apply, one_div, ← Complex.ofReal_inv, Complex.zero_lt_real] at h1
    exact inv_pos.mp h1
  · intro hl
    refine of_pos fun a ha => ?_
    rw [cLambdaCounit_apply]
    have h1 : star a * a = ((Complex.normSq a : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h1, ← Complex.ofReal_div, Complex.zero_lt_real]
    exact div_pos (Complex.normSq_pos.mpr ha) hl

/-- The example `ℂ` with `μ x = x / 2`. -/
theorem cLambdaCounit_two : (cLambdaCounit 2).IsCStarFrobenius :=
  (cLambdaCounit_iff 2).mpr two_pos

/-- On `ℂ` the functional `x ↦ -x` is not C*-Frobenius. -/
theorem not_cLambdaCounit_neg_one : ¬ (cLambdaCounit (-1)).IsCStarFrobenius := fun h =>
  absurd ((cLambdaCounit_iff (-1)).mp h) (by norm_num)

/-- The form `(a, b) ↦ -(a * b)` on `ℂ` is nondegenerate: nondegeneracy does not give
positivity. -/
theorem nondegenerate_cLambdaCounit_neg_one :
    ((LinearMap.mul ℂ ℂ).compr₂ (cLambdaCounit (-1))).Nondegenerate := by
  have key : ∀ a b : ℂ, ((LinearMap.mul ℂ ℂ).compr₂ (cLambdaCounit (-1))) a b = -(a * b) := by
    intro a b
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', cLambdaCounit_apply]
    push_cast
    ring
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 := ha 1
    rwa [key, mul_one, neg_eq_zero] at h1
  · have h1 := hb 1
    rwa [key, one_mul, neg_eq_zero] at h1

/-- The functional `x ↦ 0 * x` on `ℂ`, the case `l = 0`, is not C*-Frobenius. -/
theorem not_cLambdaCounit_zero : ¬ (cLambdaCounit 0).IsCStarFrobenius := fun h =>
  lt_irrefl (0 : ℝ) ((cLambdaCounit_iff 0).mp h)

/-! ### Matrices -/

section Matrix

open scoped Matrix.Norms.L2Operator

/-- The trace of square complex matrices is C*-Frobenius. -/
theorem trace_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.traceLinearMap n ℂ ℂ).IsCStarFrobenius := by
  refine of_pos fun a ha => ?_
  rw [Matrix.traceLinearMap_apply, Matrix.star_eq_conjTranspose]
  refine lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg ?_
  exact fun h => ha (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm)

/-- The upper left entry of a `2 × 2` matrix is a positive functional that vanishes at
`star a * a` for a nonzero matrix `a`: it is not C*-Frobenius. -/
theorem not_entry_matrix :
    ¬ (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)).IsCStarFrobenius := by
  intro h
  have h1 := h.pos (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) (by
    intro h0
    have := congrFun (congrFun h0 0) 1
    simp at this)
  rw [Matrix.entryLinearMap_apply, Matrix.star_eq_conjTranspose] at h1
  simp [Matrix.mul_apply] at h1

end Matrix

/-! ### Infinite dimension -/

/-- No functional on the bounded operators of an infinite-dimensional Hilbert space is
C*-Frobenius. -/
theorem not_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (μ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : ¬ μ.IsCStarFrobenius := by
  intro h
  have hfin : FiniteDimensional ℂ (H →L[ℂ] H) := h.finite
  apply hH
  by_cases hne : ∃ u : H, u ≠ 0
  · obtain ⟨u, hu⟩ := hne
    have hsurj : Function.Surjective
        (ContinuousLinearMap.apply ℂ H u : (H →L[ℂ] H) →L[ℂ] H).toLinearMap := by
      intro y
      refine ⟨((inner ℂ u u)⁻¹ : ℂ) • (innerSL ℂ u).smulRight y, ?_⟩
      change (inner ℂ u u)⁻¹ • (inner ℂ u u • y) = y
      rw [smul_smul, inv_mul_cancel₀ (inner_self_ne_zero.mpr hu), one_smul]
    exact Module.Finite.of_surjective _ hsurj
  · have : Subsingleton H := ⟨fun a b => by
      by_contra hab
      exact hne ⟨a - b, sub_ne_zero.mpr hab⟩⟩
    infer_instance

end LinearMap.IsCStarFrobenius

/-! ## The tensor product of Hilbert spaces -/

section HilbertSpaces

open CategoryTheory MonoidalCategory UniformSpace

attribute [local instance] Hil.Aux.innerProductSpaceComplexULift
open scoped TensorProduct InnerProductSpace

namespace Hil

universe u

/-- The bounded linear map underlying a morphism. -/
def toCLM {X Y : Hil.{u}} (f : X ⟶ Y) : X →L[ℂ] Y := f

/-! ### The tensor product -/

/-- The inner product of pure tensors is the product of the inner products. -/
theorem inner_tmulL (X Y : Hil.{u}) (x x' : X) (y y' : Y) :
    ⟪tmulL X Y x y, tmulL X Y x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ :=
  (Completion.inner_coe _ _).trans (TensorProduct.inner_tmul ..)

/-- The norm of a pure tensor is the product of the norms. -/
theorem norm_tmulL (X Y : Hil.{u}) (x : X) (y : Y) :
    ‖tmulL X Y x y‖ = ‖x‖ * ‖y‖ :=
  (Completion.norm_coe _).trans (TensorProduct.norm_tmul x y)

/-- The tensor product of two morphisms on pure tensors. -/
theorem tensorHom_tmulL {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (x : X₁) (y : X₂) :
    toCLM (f ⊗ₘ g) (tmulL X₁ X₂ x y) = tmulL Y₁ Y₂ (toCLM f x) (toCLM g y) :=
  (ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL f g) (x ⊗ₜ y)).trans
    (congrArg _ (TensorProduct.mapL_tmul f g x y))

/-- The associator rebrackets pure tensors. -/
theorem associatorEquiv_tmulL (X Y Z : Hil.{u}) (x : X) (y : Y) (z : Z) :
    associatorEquiv X Y Z (tmulL (X ⊗ Y) Z (tmulL X Y x y) z) =
      tmulL X (Y ⊗ Z) x (tmulL Y Z y z) := by
  change Aux.completionAssoc X Y Z
    ((((x ⊗ₜ[ℂ] y : X ⊗[ℂ] Y) : Completion (X ⊗[ℂ] Y)) ⊗ₜ[ℂ] z : _ ⊗[ℂ] Z) : Completion _) =
      ((x ⊗ₜ[ℂ] ((y ⊗ₜ[ℂ] z : Y ⊗[ℂ] Z) : Completion (Y ⊗[ℂ] Z)) : X ⊗[ℂ] _) : Completion _)
  unfold Aux.completionAssoc
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  rw [(LinearIsometryEquiv.symm_apply_eq _).2 (ContinuousLinearMap.completion_apply_coe
    (TensorProduct.mapIsometry (Completion.toComplₗᵢ : X ⊗[ℂ] Y →ₗᵢ[ℂ] _)
      (LinearIsometry.id : Z →ₗᵢ[ℂ] Z)).toContinuousLinearMap ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)).symm]
  exact (congrArg _ (ContinuousLinearMap.completion_apply_coe _ _)).trans
    (ContinuousLinearMap.completion_apply_coe _ _)

/-- The associator of the monoidal structure rebrackets pure tensors. -/
theorem associator_hom_tmulL (X Y Z : Hil.{u}) (x : X) (y : Y) (z : Z) :
    toCLM (α_ X Y Z).hom (tmulL (X ⊗ Y) Z (tmulL X Y x y) z) =
      tmulL X (Y ⊗ Z) x (tmulL Y Z y z) :=
  associatorEquiv_tmulL X Y Z x y z

/-- The left unitor multiplies by the scalar. -/
theorem leftUnitorEquiv_tmulL (X : Hil.{u}) (c : ℂ) (x : X) :
    leftUnitorEquiv X (tmulL (𝟙_ Hil.{u}) X (ULift.up c) x) = c • x := by
  change Aux.completionLid X
    (((ULift.up c : ULift.{u} ℂ) ⊗ₜ[ℂ] x : ULift.{u} ℂ ⊗[ℂ] X) : Completion _) = _
  rw [Aux.completionLid, LinearIsometryEquiv.trans_apply, Aux.completionCongrEquiv]
  have h1 := ContinuousLinearMap.completion_apply_coe
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.ulift ℂ ℂ)
      (LinearIsometryEquiv.refl ℂ X)).trans
        (TensorProduct.lidIsometry ℂ X)).toLinearIsometry.toContinuousLinearMap
    ((ULift.up c : ULift.{u} ℂ) ⊗ₜ[ℂ] x)
  have h2 : Aux.completionEquivSelf ((c • x : X) : Completion X) = c • x := by
    simp only [Aux.completionEquivSelf, LinearIsometryEquiv.symm_apply_eq,
      LinearIsometryEquiv.coe_ofSurjective, Completion.coe_toComplₗᵢ]
  exact (congrArg Aux.completionEquivSelf h1).trans h2

/-- The right unitor multiplies by the scalar. -/
theorem rightUnitorEquiv_tmulL (X : Hil.{u}) (x : X) (c : ℂ) :
    rightUnitorEquiv X (tmulL X (𝟙_ Hil.{u}) x (ULift.up c)) = c • x := by
  change Aux.completionRid X
    ((x ⊗ₜ[ℂ] (ULift.up c : ULift.{u} ℂ) : X ⊗[ℂ] ULift.{u} ℂ) : Completion _) = _
  rw [Aux.completionRid, LinearIsometryEquiv.trans_apply, Aux.completionCongrEquiv]
  have h1 := ContinuousLinearMap.completion_apply_coe
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ X)
      (LinearIsometryEquiv.ulift ℂ ℂ)).trans
        (TensorProduct.ridIsometry ℂ X)).toLinearIsometry.toContinuousLinearMap
    (x ⊗ₜ[ℂ] (ULift.up c : ULift.{u} ℂ))
  have h2 : Aux.completionEquivSelf ((c • x : X) : Completion X) = c • x := by
    simp only [Aux.completionEquivSelf, LinearIsometryEquiv.symm_apply_eq,
      LinearIsometryEquiv.coe_ofSurjective, Completion.coe_toComplₗᵢ]
  exact (congrArg Aux.completionEquivSelf h1).trans h2

/-- The symmetry swaps the factors of a pure tensor. -/
theorem braidingEquiv_tmulL (X Y : Hil.{u}) (x : X) (y : Y) :
    braidingEquiv X Y (tmulL X Y x y) = tmulL Y X y x :=
  ContinuousLinearMap.completion_apply_coe
    (TensorProduct.commIsometry ℂ X Y).toLinearIsometry.toContinuousLinearMap (x ⊗ₜ y)

/-- The symmetry of the monoidal structure swaps the factors of a pure tensor. -/
theorem braiding_hom_tmulL (X Y : Hil.{u}) (x : X) (y : Y) :
    toCLM (β_ X Y).hom (tmulL X Y x y) = tmulL Y X y x :=
  braidingEquiv_tmulL X Y x y

/-- The isomorphism of an isometric isomorphism is that map. -/
theorem isoOfLinearIsometryEquiv_hom_apply {X Y : Hil.{u}} (e : X ≃ₗᵢ[ℂ] Y) (x : X) :
    toCLM (Aux.isoOfLinearIsometryEquiv e).hom x = e x :=
  rfl

/-- The isomorphism of an isometric isomorphism is unitary: its inverse is its adjoint. -/
theorem isoOfLinearIsometryEquiv_inv {X Y : Hil.{u}} (e : X ≃ₗᵢ[ℂ] Y) :
    toCLM (Aux.isoOfLinearIsometryEquiv e).inv =
      ContinuousLinearMap.adjoint (toCLM (Aux.isoOfLinearIsometryEquiv e).hom) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y x
  change ⟪e.symm y, x⟫_ℂ = ⟪y, e x⟫_ℂ
  rw [← e.inner_map_map, e.apply_symm_apply]

/-- Passing from isometric isomorphisms to isomorphisms of the category respects identities and
composites: the identity isometry gives the identity isomorphism, and a composite of two
isometries gives the composite of their isomorphisms. -/
theorem isoOfLinearIsometryEquiv_refl_trans {X Y Z : Hil.{u}} (e : X ≃ₗᵢ[ℂ] Y)
    (e' : Y ≃ₗᵢ[ℂ] Z) :
    Aux.isoOfLinearIsometryEquiv (LinearIsometryEquiv.refl ℂ X) = Iso.refl X ∧
      Aux.isoOfLinearIsometryEquiv (e.trans e') =
        Aux.isoOfLinearIsometryEquiv e ≪≫ Aux.isoOfLinearIsometryEquiv e' :=
  ⟨rfl, rfl⟩

/-- The unit object is the line `ℂ`. -/
theorem finrank_tensorUnit : Module.finrank ℂ (𝟙_ Hil.{u}) = 1 := by
  change Module.finrank ℂ (ULift.{u} ℂ) = 1
  rw [LinearEquiv.finrank_eq (ULift.moduleEquiv (R := ℂ) (M := ℂ)), Module.finrank_self]

end Hil

end HilbertSpaces
