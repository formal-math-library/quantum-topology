/-
The cohomology of the closed disc and of the disc relative to its circle.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Area
import Canon.FieldTheory.BVBFV.Models.Disc.Exact
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.ProductStokes

/-!
# The residual fields of the disc

On the closed disc with the circle in the `A`-representation the residual fields are the constants
and the multiples of the area form; the two are dual for the integral of the product.

## Main definitions and results

* `BVBFV.ClosedDisc.disc`: the disc with the circle in the `A`-representation.
* `BVBFV.ClosedDisc.constantOne`, `BVBFV.ClosedDisc.areaForm`: the two forms.
* `BVBFV.ClosedDisc.valueClass_bijective`, `BVBFV.ClosedDisc.integralClass_bijective`: their classes
  are bases of `H⁰(D)` and of `H²(D, ∂D)`.
* `BVBFV.ClosedDisc.subsingleton_cohomologyA`, `BVBFV.ClosedDisc.subsingleton_cohomologyB`: the
  other groups vanish.
-/

open scoped Manifold ContDiff ComplexConjugate Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- The closed disc with the circle in the `A`-representation. -/
abbrev disc : PolarisedManifold 1 := closedDisc Set.univ isClopen_univ

/-- The constant one. -/
def constantOne : disc.closedB 0 :=
  ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (1 + 1)) x) (Fin 0)
      (1 : ℝ), isSmoothForm_constOfIsEmpty_const 1, fun _ hy => absurd (Set.mem_univ _) hy⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- The normalised area form, whose restriction to the circle vanishes by degree. -/
def areaForm : disc.closedA 2 :=
  ⟨⟨area, isSmoothForm_turn.extDeriv, fun _ _ =>
      PolarisedManifold.alternating_eq_zero (m := 1) one_lt_two _⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv isSmoothForm_turn)⟩

/-- A closed function is constant. -/
theorem closedB_zero_apply (β : disc.closedB 0) (x y : disc.M) :
    β.1.1 x ![] = β.1.1 y ![] := by
  have : PreconnectedSpace disc.M :=
    inferInstanceAs (PreconnectedSpace (ClosedBall (1 + 1)))
  exact eq_of_extDeriv_eq_zero β.1.2.1 (LinearMap.mem_ker.1 β.2) x y

/-- The centre of the disc. -/
def centre : disc.M := ClosedBall.mk 0 (by simp)

/-- The product with a constant integrates to the constant times the integral. -/
theorem wedgeIntegral_eq_value_mul (β : disc.closedB 0) (α : disc.closedA 2) :
    disc.wedgeIntegral β.1.1 α.1.1 =
      β.1.1 centre ![] * Manifold.integral (𝓡∂ (1 + 1)) disc.orientation α.1.1 := by
  have h : wedgeForms β.1.1 α.1.1 = β.1.1 centre ![] • α.1.1 := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (LocalCohomology.wedgeAt_degree_zero
      (E := EuclideanSpace ℝ (Fin (1 + 1))) _ _ v).trans ?_
    exact congrArg (· * α.1.1 x v) (closedB_zero_apply β x centre)
  rw [PolarisedManifold.wedgeIntegral, h]
  exact integral_smul_top _ finrank_euclideanSpace_fin.symm _ _

/-- The value of a constant class. -/
def valueClass : disc.cohomologyB 0 →ₗ[ℝ] ℝ :=
  (disc.exists_cohomologyPairing 2 0).choose.flip (disc.classA 2 areaForm)

theorem valueClass_classB (β : disc.closedB 0) :
    valueClass (disc.classB 0 β) = β.1.1 centre ![] :=
  ((disc.exists_cohomologyPairing 2 0).choose_spec β areaForm).trans
    ((wedgeIntegral_eq_value_mul β areaForm).trans
      ((congrArg (β.1.1 centre ![] * ·) integral_area).trans (mul_one _)))

/-- The integral of the classes relative to the circle. -/
def integralClass : disc.cohomologyA 2 →ₗ[ℝ] ℝ :=
  (disc.exists_cohomologyPairing 2 0).choose (disc.classB 0 constantOne)

theorem integralClass_classA (α : disc.closedA 2) :
    integralClass (disc.classA 2 α) = Manifold.integral (𝓡∂ (1 + 1)) disc.orientation α.1.1 :=
  ((disc.exists_cohomologyPairing 2 0).choose_spec constantOne α).trans
    ((wedgeIntegral_eq_value_mul constantOne α).trans (one_mul _))

/-- The pairing of a constant with a class relative to the circle. -/
theorem wedgeIntegral_zero_two (β : disc.closedB 0) (α : disc.closedA 2) :
    disc.wedgeIntegral β.1.1 α.1.1 =
      valueClass (disc.classB 0 β) * integralClass (disc.classA 2 α) := by
  rw [wedgeIntegral_eq_value_mul, integralClass_classA, valueClass_classB]

/-- The class of the constant one is a basis of the cohomology of the disc in degree zero. -/
theorem valueClass_bijective : Function.Bijective valueClass := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun t =>
    ⟨t • disc.classB 0 constantOne, ?_⟩⟩
  · obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ x
    refine disc.eq_zero_of_wedgeIntegral_right (p := 2) rfl β fun α => ?_
    rw [wedgeIntegral_zero_two]
    exact mul_eq_zero_of_left hx _
  · rw [map_smul, valueClass_classB]
    exact mul_one t

/-- The class of the area form is a basis of the cohomology relative to the circle in degree two. -/
theorem integralClass_bijective : Function.Bijective integralClass := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun t =>
    ⟨t • disc.classA 2 areaForm, ?_⟩⟩
  · obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
    refine disc.eq_zero_of_wedgeIntegral_left (q := 0) rfl α fun β => ?_
    rw [wedgeIntegral_zero_two]
    exact mul_eq_zero_of_right _ hx
  · rw [map_smul, integralClass_classA]
    exact (congrArg (t * ·) integral_area).trans (mul_one t)

/-- The cohomology of the disc vanishes in positive degrees. -/
theorem subsingleton_cohomologyB (q : ℕ) : Subsingleton (disc.cohomologyB (q + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨ζ, hζ, h⟩ := ClosedBall.exists_extDeriv_eq β.1.2.1 (LinearMap.mem_ker.1 β.2)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  exact ⟨⟨ζ, hζ, fun _ hy => absurd (Set.mem_univ _) hy⟩, h⟩

/-- The cohomology relative to the circle vanishes below and above the dimension. -/
theorem subsingleton_cohomologyA {p : ℕ} (hp : p ≠ 2) : Subsingleton (disc.cohomologyA p) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rcases lt_or_gt_of_ne hp with h | h
  · obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨q, hq⟩ : ∃ q, q + 1 + p = 1 + 1 := ⟨1 - p, by omega⟩
    refine disc.eq_zero_of_wedgeIntegral_left hq α fun β => ?_
    obtain ⟨Φ, hΦ⟩ := disc.exists_cohomologyPairing p (q + 1)
    have := subsingleton_cohomologyB q
    rw [← hΦ, Subsingleton.elim (disc.classB (q + 1) β) 0]
    exact Φ.map_zero₂ _
  · exact disc.cohomologyA_eq_zero h x

end BVBFV.ClosedDisc
