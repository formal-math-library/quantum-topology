/-
First cohomology classes and their values on closed curves.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyAbsolute
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# A first cohomology class with given values

Relative to the empty set the two parts of the library have the same classes, and there every homomorphism on
first homology is the value of exactly one class.

## Main results

* `AlgebraicTopology.singularCohomologyB.exists_evalLoop_eq_hom`: a class with given values.
* `AlgebraicTopology.singularCohomologyB.eq_of_evalLoop_circleLoop_eq`: the values determine it.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- **A class with given values on closed curves.** -/
theorem singularCohomologyB.exists_evalLoop_eq_hom (θ : Canon.singularHomology 1 X →+ A) :
    ∃ w : singularCohomologyB ℤ X A 1, ∀ γ : C(Circle, X),
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ) w =
        θ (Canon.loopHomologyClass γ) := by
  obtain ⟨c, hc⟩ := Canon.RelativeCohomologyOne.bijective_toHomologyHom_empty.2 θ
  refine ⟨relativeCohomology.forget ℤ X A ∅ 1 ((relativeCohomology.equivOther ∅).symm c),
    fun γ => ?_⟩
  rw [singularCohomologyB.evalLoop_forget,
    ← relativeCohomology.toHomologyHom_equivOther_loopHomologyClass, AddEquiv.apply_symm_apply, hc]

/-- Every class comes from a class relative to the empty set. -/
theorem relativeCohomology.surjective_forget_empty :
    Function.Surjective (relativeCohomology.forget ℤ X A ∅ 1) := fun w => by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  have hmem : (φ : singularCochain X A 1) ∈ relativeCocycles ℤ X A ∅ 1 := by
    refine ⟨LinearMap.mem_ker.2 ?_, φ.2⟩
    rw [singularCochainMap_restrict_eq_zero_iff]
    intro σ hσ
    exact absurd (hσ (stdSimplex.vertex 0)) id
  exact ⟨Submodule.Quotient.mk ⟨_, hmem⟩, rfl⟩

/-- **The values on closed curves determine a class.** -/
theorem singularCohomologyB.eq_of_evalLoop_circleLoop_eq {w w' : singularCohomologyB ℤ X A 1}
    (h : ∀ γ : C(Circle, X),
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ) w =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ) w') : w = w' := by
  obtain ⟨c, rfl⟩ := relativeCohomology.surjective_forget_empty w
  obtain ⟨c', rfl⟩ := relativeCohomology.surjective_forget_empty w'
  refine congrArg _ ((relativeCohomology.equivOther ∅).injective
    (Canon.RelativeCohomologyOne.bijective_toHomologyHom_empty.1
      (Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_)))
  rw [Canon.closedCurveClass_eq_loopHomologyClass,
    relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
    relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
    ← singularCohomologyB.evalLoop_forget, ← singularCohomologyB.evalLoop_forget]
  exact h γ

end AlgebraicTopology

end
