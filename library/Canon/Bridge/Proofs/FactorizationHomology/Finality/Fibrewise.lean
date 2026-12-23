import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase

/-!
# Fibrewise equivalences of right fibrations

A map of right fibrations over a quasicategory which is a weak equivalence on the fibre over every
vertex is final over the base: the fibres are the base changes along the slices under the
vertices.

## Main results

* `SSet.isWeakEquivalence_baseChange_fibrewise`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace SSet

variable {S K E : SSet.{u}}

/-- A fibrewise weak equivalence of right fibrations is final over the base. -/
theorem isWeakEquivalence_baseChange_fibrewise {p : K ⟶ S}
    (hp : IsRightFibration_o p) (v : E ⟶ K) (hvp : IsRightFibration_o (v ≫ p))
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence ((vertexFibre p x).fromPreimage v))
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl) := by
  let hb := coconeSpace_o.constantCocone_apex s
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (coconeSpace_o.isWeakEquivalence_fibreInclusion s hvp)).1 ?_
  have e : baseChange.fibreInclusion (coconeSpace_o.apex s) hb (v ≫ p) ≫
      baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) (π' := p) v rfl =
        (vertexFibre p s).fromPreimage v ≫
          baseChange.fibreInclusion (coconeSpace_o.apex s) hb p := rfl
  refine (congrArg Canon.IsWeakEquivalence e).mpr ?_
  exact (h s).comp (coconeSpace_o.isWeakEquivalence_fibreInclusion s hp)

end SSet
