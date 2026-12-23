import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex

/-!
# Bordisms without critical points are constant in the last direction

A surface without critical points of the last time straightens into a product with the interval,
so the degeneracy of the last index is a weak equivalence on the bordisms without critical points.
In particular each of them is joined to one that is degenerate in that direction.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_regularSub_degeneracy`
* `CobordismLow.Slices.isWeakEquivalence_noCriticalSub_degeneracy`
* `CobordismLow.Slices.exists_π₀_mk_degeneracy`
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

/-- Forgetting the last index makes the degeneracy invertible. -/
theorem isIso_forgetLast_counit (d : Local.Index 2) :
    IsIso (forgetLast.map (appendLastAdjunction.counit.app d)) := by
  have : IsIso (appendLastAdjunction.unit.app (forgetLast.obj d)) := by
    rw [isIso_prod_iff]
    exact ⟨inferInstanceAs (IsIso (𝟙 _)), inferInstanceAs (IsIso
      ((eqToHom (appendZeroFunctor_comp_initFunctor 1)).app (forgetLast.obj d).2.unop).op)⟩
  exact IsIso.of_isIso_fac_left (appendLastAdjunction.right_triangle_components d)

/-- **The degeneracy of the last index is a weak equivalence on bordisms without critical
points.** -/
theorem isWeakEquivalence_regularSub_degeneracy (d : Local.Index 2) :
    Canon.IsWeakEquivalence ((regularSub (framingStructure 2)).toDiagram.map
      (appendLastAdjunction.counit.app d)) := by
  have := isIso_forgetLast_counit d
  have e := toRegular.naturality (appendLastAdjunction.counit.app d)
  have h : ∀ d', Canon.IsWeakEquivalence (toRegular.app d') := fun d' ↦
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRegular_app d')
  refine (Canon.IsWeakEquivalence.comp_iff_right (h _)).1 ?_
  rw [← e]
  have : IsIso ((forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions)).map
      (appendLastAdjunction.counit.app d)) :=
    inferInstanceAs (IsIso ((Opens.fieldBord (colouredFrameType Directions)).map
      (forgetLast.map _)))
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (h d)

/-- The same for the labelled bordisms without critical points. -/
theorem isWeakEquivalence_noCriticalSub_degeneracy (d : Local.Index 2) :
    Canon.IsWeakEquivalence (Generation.noCriticalSub.toDiagram.map
      (appendLastAdjunction.counit.app d)) := by
  rw [show Generation.noCriticalSub = regularSub (fieldStructure Framed.labelType) from
    criticalSub_false_eq]
  have h : ∀ d', Canon.IsWeakEquivalence (forgetRegular.app d') := fun d' ↦
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_forgetRegular_app d')
  refine (Canon.IsWeakEquivalence.comp_iff_left (h d)).1 ?_
  exact (forgetRegular.naturality (appendLastAdjunction.counit.app d)) ▸
    (h _).comp (isWeakEquivalence_regularSub_degeneracy d)

/-- Each bordism without critical points lies in the component of a degenerate one. -/
theorem exists_π₀_mk_degeneracy (d : Local.Index 2)
    (y : (Generation.noCriticalSub.toDiagram.obj d) _⦋0⦌) :
    ∃ z : (Generation.noCriticalSub.toDiagram.obj (appendLast.obj (forgetLast.obj d))) _⦋0⦌,
      SSet.π₀.mk ((Generation.noCriticalSub.toDiagram.map
        (appendLastAdjunction.counit.app d)).app (op ⦋0⦌) z) = SSet.π₀.mk y := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_noCriticalSub_degeneracy d).bijective_mapπ₀.2 (.mk y)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  exact ⟨z, (SSet.mapπ₀_mk _ z).symm.trans hc⟩

end CobordismLow.Slices
