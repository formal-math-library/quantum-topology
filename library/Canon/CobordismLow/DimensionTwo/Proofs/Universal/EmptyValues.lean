import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# The values at members without points

A labelled bordism without points is one over no label.  The values over no label are connected,
so a map out of the bordisms with given critical points has all its values at members without
points in the component of the images of the values over no label.

## Main results

* `CobordismLow.DimensionTwo.DualPart.map_noLabel_of_part_eq_empty`
* `CobordismLow.DimensionTwo.DualPart.π₀_mk_value_of_part_eq_empty`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType criticalSub CriticalData)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

/-- The map of labels into one label out of none, at any index. -/
abbrev intoOne (k : Fin 2 → SimplexCategory) : Local.Index.mk 0 k ⟶ Local.Index.mk 1 k :=
  (SegalGamma.ofFun (m' := 1) ![], 𝟙 _)

/-- Forgetting the one label, at any index. -/
abbrev outOfOne (k : Fin 2 → SimplexCategory) : Local.Index.mk 1 k ⟶ Local.Index.mk 0 k :=
  (SegalGamma.ofFun (m' := 0) ![0], 𝟙 _)

variable {k : Fin 2 → SimplexCategory} {L : SimplexCategoryᵒᵖ}

/-- **A bordism without points is one over no label.** -/
theorem map_noLabel_of_part_eq_empty
    (σ : ((Opens.fieldBord labelType).obj (Local.Index.mk 1 k)).obj L)
    (h : ∀ β, (σ : StructuredFamily (fieldStructure labelType) _ _ _).family.part β = ∅) :
    ((Opens.fieldBord labelType).map (intoOne k)).app L
      (((Opens.fieldBord labelType).map (outOfOne k)).app L σ) = σ := by
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext ?_ (funext fun β ↦ ?_))
    fun p hp _ ↦ ?_
  · refine funext fun i ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_) <;>
      simp [StructuredFamily.reindex, StructuredFamily.family, BordismFamily.reindex,
        IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
  · rw [h β]
    exact eq_empty_iff_forall_notMem.2 fun p hp ↦ hp.2.choose.elim0
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact (hβ.2.choose.elim0 : False).elim

variable {Z : Local.Diagram 2}

/-- **The values at members without points are those over no label**, up to a path. -/
theorem π₀_mk_value_of_part_eq_empty (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {Q : CriticalData → Prop} (y : (mapSpace (criticalSub Q).toDiagram Z) _⦋0⦌)
    (z : ((criticalSub Q).toDiagram.obj (Local.Index.mk 1 k)) _⦋0⦌)
    (h : ∀ β, (z.1 : StructuredFamily (fieldStructure labelType) _ _ _).family.part β = ∅)
    (p : (Z.obj (Local.Index.mk 0 k)) _⦋0⦌) :
    SSet.π₀.mk ((Generation.vertexApp y (Local.Index.mk 1 k)).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((Z.map (intoOne k)).app (op ⦋0⦌) p) := by
  let w := ((criticalSub Q).toDiagram.map (outOfOne k)).app (op ⦋0⦌) z
  have hw : ((criticalSub Q).toDiagram.map (intoOne k)).app (op ⦋0⦌) w = z :=
    Subtype.ext (map_noLabel_of_part_eq_empty z.1 h)
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Generation.vertexApp_naturality y (intoOne k)) (op ⦋0⦌)) w
  have := subsingleton_π₀_gammaZero hZ (op k)
  rw [← hw]
  refine (congrArg SSet.π₀.mk hn).trans ?_
  refine (SSet.mapπ₀_mk (Z.map (intoOne k)) _).symm.trans ((congrArg
    (SSet.mapπ₀ (Z.map (intoOne k))) (Subsingleton.elim (α := SSet.π₀
      (((Functor.curry.obj Z).obj (0 : ℕ)).obj (op k))) _ _)).trans (SSet.mapπ₀_mk _ p))

end CobordismLow.DimensionTwo.DualPart

end
