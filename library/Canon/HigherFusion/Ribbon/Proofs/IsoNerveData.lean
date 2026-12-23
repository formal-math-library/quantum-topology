import Canon.Lemmas.HigherFusion.Ribbon.IsoNerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Paths under maps to a classification diagram

The map from a simplicial space to the classification diagram of a category that level data give
sends a path of objects to the image of the path of the walking isomorphism.

## Main results

* `HigherFusion.Ribbon.LevelData.toIsoNerve_app_path`
-/

open CategoryTheory Simplicial Opposite HigherCat SSet
open InfinityCat (vertexOf)

noncomputable section

namespace HigherFusion.Ribbon

/-- The path in the classification diagram of the walking isomorphism. -/
def walkingPath : ((isoNerve WalkingIso.{0}) _⦋0⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (C := Core (Fin 1 ⥤ WalkingIso.{0}))
    (X₀ := Core.mk (ComposableArrows.mk₀ WalkingIso.zero))
    (X₁ := Core.mk (ComposableArrows.mk₀ WalkingIso.one))
    ⟨NatIso.ofComponents (fun _ => WalkingIso.iso) fun _ => Subsingleton.elim _ _⟩

namespace LevelData

variable {X : SimplicialObject SSet.{0}} {C : Type} [SmallCategory C] (D : LevelData X C)

/-- At an edge of the level `0` the map is the image of the path of the walking isomorphism by
the functor of its isomorphism. -/
theorem toIsoNerve_app_path {x y : (X _⦋0⦌) _⦋0⦌} (g : Edge x y) :
    (D.toIsoNerve.app (op ⦋0⦌)).app (op ⦋1⦌) g.edge =
      ((isoNerveMap (WalkingIso.fromIso (D.iso g))).app (op ⦋0⦌)).app (op ⦋1⦌) walkingPath := by
  refine (D.toIsoNerve_app_chainIso g).trans ?_
  have hv : ∀ z : (X _⦋0⦌) _⦋0⦌, vertexOf (X := vertexRow X) z 0 = z :=
    InfinityCat.vertexOf_zero_self (X := vertexRow X)
  refine ComposableArrows.ext₁ (congrArg Core.mk (ComposableArrows.ext₀ (congrArg D.obj (hv x))))
    (congrArg Core.mk (ComposableArrows.ext₀ (congrArg D.obj (hv y)))) ?_
  refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (core_conj_app _ _ _ 0).symm
  refine D.iso_eq_of_edge_eq (hv x) (hv y) _ _ ?_
  change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋1⦌) g.edge = g.edge
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
    op_id, X.map_id]
  rfl

end LevelData

end HigherFusion.Ribbon
