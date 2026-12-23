/-
The sides of surfaces with both vertices at one point as one family.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport

/-!
# The sides of surfaces as one family

The sides of the members of a family of surfaces with both vertices at one point are the values of
one map of spaces into the pinned space of steps, the pinned side of the values at the first end of
the interval, and the path of the side along a path of members is the image of that path.  So
comparisons of sides by homotopies of values are natural along paths of members.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.surfaceMaps`: the rectangles of the members.
* `FusionFieldTheory.CosliceTwo.SquareValues.sideMap`: **the sides as one map.**
* `FusionFieldTheory.CosliceTwo.SquareValues.comp_sideMap`, `sideMap_app`: its paths and values.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {W : SSet.{0}}

/-- The rectangles of the members of a family of surfaces of any length. -/
def surfaceMaps {n : SimplexCategory} (j : W ⟶ (surfaces Z m z).obj (op n)) :
    RectangleMaps (endsDomain Z m (totalPoint Z m z)) W n where
  map f g h := j ≫ surfaceRestrict Z m z f g h
  map_map f g h s t := (Category.assoc _ _ _).trans
    (congrArg (j ≫ ·) (surfaceRestrict_map Z m z f g h s t))

variable {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}

/-- When both vertices of all members are one point, so are their rectangles there. -/
theorem surfaceMaps_self (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
    (i : ⦋0⦌ ⟶ ⦋1⦌) : (surfaceMaps j).map i i (isBelow_self i) =
      SSet.const ((surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)) := by
  have e : ∀ (l : ⦋0⦌ ⟶ ⦋1⦌) (h : IsBelow l l), l = i →
      surfaceRestrict Z m z l l h = surfaceRestrict Z m z i i (isBelow_self i) := by
    rintro l h rfl
    rfl
  refine (congrArg (j ≫ ·) ((e _ _ (Category.id_comp i)).symm.trans
    (map_surfaceRestrict Z m z i (𝟙 _) (𝟙 _) (isBelow_self _)).symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hj i)).trans (SSet.const_comp _ _))

namespace SquareValues

variable {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)

/-- The values at the first end of the interval are those at the constant chain. -/
theorem atChain_value_app (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (atChain 0 _ ≫ V.value).app q = V.valueMap (SimplexCategory.const (q.unop 1) ⦋1⦌ 0) := by
  ext l x
  rfl

variable (p) in
/-- The mark of the point at the first end of the interval. -/
abbrev pointMark : levelPoint (stepSpace Y) 0 :=
  V.vertexMark (surfaceData p) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)

include hj in
/-- The values of the members at the vertices are the mark of the point. -/
theorem hasVertices_surfaceMaps :
    ((surfaceMaps j).postcomp (atChain 0 _ ≫ V.value)).HasVertices fun _ ↦ V.pointMark p :=
  fun i ↦ (congrArg₂ (· ≫ ·) (surfaceMaps_self hj i) (V.atChain_value_app _)).trans
    ((SSet.const_comp _ _).trans (congrArg SSet.const (V.valueMap_app _ _)))

/-- **The sides of all members as one map** into the pinned space of steps. -/
def sideMap : W ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  pinnedSide ⟨V.head_start, V.head_end⟩ (V.hasVertices_surfaceMaps hj)

/-- **The path of the side along a path of members is the image of the path.** -/
theorem comp_sideMap (δ : Δ[1] ⟶ W) : δ ≫ V.sideMap hj = V.sidePath hj δ := by
  have hk : ∀ v : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := fun _ ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have key : ∀ {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
      (h : IsBelow f g), c = SimplexCategory.const b ⦋1⦌ 0 →
      δ ≫ ((surfaceMaps j).postcomp (atChain 0 _ ≫ V.value)).map f g h =
        V.valuePath (surfacePath (δ ≫ j)) c f g h := by
    rintro a b c f g h rfl
    refine (congrArg (fun t ↦ δ ≫ (j ≫ surfaceRestrict Z m z f g h) ≫ t)
      (V.atChain_value_app (op (pairIndex a b)))).trans ?_
    simp only [valuePath, surfacePath, Category.assoc]
    rfl
  refine comp_pinFamily _ δ _ (key _ _ _ _ rfl) (funext fun v ↦ ?_) fun v ↦ ?_
  · have h := ((SSet.comp_const δ _).symm.trans
      (congrArg (δ ≫ ·) (V.hasVertices_surfaceMaps hj
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe 0 1 (by decide))).symm)).trans
      ((key _ _ _ _ (hk v)).trans
        (V.valuePath_self (surfacePath (δ ≫ j)) (isFixed_closedPath hj δ) _ _))
    exact eq_of_const_eq ((SSet.comp_const (intervalVertex 0) _).symm.trans
      ((congrArg (intervalVertex 0 ≫ ·) h).trans (SSet.comp_const _ _)))
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (CartesianMonoidalCategory.whiskerLeft_snd _ _)).trans
            ((Category.assoc _ _ _).trans ?_))))
      exact (congrArg (snd _ _ ≫ ·) (key _ _ _ _ (hk v))).trans
        (CartesianMonoidalCategory.lift_fst _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans
          ((CartesianMonoidalCategory.whiskerLeft_fst _ _).trans
            (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- **The values of the map are the sides.** -/
theorem sideMap_app (c : W _⦋0⦌) :
    (V.sideMap hj).app (op ⦋0⦌) c = (V.closedSide (hW := hW) hj c).edge := by
  have h := (congrArg SSet.yonedaEquiv (congrArg (intervalVertex 0 ≫ ·)
    (V.comp_sideMap hj (SSet.const c)))).trans (V.pathEnd_rowPath _ 0 _ _ _ _)
  refine Eq.trans ?_ (h.trans (congrArg (fun D ↦ V.rowPoint D _ _ _ _)
    (surfaceData_end (j := j) (e := 0) (SSet.comp_const _ _))))
  exact ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (SSet.comp_const _ _)).trans (SSet.const_comp _ _)))).trans
      (SSet.yonedaEquiv_const _)).symm

end SquareValues

end FusionFieldTheory.CosliceTwo
