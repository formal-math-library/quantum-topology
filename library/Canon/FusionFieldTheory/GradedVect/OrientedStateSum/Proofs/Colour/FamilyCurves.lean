import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactCurves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.LiftFamily
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CircleEdgeLoops

/-!
# The shifted cells of the family of lifts

A natural map into a power by a parameter is a natural family over that parameter. So the family
of all lifts, moved to collapsed curves and read at curves, is shifted cells of curves over the
space of lifts with first column exactly the unit and outer faces exactly the strict rows: the
input of the lifts with exact boxes. Its cell at a curve is the map whose vertex the family gives
there, so its boxes are those of the values on rows.

## Main definitions

* `FusionFieldTheory.Extension.uncurryFamily`: the family of a map into a power.
* `FusionFieldTheory.LiftFamily.joinCells`: **the shifted cells of the family of lifts.**

## Main results

* `FusionFieldTheory.Extension.lift_uncurryFamily_of_vertex`: their values.
* `FusionFieldTheory.LiftFamily.joinCells_head`, `joinCells_tail`: **their exact ends.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat hiding cellIndex pinned decalage
open HigherBord CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lifts proj
  pointIndex)

noncomputable section

namespace FusionFieldTheory.Extension

variable {J : Type} [SmallCategory J] {X Y Y' : J ⥤ SSet.{0}} {S K : SSet.{0}}

/-- A map into the power by parameters, as a family along them. -/
def uncurryFamily (V : X ⟶ Y ⋙ ihom K) : X ⋙ tensorRight K ⟶ Y where
  app d := (β_ (X.obj d) K).hom ≫ uncurry (V.app d)
  naturality d d' a := by
    change X.map a ▷ K ≫ (β_ (X.obj d') K).hom ≫ uncurry (V.app d') =
      ((β_ (X.obj d) K).hom ≫ uncurry (V.app d)) ≫ Y.map a
    rw [BraidedCategory.braiding_naturality_left_assoc, Category.assoc, ← uncurry_natural_left,
      ← uncurry_natural_right]
    exact congrArg (fun t ↦ _ ≫ uncurry t) (V.naturality a)

/-- A map of the target acts on the family. -/
theorem uncurryFamily_comp (V : X ⟶ Y ⋙ ihom K) (ψ : Y ⟶ Y') :
    uncurryFamily V ≫ ψ = uncurryFamily (V ≫ Functor.whiskerRight ψ (ihom K)) :=
  NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (uncurry_natural_right _ _).symm))

/-- Constants are read by constant families. -/
theorem uncurryFamily_constPower (f : X ⟶ Y) :
    uncurryFamily (f ≫ constPower Y K) = Canon.mapSpace.proj X K ≫ f := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change (β_ (X.obj d) K).hom ≫ uncurry (f.app d ≫ curry (snd K (Y.obj d))) =
    fst (X.obj d) K ≫ f.app d
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, braiding_hom_snd_assoc]

/-- The value of the family at a vertex is the map of which the map into the power gives the
vertex there. -/
theorem lift_uncurryFamily_of_vertex (V : X ⟶ Y ⋙ ihom K) {d : J} (x : (X.obj d) _⦋0⦌)
    {u : K ⟶ Y.obj d} (h : (V.app d).app (op ⦋0⦌) x = Canon.ihomVertex u) :
    lift (SSet.const x) (𝟙 K) ≫ (uncurryFamily V).app d = u := by
  change lift (SSet.const x) (𝟙 K) ≫ (β_ (X.obj d) K).hom ≫ uncurry (V.app d) = u
  have e : lift (SSet.const x) (𝟙 K) ≫ (β_ (X.obj d) K).hom =
      lift (𝟙 K) (𝟙 K) ≫ K ◁ SSet.const x :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, braiding_hom_fst, lift_snd, Category.assoc, whiskerLeft_fst,
        lift_fst])
      (by rw [Category.assoc, braiding_hom_snd, lift_fst, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, SSet.comp_const])
  rw [reassoc_of% e, ← uncurry_natural_left, SSet.const_comp, h, uncurry_const_vertex,
    lift_fst_assoc, Category.id_comp]

end FusionFieldTheory.Extension

namespace FusionFieldTheory.LiftFamily

open FusionFieldTheory.Extension (uncurryFamily uncurryFamily_comp uncurryFamily_constPower)
open FusionFieldTheory.CircleValue (curves joinCurves pointFrom unitVertices headRestrict
  tailRestrict rowTrack)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)

/-- **The shifted cells of curves of the family of lifts.** -/
def joinCells : joinCurves ⋙ tensorRight (lifts (proj C) (rowsBase u)) ⟶
    onLevels shiftLevels ⋙ model C :=
  uncurryFamily (Y := onLevels shiftLevels ⋙ model C)
    (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.collapsed)

/-- Their first column is exactly the unit. -/
theorem joinCells_head :
    LF.joinCells ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
  refine (uncurryFamily_comp _ _).trans ?_
  refine (congrArg uncurryFamily ?_).trans ((uncurryFamily_constPower
    (pointFrom joinCurves ≫ unitVertices C p)).trans ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) LF.collapsed_head).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rfl
  · exact (Category.assoc _ _ _).symm

/-- Their outer faces are exactly the strict rows. -/
theorem joinCells_tail :
    LF.joinCells ≫ tailRestrict (model C) =
      Canon.mapSpace.proj joinCurves _ ≫ rowTrack (strictHom u) := by
  refine (uncurryFamily_comp _ _).trans ?_
  refine (congrArg uncurryFamily ?_).trans (uncurryFamily_constPower (rowTrack (strictHom u)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) LF.collapsed_tail).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (Functor.whiskerRight joinRight curves ≫ ·)
    LF.collapsedTheory_collapse)
  refine (congrArg (· ≫ LF.collapsedTheory) ?_).trans (Category.assoc _ _ _)
  exact NatTrans.ext (funext fun d ↦ (CircleValue.collapse.naturality (joinRight.app d)).symm)

end FusionFieldTheory.LiftFamily
