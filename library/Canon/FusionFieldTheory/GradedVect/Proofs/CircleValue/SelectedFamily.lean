/-
The family of all lifts with a parameter at a dualizable object under the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.DualizableLift
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyRestriction

/-!
# The family at a selected object

When the values of a theory of rows at the point are the row of an object under the unit, that
object is realised by a dualizable lift. So one family of values of all lifts has a parameter over
it, whose pinned edge is the object's 1-morphism up to invertible ends with loops for all actions
on it, and this family is joined to one family on the collapsed curves.

## Main results

* `FusionFieldTheory.CircleValue.exists_selectedFamily`: **the family and its parameter.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  CobordismLow Canon.Bordism
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (toModel targetMap targetHom familyHom IsStrictBoundary)
open FusionFieldTheory.Boundary (IsPathCell)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels decalage proj rowCells baseUnit
  joinIndex joinRight joinRestrict edgePins sourceMark targetMark lifts pointIndex rowObject
  unitLabel realiseUnder)
open FusionFieldTheory.TwoDim (emptyCurves pointDiagram)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {π : pointDiagram ⟶ model C}

/-- **The family and its parameter.** For a 1-morphism under the unit whose row is the value at
the point of the rows of `u`: values of all lifts, joined keeping the first column to their strict
values and to a family on collapsed curves constant at the collapsed point, and a parameter over
a dualizable object realised from the 1-morphism, whose pinned edge has invertible ends to its
image and loops for actions; the pinned edges of all lifts are a component equivalence, also
when the curves are moved by an automorphism. -/
theorem exists_selectedFamily
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)
    {a : LabelBicat hC oneLabel} (fl : unitLabel p hC oneLabel ⟶ a)
    (hrow : SSet.π₀.mk (rowObject C oneLabel a.mark) = SSet.π₀.mk
      ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) (rowsTheory u))) :
    let w := (coherentNat.postcomp curves (Functor.uncurry.map
      (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)
    let hM := Local.isSymmetricMonoidalComplete_curry_model hC
    ∃ (x : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj)
      (e : joinIndex ⋙ Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C))
      (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C)
      (W : joinCurves ⋙ tensorRight (lifts (proj C) w) ⟶ onLevels shiftLevels ⋙ model C)
      (H : (joinCurves ⋙ tensorRight (lifts (proj C) w)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ model C)
      (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
      (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves _ ≫
        rowTrack (strictHom u))
      (φS : forgetLast ⋙ collapsedCurves ⟶ model C ⋙ ihom (lifts (proj C) w))
      (WS : joinIndex ⋙ collapsedCurves ⟶
        onLevels shiftLevels ⋙ (model C ⋙ ihom (lifts (proj C) w)))
      (HS : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ (model C ⋙ ihom (lifts (proj C) w)))
      (s : (lifts (proj C) w) _⦋0⦌)
      (f : (⟨sourceMark (Functor.curry.obj (model C)) (modelUnit p)⟩ :
          LabelBicat hM ((1 : ℕ) : SegalGamma)) ⟶
        ⟨targetMark (Functor.curry.obj (model C)) (rowPoint (rowTrack (strictHom u)))⟩),
      (IsDualizable (Codiagonal.isSymmetricMonoidalComplete_under hC).1 x ∧
        hoCat.mk x = (realiseUnder p hC oneLabel).obj ⟨a, fl⟩) ∧
      (Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C) ∧
        g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft joinIndex
          (strictHom (familyTheory (F := curves) (hoFiber.ι _ _ : lifts (proj C) w ⟶ _))) ≫
            e ≫ g).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        IsShiftedUpToPath g) ∧
      ((Functor.whiskerLeft forgetLast collapse ≫ φS = strictHom u ≫ constPower (model C) _ ∧
          WS ≫ headRestrict (model C ⋙ ihom (lifts (proj C) w)) =
            pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) _ ∧
          WS ≫ tailRestrict (model C ⋙ ihom (lifts (proj C) w)) =
            Functor.whiskerRight joinRight collapsedCurves ≫ φS) ∧
        (∀ {K : SSet.{0}} (l : K ⟶ lifts (proj C) w) (m : ℕ),
          IsStrictBoundary (strictHom u ≫ constPower (model C) K)
            (Functor.whiskerLeft joinIndex collapse ≫ WS ≫
              Functor.whiskerLeft _ (Functor.whiskerLeft (model C) (MonoidalClosed.pre l))) m
            ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) K).app
                (Local.Index.mk m (cellIndex 0 0)) ≫
              (model C ⋙ ihom K).map (headCell m 0 0))) ∧
        cylinderStart joinCurves ≫ HS = familyHom W (𝟙 _) ∧
        cylinderStop joinCurves ≫ HS = Functor.whiskerLeft joinIndex collapse ≫ WS ∧
        HS ≫ headRestrict (model C ⋙ ihom (lifts (proj C) w)) =
          pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) _ ∧
        HS ≫ tailRestrict (model C ⋙ ihom (lifts (proj C) w)) =
          cylinderProj joinCurves ≫ familyHom W (𝟙 _) ≫
            tailRestrict (model C ⋙ ihom (lifts (proj C) w)) ∧
        ∃ e₀ : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C,
          Functor.whiskerLeft joinIndex (Limits.pushout.inr _ _) ≫ WS =
            e₀ ≫ constPower (onLevels shiftLevels ⋙ model C) (lifts (proj C) w)) ∧
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
          ((hoFiber.ι _ _ : lifts (proj C) w ⟶ _).app (op ⦋0⦌) s)) = SSet.π₀.mk x ∧
      f.edge = (pinnedValue W hh ht ≫ edgePins _ _ _).app (op ⦋0⦌) s ∧
      IsComponentEquivalence (pinnedValue W hh ht) ∧
      (∀ r : curves ≅ curves, IsComponentEquivalence (pinnedValue (movedCurves r.hom _ ≫ W)
        (movedCurves_head hh r.hom) (movedCurves_tail ht r.hom))) ∧
      (∃ (D₀ : (targetMap hC hM (toModel C) ((1 : ℕ) : SegalGamma)).obj
            (unitLabel p hC ((1 : ℕ) : SegalGamma)) ⟶ _)
          (D₁ : (targetMap hC hM (toModel C) ((1 : ℕ) : SegalGamma)).obj a ⟶ _),
        IsInvertible D₀ ∧ IsInvertible D₁ ∧
          Nonempty ((targetHom (toModel C) rfl rfl).obj fl ≫ D₁ ≅ D₀ ≫ f)) ∧
      ∀ {G : Type} [Mul G] (ρ : G → (f ⟶ f)) [∀ γ, IsIso (ρ γ)],
        (∀ γ δ, ρ γ ≫ ρ δ = ρ (γ * δ)) →
        ∃ l : G → (Δ[1] ⟶ lifts (proj C) w),
          (∀ γ i, intervalVertex i ≫ l γ = SSet.const s) ∧
          (∀ γ, IsPathCell (hC := hM) (ρ γ) (l γ ≫ pinnedValue W hh ht ≫ edgePins _ _ _)) ∧
          ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
            (pathArrow (l (γ * δ))) := by
  intro w hM
  obtain ⟨x, hx, hxp, hxX⟩ := exists_dualizableLift hC hD u fl hrow
  obtain ⟨y, hy, hyf⟩ := exists_realisedPoint hC p ⟨a, fl⟩
  have hyx := hy.trans (congrArg (fun z ↦ SSet.π₀.mk z.as) hxX).symm
  obtain ⟨e, g, W, H, hh, ht, s, f, hfam, hsx, hfe, hτ, hτr, hD', hloops⟩ :=
    exists_pinnedLoops hC u p hx hxp fl hyx hyf
  obtain ⟨φS, WS, HS, hcol⟩ := Extension.exists_collapsedRestrictions
    (Local.isTarget_of_isSymmetricMonoidalComplete hC) hu hh ht
  exact ⟨x, e, g, W, H, hh, ht, φS, WS, HS, s, f, ⟨hx, hxX⟩, hfam, hcol, hsx, hfe, hτ, hτr, hD',
    hloops⟩

end FusionFieldTheory.CircleValue
