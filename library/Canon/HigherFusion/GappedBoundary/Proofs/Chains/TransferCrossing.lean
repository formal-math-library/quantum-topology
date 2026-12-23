/-
The half-braiding of the action at a lifted loop in any reading of the endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ActionTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.WitnessCrossing

/-!
# Interchanges of lifted loops in any reading

The half-braiding that a loop at the target has through the action on the category of
endomorphisms of an arrow is, in every reading that a monoidal functor carries to that category,
taken to the interchange of the lifts of the loop.

* `HigherFusion.HasTransferredInterchange`: interchanges giving the half-braiding in a reading.
* `HigherFusion.exists_transferCrossing`: lifted loops have them.
-/

universe u v w v' w' w₃ v₃ u₃

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

section Abstract

variable {K : Type u₃} [Bicategory.{w₃, v₃} K] {a a' : K} {B : Type w} [Category.{v} B]
  [MonoidalCategory B] {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ]
  (L : Φ ⥤ (EndMonoidal a)ᴹᵒᵖ) [L.Monoidal]

/-- Interchanges with `ξ` and `ζ` that give, through `L`, the half-braiding of `z` acting by
`N`. -/
def HasTransferredInterchange (N : Φ × B ⥤ Φ) [N.Monoidal] (i : ∀ φ, N.obj (φ, 𝟙_ B) ≅ φ)
    (ξ : a ⟶ a) (ζ : a' ⟶ a') (z : B) : Prop :=
  ∃ (j : L.obj (actionObj N z) ≅ MonoidalOpposite.mop (ξ : EndMonoidal a))
    (ι : ∀ g : a ⟶ a', CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ζ)
    (c : ∀ g : a ⟶ a, CategoryStruct.comp ξ g ≅ CategoryStruct.comp g ξ),
    (∀ {g g' : a ⟶ a'} (φ : g ⟶ g'),
      Bicategory.whiskerLeft ξ φ ≫ (ι g').hom = (ι g).hom ≫ Bicategory.whiskerRight φ ζ) ∧
    (∀ (g : a ⟶ a) (g' : a ⟶ a'), (ι (CategoryStruct.comp g g')).hom =
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (c g).hom g' ≫
        (Bicategory.associator _ _ _).hom ≫ Bicategory.whiskerLeft g (ι g').hom ≫
          (Bicategory.associator _ _ _).inv) ∧
    ∀ φ : Φ, j.hom ▷ L.obj φ ≫ (c (L.obj φ).unmop).inv.mop =
      (imageCross L (actionBraiding N i z φ)).hom ≫ L.obj φ ◁ j.hom

end Abstract

/-- An interchange carried to another reading. -/
theorem HasInterchange.transfer {K : Type u₃} [Bicategory.{w₃, v₃} K] {a a' : K} {B : Type w}
    [Category.{v} B] [MonoidalCategory B] {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ]
    {N₀ : (EndMonoidal a)ᴹᵒᵖ × B ⥤ (EndMonoidal a)ᴹᵒᵖ} [N₀.Monoidal]
    {i₀ : ∀ g, N₀.obj (g, 𝟙_ B) ≅ g} {ξ : a ⟶ a} {ζ : a' ⟶ a'} {z : B}
    (H : HasInterchange N₀ i₀ ξ ζ z) {L : Φ ⥤ (EndMonoidal a)ᴹᵒᵖ} [L.Monoidal]
    {N : Φ × B ⥤ Φ} [N.Monoidal] {i : ∀ φ, N.obj (φ, 𝟙_ B) ≅ φ}
    (hj : ∃ j : L.obj (actionObj N z) ≅ actionObj N₀ z,
      ∀ φ : Φ, j.hom ▷ L.obj φ ≫ (actionBraiding N₀ i₀ z (L.obj φ)).hom =
        (imageCross L (actionBraiding N i z φ)).hom ≫ L.obj φ ◁ j.hom) :
    HasTransferredInterchange L N i ξ ζ z := by
  obtain ⟨j₀, ι, c, hι, hcomp, hj₀⟩ := H
  obtain ⟨j, hj⟩ := hj
  refine ⟨j ≪≫ j₀.symm, ι, c, hι, hcomp, fun φ => ?_⟩
  have h₀ : j₀.inv ▷ L.obj φ ≫ (c (L.obj φ).unmop).inv.mop =
      (actionBraiding _ i₀ _ (L.obj φ)).hom ≫ L.obj φ ◁ j₀.inv := by
    rw [← cancel_epi (j₀.hom ▷ L.obj φ), hom_inv_whiskerRight_assoc,
      reassoc_of% (hj₀ (L.obj φ).unmop), whiskerLeft_hom_inv]
    exact (Category.comp_id _).symm
  rw [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, h₀, reassoc_of% (hj φ),
    whiskerLeft_comp]

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {u x : X.Obj} {f f' : (X.homSpace u x).Obj}
  (hX : IsCompleteNFoldSegal X) {B : Type w} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] (LC : GridComparisons X x B) {Φ : Type w'} [Category.{v'} Φ]
  [MonoidalCategory Φ] (E : EndComparisons (X.homSpace u x) f Φ)
  (L : Φ ⥤ (EndMonoidal (pt (isCompleteNFoldSegal_homSpace hX u x) f))ᴹᵒᵖ) [L.Monoidal]

attribute [local instance] loopActionMonoidal

set_option maxHeartbeats 1600000 in
-- the legs at the arrows with a contraction are unfolded
/-- **A lifted loop acts, in any reading, by its interchange.** -/
theorem exists_transferCrossing
    (hL : IsReadingFactor E.toReading
      (markedComparisons (isCompleteNFoldSegal_homSpace hX u x) f).toReading L)
    (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f) (h' : (ArrowOver u x).Obj)
    (hh' : objMap (arrowOverFst u x) h' = f') (T : ActionAssociator (loopAction E LC h hh hX))
    {ℓ : idPt x hX ⟶ idPt x hX}
    (l : Lift.Loop (overFirst u x hX) (overSecond u x hX) (overBase u x hX) ℓ (arrowPt hX h))
    (m : Lift.Loop (overFirst u x hX) (overSecond u x hX) (overBase u x hX) ℓ (arrowPt hX h')) :
    HasTransferredInterchange L (loopAction E LC h hh hX) T.unitor
      (loopImage (overComposite u x hX) (overComposite_arrowPt hX h hh) l.hom)
      (loopImage (overComposite u x hX) (overComposite_arrowPt hX h' hh') m.hom)
      ((loopValue hX LC).obj ℓ) := by
  obtain ⟨T₀⟩ := exists_actionAssociator_loopAction
    (markedComparisons (isCompleteNFoldSegal_homSpace hX u x) f) LC h hh hX
  exact (exists_crossingData_loopAction hX LC h hh T₀.unitor T₀.unitor_natural
    (overComposite_arrowPt hX h' hh') l m).transfer
      (exists_transferIso E _ LC h hh hX hL T.unitor T₀.unitor T₀.unitor_natural _)

end HigherFusion

end
