/-
The double loops at a multifusion category and its Drinfeld centre.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelCentre
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CentreLinear
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.RegularReading
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAssociativeAction
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The double loops at a multifusion category

The double loops at a multifusion category act on the endomorphisms of its regular module
category, and so map to the Drinfeld centre. The loops are labelled by the objects of the centre,
and the functor returns the labels; hence it is an equivalence.

* `FurtherProofs.TVRT.exists_loopComparisons_centre`: the double loops are the centre, with the
  scalars of the presentation.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat TensorCat.FinBimodCat HigherFusion
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open scoped Bicategory

noncomputable section

namespace FurtherProofs.TVRT

/-- The value of an endomorphism of an object, from a name of it. -/
private theorem nonempty_markedValue {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {q : V.Obj} {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    (R : EndReading V q B) (l : hoCat (V.homSpace q q)) {ℓ : pt hV q ⟶ pt hV q}
    (i : (arrFunctor hV q q).obj l ≅ ℓ) :
    Nonempty (R.realize.obj l ≅ (markedValue hV R).obj ℓ) :=
  (isReadingFactor_markedTransfer hV (pt hV q) rfl R).elim fun α _ =>
    ⟨(α.app l).symm ≪≫ (markedValue hV R).mapIso i⟩

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

section

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  (Φ : FinTensorCat.{0, 0, 1} ℂ) [IsMultifusion ℂ Φ.carrier]

set_option maxHeartbeats 4000000 in
-- the homotopy bicategories of a presentation are unified with the generic ones
/-- A braided linear functor from the double loops to the centre that returns the labels. -/
private theorem exists_labelFunctor {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (c₂ : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj Φ) B) :
    ∃ (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided),
      IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
        IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) (c₂.realize ⋙ G) ∧
      ∀ (b₀ : twoPt P (regular Φ) ≌ idPt (P.obj Φ) P.complete) (z : DrinfeldCenter Φ.carrier)
        (l : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj Φ) (P.obj Φ)).homSpace
          ((A.obj (1 : ℕ)).idHom (P.obj Φ)) ((A.obj (1 : ℕ)).idHom (P.obj Φ)))),
        Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P Φ Φ) _ _).obj l ≅
            labelledLoop P b₀ z) →
          Nonempty (G.obj (c₂.realize.obj l) ≅ z) := by
  have := Φ.isFiniteAbelian.abelian
  have : Limits.HasFiniteBiproducts Φ.carrier := Abelian.hasFiniteBiproducts
  obtain ⟨X, hX⟩ := exists_generatesByRetracts ℂ Φ.carrier
  obtain ⟨hm, hcoh⟩ := exists_monoidal_regularEnd P hX
  let := hm
  let e := (regularEnd P Φ).asEquivalence
  let : e.functor.Monoidal := hm
  let : e.inverse.Monoidal := e.inverseMonoidal
  have hA := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Φ
  let c := (markedComparisons hA (P.one (vectRegular Φ))).push e.inverse
  obtain ⟨h, hh⟩ := exists_arrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)
    P.complete (P.one (vectRegular Φ))
  obtain ⟨T⟩ := exists_actionAssociator_loopAction (n := 0) c c₂ h hh (P.monoidal.2 (1 : ℕ))
  obtain ⟨β, -⟩ := isReadingFactor_loopAction (n := 0) c c₂ h hh (P.monoidal.2 (1 : ℕ))
  refine ⟨T.centre, T.centreBraided, isLinearFor_centre P.monoidal c c₂ h hh
    (fun w {_} φ => IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) _ β T
    (fun hφ _ _ _ _ H => map_eq_smul_of_regularEnd P hφ
    c.realize (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.counitIso ≪≫
      Functor.rightUnitor _) H), fun b₀ z l hl => ?_⟩
  obtain ⟨il⟩ := hl
  obtain ⟨α⟩ := nonempty_markedValue (n := 0) (isCompleteNFoldSegal_oneHom P Φ Φ)
    c₂.toEndComparisons.toReading l il
  obtain ⟨k⟩ := nonempty_centre_labelledLoop P hX hcoh c₂ c (isReadingFactor_push_inverse _ e) h hh
    T b₀ z
  exact ⟨T.centre.mapIso α ≪≫ k⟩

/-- **The double loops at a multifusion category are its Drinfeld centre**, with the scalars of
the presentation. -/
theorem exists_loopComparisons_centre :
    ∃ c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) (DrinfeldCenter Φ.carrier),
      IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
        IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) c.realize := by
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  obtain ⟨B, _, _, _, ⟨c₁⟩⟩ := exists_loopComparisons (x := P.obj Φ) (P.monoidal.2 (1 : ℕ))
  obtain ⟨b₀, J, hJ, hJm, hJl⟩ := exists_labelledLoops P (C := Φ)
  have := c₁.isEquivalence
  let : Category.{0} (ULift.{1} B) := uliftCategory B
  let c₂ := c₁.push
    (Monoidal.equivalenceTransported
      (ULift.equivalence : CategoryTheory.Equivalence B (ULift.{1} B))).functor
  obtain ⟨G, _, hG, hl⟩ := exists_labelFunctor P Φ c₂
  exact exists_loopComparisons_of_labels P c₂ G hG J hJm fun z => hl b₀ z _ (hJl z)

end

end FurtherProofs.TVRT

end
