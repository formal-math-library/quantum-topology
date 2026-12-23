/-
The label functor of the double loops at a fusion category.
-/
import Canon.HigherFusion.GappedBoundary.TVBoundary.Proofs.Assembly
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CentreLinear
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.RegularReading
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAssociativeAction

/-!
# The functor that returns labels

The double loops at `Φ` act on the endomorphisms of the regular module category, read linearly as
`Φ` itself, and so map to the centre of `Φ` by a braided linear functor. It has the required
property once it returns the labels.

* `HigherFusion.exists_linear_centreFunctor`: the functor, for any linear reading.
* `HigherFusion.hasLabelFunctor_of_centre`: at the regular module category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open FusionFieldTheory
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u x : (C.obj (1 : ℕ)).Obj}
  {f : (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x).Obj}
  {Φ : Type*} [Category Φ] [MonoidalCategory Φ] [Preadditive Φ] [Linear ℂ Φ]
  [MonoidalPreadditive Φ] [MonoidalLinear ℂ Φ]
  (E : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x) f Φ)
  {B : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons (n := 0) (C.obj (1 : ℕ)) x B) (h : (ArrowOver (n := 0 + 1) u x).Obj)
  (hh : objMap (arrowOverFst (n := 0 + 1) u x) h = f)
  (S : ℂ → ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 800000 in
/-- The action of the double loops gives a braided linear functor to the centre, with every
property that the functor of any associator of the action has. -/
theorem exists_linear_centreFunctor
    (hE : ∀ {z : ℂ} {a} {φ : a ⟶ a}, S z φ →
      ∀ {g g' : hoCat (((C.obj (1 : ℕ)).homSpace u x).homSpace f f)} {η θ : g ⟶ g'},
        IsUnitMultiple φ η θ → E.realize.map θ = z • E.realize.map η)
    (Q : (B ⥤ DrinfeldCenter Φ) → Prop)
    (e : ∀ T : ActionAssociator (loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))), Q T.centre) :
    ∃ (G : B ⥤ DrinfeldCenter Φ) (_ : G.Braided),
      IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) (LC.realize ⋙ G) ∧ Q G := by
  obtain ⟨T⟩ := exists_actionAssociator_loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))
  obtain ⟨α, -⟩ := isReadingFactor_loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))
  exact ⟨T.centre, T.centreBraided, isLinearFor_centre hC E LC h hh S _ α T hE, e T⟩

end Generic

section Regular

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {Φ : FinTensorCat.{0, 0, 1} ℂ}

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 800000 in
/-- **The label functor.** For a linear reading of the endomorphisms of the regular module
category, it suffices that the functor of the action of the double loops returns the labels. -/
theorem hasLabelFunctor_of_centre {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (LC : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj Φ) B)
    (c : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (A.obj (1 : ℕ))
      (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)) (P.one (vectRegular Φ)) Φ.carrier)
    (hc : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {z : ℂ},
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) →
      ∀ {g h} {η θ : g ⟶ h}, IsUnitMultiple φ η θ → c.realize.map θ = z • c.realize.map η)
    (h : (ArrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)).Obj)
    (hh : objMap (arrowOverFst (n := 0 + 1) _ _) h = P.one (vectRegular Φ))
    (e : ∀ T : ActionAssociator (loopAction (n := 0) c LC h hh (P.monoidal.2 (1 : ℕ))),
      ∀ (b₀ : twoPt P (regular Φ) ≌ idPt (P.obj Φ) P.complete) (z : DrinfeldCenter Φ.carrier)
        (l : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj Φ) (P.obj Φ)).homSpace
          ((A.obj (1 : ℕ)).idHom (P.obj Φ)) ((A.obj (1 : ℕ)).idHom (P.obj Φ)))),
        Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P Φ Φ) _ _).obj l ≅
            labelledLoop P b₀ z) →
          Nonempty (T.centre.obj (LC.realize.obj l) ≅ z)) :
    HasLabelFunctor P Φ LC :=
  exists_linear_centreFunctor P.monoidal c LC h hh
    (fun w {_} φ => IsUnitMultiple φ (vectScalar P 1) (vectScalar P w))
    (fun hφ _ _ _ _ H => hc hφ H) _ e

end Regular

end HigherFusion

end
