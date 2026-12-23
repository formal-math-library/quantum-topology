/-
The Turaev–Viro boundary theorem from the labels of the double loops.
-/
import Canon.HigherFusion.GappedBoundary.TVBoundary.Proofs.Reduction
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.Centre
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelledLoops
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The Turaev–Viro boundary theorem from the labelled loops

The double loops at a fusion category are labelled by its Drinfeld centre. A braided linear
functor from them to the centre that returns the labels is then an equivalence, so the value at
the bounding circle is the centre.

## Main results

* `HigherFusion.exists_loopComparisons_centre_of_labels`: linear comparisons of the double loops
  with the centre.
* `HigherFusion.tvBoundary_of_labels`: the theorem, given such functors.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat TensorCat.FinBimodCat
open FusionFieldTheory (isCompleteNFoldSegal_oneHom)
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- A braided functor from a category of double loops at `Φ` to its centre that turns products
with scalars into multiples and takes every loop labelled by `z` to `z` up to isomorphism. -/
abbrev HasLabelFunctor {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) B) : Prop :=
  ∃ (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided),
    IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) (c.realize ⋙ G) ∧
    ∀ (b₀ : twoPt P (regular Φ) ≌ idPt (P.obj Φ) P.complete) (z : DrinfeldCenter Φ.carrier)
      (l : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj Φ) (P.obj Φ)).homSpace
        ((A.obj (1 : ℕ)).idHom (P.obj Φ)) ((A.obj (1 : ℕ)).idHom (P.obj Φ)))),
      Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P Φ Φ) _ _).obj l ≅
          labelledLoop P b₀ z) →
        Nonempty (G.obj (c.realize.obj l) ≅ z)

/-- **Comparisons of the double loops with the centre**, given a functor that returns the
labels. -/
theorem exists_loopComparisons_centre_of_labels {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (Φ : FinTensorCat.{0, 0, 1} ℂ) [IsMultifusion ℂ Φ.carrier]
    (h : ∀ {B : Type 1} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
      (c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) B), HasLabelFunctor P Φ c) :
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
  obtain ⟨G, _, hG, hl⟩ := h c₂
  exact exists_loopComparisons_of_labels P c₂ G hG J hJm fun z => hl b₀ z _ (hJl z)

/-- **The Turaev–Viro boundary theorem**, given functors that return the labels. -/
theorem tvBoundary_of_labels
    (h : ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
      (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
      ∀ {B : Type 1} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
        (c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) B), HasLabelFunctor P Φ c) :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        (∃ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) ∧
        (∀ T T', E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
          E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T') →
            IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) T T') ∧
        ∀ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
          (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
              (_ : MonoidalCategory B) (_ : BraidedCategory B),
            E.IsCircleValue T B ∧ IsCentreOf B Φ) ∧
            ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
              IsFramedBoundaryTheory Zb T ∧ IsNonzeroBoundaryTheory Zb ∧
                E.IsRegularBoundaryValue Zb Φ :=
  tvBoundary_of_circleValue fun _ E Φ T hΦ hT =>
    have := hΦ.1
    (exists_loopComparisons_centre_of_labels E.pres Φ
      fun c => h E.pres Φ hΦ c).elim fun c hc =>
        E.exists_isCircleValue_isCentreOf hΦ c hc T hT

end HigherFusion

end
