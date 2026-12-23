import Canon.HigherFusion.Ribbon.Proofs.PointEvaluation
import Canon.HigherFusion.Ribbon.Proofs.PointWord
import Canon.HigherFusion.Ribbon.Proofs.TangleCuts
import Canon.HigherFusion.Ribbon.Proofs.TruncationAssembly
import Canon.HigherFusion.Ribbon.Proofs.TruncationEquivalence

/-!
# Oriented framed tangles are free on the framed point

The ribbon category presented by oriented framed tangles is free on the positively oriented
framed point, and its truncation is the free ribbon category of framed tangles, once the products
of words at vertices are given.

## Main results

* `HigherFusion.exists_free_of_columnProducts`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

universe v u

noncomputable section

namespace HigherFusion

/-- **Oriented framed tangles are free on the framed point**, given the products of words at
vertices. -/
theorem exists_free_of_columnProducts (V : Ribbon.ColumnProducts) :
    ∃ (C : RotatedPictureExtension) (e : C.TangleModel),
      (∀ D : RotatedPictureExtension, D.IsFixedPoint →
        IsWeakEquivalence (C.evalFunctors D e.point)) ∧
      (∃ (T : NUpleSimplicialSpace.{0} 3) (c : C.Y ⟶ T),
        Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c ∧
          IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T) ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
        (_ : BraidedCategory (BraidedTruncation C.Y))
        (_ : RigidCategory (BraidedTruncation C.Y))
        (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
        Nonempty (C.FullTurnTwistComparisons θ) ∧
        IsFreeRibbonOn.{v, u} θ (C.objectClass e.point) ∧
        ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
          F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
            Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass e.point) := by
  obtain ⟨C, j, i, w, hT, hj, hi, hw, hv⟩ := exists_ribbonCategory_tangles
  obtain ⟨G, ⟨R⟩⟩ := Ribbon.exists_presented i hi C.isPresentation.1
  have := R.isEquivalence_truncation hi C.isPresentation.1
  let e : C.TangleModel := ⟨j, i, hj, hi, AdditionalLemmas.mk_precomp_cutTangles hw hv⟩
  exact ⟨C, e, fun D hD => e.isWeakEquivalence_evalFunctors_point hD, hT,
    exists_truncation_of_columnProducts hw hv R hj hi V nonempty_iso_endWord_point⟩

end HigherFusion

end
