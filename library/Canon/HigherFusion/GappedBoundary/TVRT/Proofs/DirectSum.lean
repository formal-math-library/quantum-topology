/-
Turaev–Viro theories with a direct sum at the point are not modular at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.TVRT
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.PointTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.ModelValues
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreIndecomposable
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreExamples

/-!
# Turaev–Viro theories that are not modular at the circle

Freed and Teleman call the value of a Turaev–Viro theory at the bounding circle modular, and their
fusion categories may have a decomposable unit object. For a direct sum of two fusion categories the
value is the direct sum of two centres, which is not modular, as its unit object is not simple.

* `HigherFusion.exists_turaevViroTheory_forall_not_isNondegenerate`: a Turaev–Viro theory whose
  value at the bounding circle is not modular.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat
open FurtherTheorems.CentreMonoidality (squareTensor isMultifusion_squareTensor)
open FurtherProofs.TVRT (isCircleValue_drinfeldCenter)

noncomputable section

namespace HigherFusion

/-- **The value of a Turaev–Viro theory at the bounding circle need not be modular.** In every
symmetric monoidal 3-category that contains `Fus` in its fully dualizable part there is a
Turaev–Viro theory with a fusion category `Φ` at the point, the centre of `Φ` at the bounding
circle, and no value at the bounding circle that is a non-degenerate braided fusion category. Here
`Φ` consists of two copies of the category of vector spaces. -/
theorem exists_turaevViroTheory_forall_not_isNondegenerate
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) :
    ∃ (Φ : FinTensorCat.{0, 0, 1} ℂ) (T : TVRT.TuraevViroTheory E), IsFusionCat Φ ∧
      E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)) ∧
        E.IsCircleValue (E.theoryIn T) (DrinfeldCenter Φ.carrier) ∧
          ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
            [BraidedCategory B], E.IsCircleValue (E.theoryIn T) B → ¬ IsNondegenerate ℂ B := by
  obtain ⟨V, hV⟩ : ∃ V : FinTensorCat.{0, 0, 1} ℂ, IsFusion ℂ V.carrier :=
    ⟨.vect ℂ, fgModuleCat_isFusion⟩
  have : IsSemisimple V.carrier := IsMultifusion.toIsSemisimple (k := ℂ)
  have := IsFusion.simple_unit ℂ V.carrier
  have h0 : 𝟙 (𝟙_ V.carrier) ≠ 0 := id_nonzero _
  have hm := isMultifusion_squareTensor V
  have hΦ : IsFusionCat (squareTensor V) :=
    ⟨hm, fun h => h0 (congrArg Prod.fst (h.eq_of_src (𝟙 _) (0, 0)))⟩
  obtain ⟨T, hT⟩ := FieldTheoryResults.TVRT.exists_theoryIn_isObjValue E hΦ
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := (squareTensor V).carrier)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (DrinfeldCenter (squareTensor V).carrier)
  have hZ := isCircleValue_drinfeldCenter E hΦ _ hT
  refine ⟨_, T, hΦ, hT, hZ, fun B _ _ _ _ _ hB hn => ?_⟩
  have e := AdditionalLemmas.CircleCore.isBraidedEquivalent_of_isCircleValue hZ hB
  have hF : (𝟭 (V.carrier × V.carrier)).Monoidal := inferInstance
  have hE : (𝟭 (V.carrier × V.carrier)).IsEquivalence := inferInstance
  have hz : ¬ ∀ X : V.carrier, IsZero X := fun h => h0 ((h _).eq_of_src _ _)
  exact (@((IsCentreOf.isNondegenerate_iff e.symm hΦ).1 hn).2.2 _ _ _ _ _ _ _ hF hE).elim hz hz

end HigherFusion

end
