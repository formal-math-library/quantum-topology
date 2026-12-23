/-
A Reshetikhin–Turaev theory whose value at the bounding circle is no Drinfeld centre.
-/
import Canon.BraidedDualizability.BrFusExistence.Proofs
import Canon.HigherFusion.GappedBoundary.CircleValue.ReshetikhinTuraev
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.FullyFaithful
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.Main
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.FourCategory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.MarkedFamily
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.Object
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.RegularLoops
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.PointTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Truncation
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Unique
import Canon.Lemmas.FurtherNotions.TwoSimples.Centre
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Dualizable
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.Nondegenerate
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Contractible
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.InvertibleLoops
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.BrFusParents

/-!
# A Reshetikhin–Turaev theory that comes from no fusion category

In a symmetric monoidal 4-category of braided fusion categories the ind-completion of a Fibonacci
category is invertible. The arrows from the unit to its powers form a symmetric monoidal 3-category
with duals. The regular algebra of the Fibonacci category is such an arrow, and so it is the value
at the point of a framed theory. The truncation of this theory takes the bordisms of dimensions one
to three to a model of `Cat_ℂ`, with the Fibonacci category as value at the bounding circle and its
unit as the object of the disc. None of the braided monoidal categories on this value with this unit
is the Drinfeld centre of a fusion category.

* `FurtherNotions.exists_isPointedCircleValue_not_centre`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open HigherFusion TensorCat BraidedDualizability BraidedDualizability.BrTensModel
open FurtherProofs.CatC FurtherProofs.RelativeLoops FurtherProofs.TVRT
open FurtherProofs.WittPowers

noncomputable section

namespace FurtherNotions

/-- No equivalence of categories carries the Drinfeld centre of a fusion category to a category with
the Fibonacci fusion rules and the unit object to the unit object. -/
theorem isEmpty_iso_unit_of_fibonacci {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] {L : Fin 2 → B} (h : RealisesFusionRules ℂ FusionRules.fibonacci L)
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) (G : DrinfeldCenter Φ.carrier ⥤ B)
    [G.PreservesZeroMorphisms] [G.IsEquivalence] : IsEmpty (G.obj (𝟙_ _) ≅ 𝟙_ B) := by
  have := hΦ.1
  obtain ⟨u⟩ := h.unit_iso
  exact ⟨fun a => (isEmpty_iso_unit_of_two_simples ℂ G h.simple
    (fun _ _ ⟨b⟩ => h.eq_of_iso b) h.exists_iso).false (a ≪≫ u.symm)⟩

/-- **A Reshetikhin–Turaev theory whose value at the bounding circle is no Drinfeld centre**,
whatever the tensor product and the braiding on that value. -/
theorem exists_isPointedCircleValue_not_centre :
    ∃ Z : ReshetikhinTuraevTheory,
      (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
        (_ : MonoidalCategory B) (_ : BraidedCategory B),
        TensorCat.IsNondegenerate ℂ B ∧ Z.catC.IsPointedCircleValue Z.functor B (𝟙_ B)) ∧
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B], Z.catC.IsPointedCircleValue Z.functor B (𝟙_ B) →
        ∀ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ → ¬ IsCentreOf B Φ := by
  obtain ⟨S, hS, D, -, ⟨P₀⟩⟩ := exists_brFus_proved ℂ
  obtain ⟨-, e, -⟩ := P₀.obj_vect
  obtain ⟨W, A, _, _, _, _, _, _, I, _, L, hI, hL, hW⟩ := exists_fibonacci_obj hS P₀
  obtain ⟨θ, T, hθ, hT, ⟨ψ⟩⟩ :=
    exists_coherentPowers P₀.monoidal hW P₀.obj_vect (hasOnlyTopLoops hS P₀)
  obtain ⟨Q, μ, φ, q, r, kQ, hμ, hq, hr⟩ := exists_marked_family P₀.monoidal hθ hT ψ e
  have hC := isFullyDualizableCategory_relativeLoops P₀.monoidal (hasDuals_of_isBrFus hS P₀).2 kQ μ
    hμ φ
  have hd := ((isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1 hC).2
  let _ : Abelian A := IsLocallyFinite.toAbelian ℂ A
  obtain ⟨x, _, _, _, _, R, ⟨c⟩, _, ⟨i⟩⟩ := exists_loopComparisons_regular (hC.1.2 (1 : ℕ)) hS P₀ I
    hI (u := gammaBase D e (1 : ℕ)) ⟨P₀.symmetricMonoidal, e, .refl _ _⟩ hr
    (pairHom φ (1 : ℕ) _ r (app_unitHom_eq φ hq (1 : ℕ)) rfl)
    (isDwyerKanEquivalence_homSpaceMap_pairHom P₀.monoidal kQ μ hμ φ (1 : ℕ) _ r _ rfl)
  obtain ⟨F, hF⟩ := FieldTheoryResults.TVRT.exists_theory_evalPoint hC.1 hd x
  obtain ⟨-, -, -, c', -⟩ :=
    exists_loopComparisons_of_isEquivalentObj (hC.1.2 (1 : ℕ)) (isEquivalentObj_symm hF) c
  obtain ⟨K, P, J, hJ⟩ := exists_fullyFaithful_truncationTarget
    (hasVectorLoops_relativeLoops hS P₀ kQ μ hμ φ hC.1 hq)
    (isNCategory_relativeLoops kQ μ hμ φ (isNCategory_of_brTensPresentation P₀)) (liftedTheory F)
  have h₀ := isPointedCircleValue_liftedTruncation hC.1 hd F c' R i P J hJ
  refine ⟨⟨K, P, _⟩, ⟨A, _, _, _, _, _, isNondegenerate_of_fibonacci hL, h₀⟩,
    fun B _ _ _ _ _ h Φ hΦ => ?_⟩
  rintro ⟨G, _, -, _⟩
  obtain ⟨H, _, ⟨j⟩⟩ := exists_equivalence_of_isPointedCircleValue P h h₀
  exact (isEmpty_iso_unit_of_fibonacci hL hΦ (G.inv ⋙ H)).false
    (H.mapIso (G.inv.mapIso (Functor.Monoidal.εIso G) ≪≫ (G.asEquivalence.unitIso.app _).symm) ≪≫ j)

end FurtherNotions

end
