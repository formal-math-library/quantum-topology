import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.ComponentNCategory
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.PresentationNCategory
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC

/-!
# A 3-category containing `Fus` in its fully dualizable part exists

## Main results

* `HigherFusion.exists_isNCategory_fusEmbedding`: some symmetric monoidal 3-category contains
  `Fus` in its fully dualizable part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace HigherFusion

/-- Some symmetric monoidal 3-category has `Fus` in its fully dualizable part. -/
theorem exists_isNCategory_fusEmbedding :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsNCategory (C.obj (1 : ℕ)) ∧ Nonempty (FusEmbedding C) := by
  obtain ⟨A, -, -, ⟨P⟩⟩ := TensorCat.TCPresentation.exists_presentation ℂ
  have h := isFullyDualizableCategory_fusGamma P
  exact ⟨_, isNCategory_of_componentInclusion ((fusGamma.ι P).app (1 : ℕ))
    (fun K => (fusGamma_part P (1 : ℕ) K).1) (h.1.2 (1 : ℕ)) (P.monoidal.2 (1 : ℕ))
    (isNCategory_of_tcPresentation P), ⟨fusSelfEmbedding P h⟩⟩

end HigherFusion
