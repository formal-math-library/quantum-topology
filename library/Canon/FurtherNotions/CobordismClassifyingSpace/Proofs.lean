import Canon.CobordismProgram.CobordismCategory.Proofs.BaseInvariance
import Canon.CobordismProgram.CobordismCategory.Proofs.CollaredNerve
import Canon.CobordismProgram.CobordismCategory.Proofs.NerveComparison
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameReplacement
import Canon.FurtherNotions.CobordismClassifyingSpace.Statements

/-!
# The two forms of the classifying space of the cobordism category

The classifying space of the cobordism category that is formed with smooth families over extended
simplices is weakly equivalent to that of the topological category of embedded cobordisms.
-/

open CategoryTheory CobordismProgram CobordismProgram.Topological
open scoped ContinuousMap

namespace ComparisonTheorems.CobordismCategory

/-- **The classifying space of the cobordism category.** The classifying space that smooth families
of cobordisms over extended simplices form is weakly equivalent to that of the topological category
`C_θ'`, for every Serre fibration `θ'` that replaces `θ`.

Route: for a Serre fibration this is Proposition 2.9 of the source, with
`areWeaklyEquivalent_nerve` in each degree (Milnor's theorem on singular simplices is
`StringFamilies.StringModel.isWeakEquivalence_evaluate` there) and
`TopologicalCategory.areWeaklyEquivalent_classifyingSpace` for the realisations.  That `θ` can be
replaced by a Serre fibration, which the source takes for granted, is `isSerreFibration_frames` with
`framesHomotopyEquiv`.  Departures: the source defines the classifying space for `θ` as that of a
replacement, the library defines it for `θ` itself; that the two agree is
`areWeaklyEquivalent_thetaClassifyingSpace_of_homotopyEquiv`, from the main theorem of the source.
The cobordisms whose lifts are constant near the walls are compared with all cobordisms in
`areWeaklyEquivalent_collaredNerve`. -/
theorem thetaClassifyingSpace_areWeaklyEquivalent_proved {d : ℕ} (hd : 1 ≤ d) {B : Type}
    [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d)) :
    (frameReplacement θ).IsSerreFibration ∧
    (∃ e : B ≃ₕ FrameReplacement θ, (frameReplacement θ).comp e.toFun = θ) ∧
    ∀ {B' : Type} [TopologicalSpace B'] (θ' : C(B', TopCat.infiniteGrassmannian d)) (e : B ≃ₕ B'),
      θ'.IsSerreFibration → θ'.comp e.toFun = θ →
        AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
          ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj
            (TopologicalCategory.classifyingSpace ((arrowTopology θ').induced
              (wideSubcategoryInclusion (collaredLifts θ')).mapArrow.obj)))) ∧
        AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
          ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj
            (TopologicalCategory.classifyingSpace (arrowTopology θ')))) := by
  refine ⟨isSerreFibration_frames θ, ⟨framesHomotopyEquiv θ, rfl⟩, fun {B'} _ θ' e hθ' he ↦ ?_⟩
  have h := areWeaklyEquivalent_diag (areWeaklyEquivalent_nerve hθ')
  replace h := (areWeaklyEquivalent_thetaClassifyingSpace_of_homotopyEquiv hd e he).trans _ _ _ h
  have hf := hasFreeIdentities θ'
  exact ⟨h.trans _ _ _ ((areWeaklyEquivalent_diag (areWeaklyEquivalent_collaredNerve θ')).symm.trans
    _ _ _ (TopologicalCategory.areWeaklyEquivalent_classifyingSpace (hf.wide _))),
      h.trans _ _ _ (TopologicalCategory.areWeaklyEquivalent_classifyingSpace hf)⟩

end ComparisonTheorems.CobordismCategory
