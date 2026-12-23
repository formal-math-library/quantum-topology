import Canon.CobordismProgram.CobordismCategory.FrameReplacement
import Canon.CobordismProgram.CobordismCategory.Proofs.NerveComparison
import Canon.Lemmas.CobordismProgram.IsomorphicBundles
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameReplacement

/-!
# The nerve of the cobordism category for a vector bundle

The cobordism category by smooth families is defined for any vector bundle, that of Galatius,
Madsen, Tillmann and Weiss for a Serre fibration over `BO(d)`. Each vector bundle of rank `d` over a
paracompact Hausdorff space has a Serre fibration for which the two nerves are weakly equivalent,
and so are the two classifying spaces.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_areWeaklyEquivalent_vectorBundleNerve`
* `ComparisonTheorems.CobordismCategory.exists_areWeaklyEquivalent_vectorBundleClassifyingSpace`
-/

open Bundle CategoryTheory CobordismProgram
open scoped ContinuousMap

namespace ComparisonTheorems.CobordismCategory

/-- **The nerve of the cobordism category for a vector bundle.** Let `ξ` be a vector bundle of rank
`d` over a paracompact Hausdorff space `X`. It is isomorphic to `θ^*γ_d` for a map `θ : X → BO(d)`,
and `θ` is replaced by a Serre fibration, its frame replacement. The nerve that smooth families of
cobordisms with bundle maps to `ξ` form is weakly equivalent, naturally in the degree, to the nerve
of the topological category of embedded cobordisms with lifts of their Gauss maps through this
fibration. -/
theorem exists_areWeaklyEquivalent_vectorBundleNerve {X : Type} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {d : ℕ} (ξ : VectorBundleOfRank ℝ X d) :
    ∃ θ : C(X, TopCat.infiniteGrassmannian d),
      ξ.Isomorphic (Checks.TangentialTypes.ofMap θ) ∧ (frameReplacement θ).IsSerreFibration ∧
      (∃ e : X ≃ₕ FrameReplacement θ, (frameReplacement θ).comp e.toFun = θ) ∧
      AreWeaklyEquivalent (cobordismNerve (EuclideanSpace ℝ (Fin d)) ξ.E d)
        ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
          TopologicalCategory.nerve (arrowTopology (frameReplacement θ)) ⋙ TopCat.toSSet) := by
  obtain ⟨θ, hθ, ⟨e⟩⟩ := exists_cobordismNerve_iso ξ
  refine ⟨θ, hθ, Topological.isSerreFibration_frames θ, ⟨Topological.framesHomotopyEquiv θ, rfl⟩,
    .trans _ _ _ (.rel _ _ ⟨e.hom, fun _ ↦ HigherCat.isWeakEquivalence_of_isIso _⟩)
      (areWeaklyEquivalent_map ((Functor.whiskeringLeft _ _ _).obj (Pi.eval _ 0).op)
        (fun _ h _ ↦ h _) (areWeaklyEquivalent_nerve_frames θ))⟩

/-- **The classifying space of the cobordism category for a vector bundle.** Let `ξ` be a vector
bundle of rank `d` over a paracompact Hausdorff space `X`. It is isomorphic to `θ^*γ_d` for a map
`θ : X → BO(d)`, and `θ` is replaced by a Serre fibration, its frame replacement. The classifying
space that smooth families of cobordisms with bundle maps to `ξ` form over extended simplices is
weakly equivalent to that of the topological category of embedded cobordisms with lifts of their
Gauss maps through this fibration, the category `C_θ` of Galatius, Madsen, Tillmann and Weiss. -/
theorem exists_areWeaklyEquivalent_vectorBundleClassifyingSpace {X : Type} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {d : ℕ} (ξ : VectorBundleOfRank ℝ X d) :
    ∃ θ : C(X, TopCat.infiniteGrassmannian d),
      ξ.Isomorphic (Checks.TangentialTypes.ofMap θ) ∧ (frameReplacement θ).IsSerreFibration ∧
      (∃ e : X ≃ₕ FrameReplacement θ, (frameReplacement θ).comp e.toFun = θ) ∧
      AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj
          (cobordismClassifyingSpace (EuclideanSpace ℝ (Fin d)) ξ.E d))
        ((Functor.const (Discrete PUnit.{1})).obj (TopCat.toSSet.obj
          (TopologicalCategory.classifyingSpace (arrowTopology (frameReplacement θ))))) := by
  obtain ⟨θ, hθ, ⟨e⟩⟩ := exists_cobordismNerve_iso ξ
  refine ⟨θ, hθ, Topological.isSerreFibration_frames θ, ⟨Topological.framesHomotopyEquiv θ, rfl⟩,
    .trans _ _ _ (.rel _ _ ⟨(Functor.const _).map ((realisation 1).map e.hom),
      fun _ ↦ HigherCat.isWeakEquivalence_of_isIso ((realisation 1).map e.hom)⟩)
      ((areWeaklyEquivalent_diag (areWeaklyEquivalent_nerve_frames θ)).trans _ _ _
        (TopologicalCategory.areWeaklyEquivalent_classifyingSpace (hasFreeIdentities _)))⟩

end ComparisonTheorems.CobordismCategory
