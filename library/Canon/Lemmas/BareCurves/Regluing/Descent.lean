/-
Lemmas only: diffeomorphisms of doubles that respect the copies.
-/
import Canon.Lemmas.BareCurves.Double

/-!
# Diffeomorphisms of doubles that respect the copies

## Main result

* `BareCurves.Double.exists_diffeomorph`: such a diffeomorphism comes from one of the surfaces.
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- A map into a surface is smooth where it is as a map into the double. -/
theorem contMDiff_of_comp_upper {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → S} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => upper (f x)) : ContMDiff I (𝓡∂ 2) ∞ f := by
  intro x
  refine contMDiffAt_iff_target.2 ⟨isClosedEmbedding_upper.isInducing.continuousAt_iff.2
    (hf x).continuousAt, ?_⟩
  refine (StatementNotions.OpenModuli.toComplex.symm.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_iff_target.1 (hf x)).2).congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact ((congrArg StatementNotions.OpenModuli.toComplex.symm (coord_upper _ (f y))).trans
    (StatementNotions.OpenModuli.toComplex.symm_apply_apply _)).symm

/-- **A diffeomorphism of doubles that respects the copies** comes from one of the surfaces. -/
theorem exists_diffeomorph (Θ : Double T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Double S)
    (h : ∀ x, Θ (swap x) = swap (Θ x)) (h' : ∀ t : T, Θ (upper t) ∈ range upper) :
    ∃ θ : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, ∀ t, upper (θ t) = Θ (upper t) := by
  choose θ hθ using h'
  have hi : Function.Injective θ := fun s t hst =>
    isClosedEmbedding_upper.injective (Θ.injective
      ((hθ s).symm.trans ((congrArg upper hst).trans (hθ t))))
  have hs : Function.Surjective θ := fun s => by
    obtain ⟨t, ht⟩ | ⟨t, ht⟩ := upper_or_lower (Θ.symm (upper s))
    · refine ⟨t, isClosedEmbedding_upper.injective ?_⟩
      rw [hθ, ← ht, Θ.apply_symm_apply]
    · refine ⟨t, (upper_eq_lower_iff.1 ?_).1.symm⟩
      rw [← swap_upper, hθ, ← h, swap_upper, ← ht, Θ.apply_symm_apply]
  let e := Equiv.ofBijective θ ⟨hi, hs⟩
  refine ⟨⟨e, contMDiff_of_comp_upper ?_, contMDiff_of_comp_upper ?_⟩, hθ⟩
  · exact (Θ.contMDiff.comp isHalf_upper.contMDiff).congr hθ
  · refine (Θ.symm.contMDiff.comp isHalf_upper.contMDiff).congr fun s => Θ.injective ?_
    exact ((hθ _).symm.trans (congrArg upper (e.apply_symm_apply s))).trans
      (Θ.apply_symm_apply _).symm

end BareCurves.Double
