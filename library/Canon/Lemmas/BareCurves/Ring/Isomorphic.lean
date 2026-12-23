/-
Surfaces with injective holomorphic functions.
-/
import Canon.Lemmas.BareCurves.BoundarySpeed
import Canon.Lemmas.BareCurves.CleanCurves

/-!
# Surfaces in the plane

A compact surface with an injective holomorphic function whose derivative is injective is determined
by the values of this function.

## Main result

* `BareCurves.exists_biholomorphism`: surfaces with the same values are isomorphic.
-/

open Function Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **Surfaces in the plane**: two surfaces with injective holomorphic functions with the same
values are isomorphic. -/
theorem exists_biholomorphism {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T] {f : S → ℂ}
    {g : T → ℂ} (hf : IsHolomorphicFunction f) (hg : IsHolomorphicFunction g)
    (hf1 : Injective f) (hg1 : Injective g)
    (hf2 : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p))
    (hg2 : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g p)) (h : range f = range g) :
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T, BorderedRiemannSurface.IsBiholomorphism e ∧ g ∘ e = f := by
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_eq hf.1 hf1 hf2 hg.1 hg1 hg2 h
  refine ⟨e, isBiholomorphism_of_surfaceDeriv fun p => hg2 (e p) ?_, he⟩
  have h1 (a : EuclideanSpace ℝ (Fin 2)) :
      mvfderiv (𝓡∂ 2) g (e p) (surfaceDeriv e p a) = mvfderiv (𝓡∂ 2) f p a := by
    rw [← he]
    exact (DFunLike.congr_fun (mfderiv_comp p (hg.1.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))) a).symm
  exact (h1 _).trans ((hf.2 p).trans
    ((mvfderiv_turn (hg.2 _) _).trans (congrArg (Complex.I * ·) (h1 _))).symm)

end BareCurves
