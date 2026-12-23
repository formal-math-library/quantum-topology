/-
Any two standard systems of six curves of surfaces of genus two are related by a diffeomorphism.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Classification
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Surface.LoopHomotopic

/-!
# The standard systems of six curves of a surface of genus two

A standard system of six curves is given by the incidences of its curves
(`GenusTwoDAHA.IsStandardLoopSystem`). These determine it: an orientation-preserving diffeomorphism
carries the six curves of one system to curves freely homotopic to those of any other one with the
same labels.

## Main results

* `GenusTwoDAHA.IsStandardLoopSystem.exists_diffeomorph_freelyHomotopic`: the diffeomorphism.
-/

open Set
open scoped Manifold ContDiff

namespace GenusTwoDAHA

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {Sg : Surface.ClosedOriented S 2} {Sg' : Surface.ClosedOriented S' 2} {C : Loop → Set S}
  {C' : Loop → Set S'}

/-- **All standard systems of six curves look alike.** For two standard systems on closed oriented
surfaces of genus two an orientation-preserving diffeomorphism carries each curve of the one to a
curve freely homotopic to the curve of the other with the same label: closed curves `γ` and `δ` of
period one, injective modulo the period, run once around the two and are joined by a continuous
family of closed curves of period one. -/
theorem IsStandardLoopSystem.exists_diffeomorph_freelyHomotopic (hC : IsStandardLoopSystem Sg C)
    (hC' : IsStandardLoopSystem Sg' C') :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', Sg.orientation.Preserves Sg'.orientation Φ ∧
      ∀ l, ∃ γ δ : ℝ → S', range γ = Φ '' C l ∧ range δ = C' l ∧
        (∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) ∧ (∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n) ∧
        ∃ H : ℝ × ℝ → S', Continuous H ∧ (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = δ t) ∧
          ∀ u t, H (u, t + 1) = H (u, t) := by
  obtain ⟨f, hf, hl⟩ := hC.exists_diffeomorph_model
  obtain ⟨f', hf', hl'⟩ := hC'.exists_diffeomorph_model
  refine ⟨f.symm.trans f', hf.diffeomorph_symm.diffeomorph_trans hf', fun l => ?_⟩
  obtain ⟨γ, ε, hγ, hε, h⟩ := hl l
  obtain ⟨δ, ε', hδ, hε', h'⟩ := hl' l
  -- a closed curve run in either direction
  have hr : ∀ {X : Type _} {c : ℝ → X} {e : ℝ}, e = 1 ∨ e = -1 →
      range (fun s => c (e * s)) = range c := fun {X c e} he =>
    Function.Surjective.range_comp (fun s => ⟨e * s, by rcases he with rfl | rfl <;> simp⟩) c
  have hi : ∀ {e s t : ℝ}, e = 1 ∨ e = -1 → (∃ n : ℤ, e * t = e * s + n) → ∃ n : ℤ, t = s + n := by
    rintro e s t (rfl | rfl) ⟨n, hn⟩
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩
  refine ⟨fun s => f' (f.symm (γ (ε * s))), fun s => δ (ε' * s), ?_, (hr hε').trans hδ,
    fun s t hst => hi hε (γ.injective_mod _ _ (f.symm.injective (f'.injective hst))),
    fun s t hst => hi hε' (δ.injective_mod _ _ hst), ?_⟩
  · rw [← hγ]
    exact (hr (c := fun s => f' (f.symm (γ s))) hε).trans (range_comp (f' ∘ f.symm) γ.toFun)
  · have h1 := (h.comp (f := f' ∘ f.symm) (f'.continuous.comp f.symm.continuous)).symm
    rw [show (f' ∘ f.symm) ∘ f ∘ (Canon.StandardSurface.modelLoop l).toFun =
      f' ∘ (Canon.StandardSurface.modelLoop l).toFun from funext fun s =>
        congrArg f' (f.symm_apply_apply _)] at h1
    exact h1.trans h'

end GenusTwoDAHA
