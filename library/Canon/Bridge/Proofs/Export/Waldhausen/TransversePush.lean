/-
A small push off tangency on second countable manifolds, from the other part of the library.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TransversePush

/-!
# A small push off tangency

The other part of the library's push off tangency, for a second countable manifold, with the compact support
named first.

## Main results

* `Export.exists_compact_transverse_push`
-/

open Function
open scoped Manifold ContDiff

namespace Export

/-- On a second countable smooth three-manifold tangencies of two zero sets on a compact set are
removed at arbitrarily small times by a compactly supported family of diffeomorphisms. -/
theorem exists_compact_transverse_push {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {f g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {K W : Set N} (hK : IsCompact K) (hW : IsOpen W)
    (hbad : ∀ x ∈ K, f x = 0 → g x = 0 →
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) →
        x ∈ W ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (L : Set N) (e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), IsCompact L ∧ L ⊆ W ∧
      (∀ t, ∀ x ∉ L, e t x = x) ∧ (Continuous fun p : ℝ × N => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t| < ε ∧ ∀ x ∈ K, f x = 0 → g (e t x) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g (e t y))) x) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨e, L, h⟩ := Canon.Sutured.exists_transverse_push hf hg hK hW hbad
  exact ⟨L, e, h⟩

end Export
