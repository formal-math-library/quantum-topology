/-
A small isotopy making two zero sets transverse: proof.
-/
import Canon.Export.Waldhausen.TransversePush.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.TransversePush

/-!
# Making two zero sets transverse by a small isotopy: proof
-/

open Function
open scoped Manifold ContDiff

namespace Export

/-- Tangencies of two zero sets on a compact set are removed by a small isotopy supported in a
compact part of the open set containing them.

Route: `exists_compact_transverse_push`, which is `Canon.Sutured.exists_transverse_push` of the
other
part of the library (flow of a field supported
near the tangencies along which the second function rises at unit speed, regular values of the
second function on the level of the first by Sard).  A second countable locally compact manifold
is σ-compact; nothing else is changed. -/
theorem exists_transverse_push_proved {N : Type} [TopologicalSpace N] [T2Space N]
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
  exact exists_compact_transverse_push hf hg hK hW hbad

end Export
