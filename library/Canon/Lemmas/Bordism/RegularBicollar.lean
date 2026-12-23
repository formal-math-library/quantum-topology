/-
The bicollar of a regular level of a function on a bordism.
-/
import Canon.Lemmas.Bordism.ProperFilling.LevelBicollar
import Canon.Manifold.Morse

/-!
# The bicollar of a regular level

A level without critical points of a smooth function on a bordism, between values taken only in
the interior, is a closed oriented manifold with a bicollar on which the function is the level
plus the first coordinate.

## Main results

* `BordismB.exists_bicollar_of_regular`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The bicollar of a regular level.**  A level without critical points of a smooth function,
strictly between values taken only in the interior, is a closed oriented manifold with a
bicollar on which the function is the level plus the first coordinate. -/
theorem exists_bicollar_of_regular (W : BordismB M N) {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {a b c : ℝ}
    (hint₀ : ∀ x, f x ∈ Ioo a b → (𝓡∂ (m + 1)).IsInteriorPoint x) (hac : a < c) (hcb : c < b)
    (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (β : ℝ × L.carrier → W.carrier),
      0 < δ ∧ a + δ < c ∧ c + δ < b ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation β p) ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1) ∧
      ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ} := by
  obtain ⟨δ₀, hδ₀, ha', hb'⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ a + δ₀ < c ∧ c + δ₀ < b :=
    ⟨min ((c - a) / 2) ((b - c) / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left ((c - a) / 2) ((b - c) / 2)],
      by linarith [min_le_right ((c - a) / 2) ((b - c) / 2)]⟩
  obtain ⟨L, δ, β, hδ, hδδ₀, h⟩ := exists_bicollar_of_isCompact W.orientation hf hδ₀
    (isClosed_le (hf.continuous.sub continuous_const).abs continuous_const).isCompact
    (fun x hx => hint₀ x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩)
    fun x hx h0 => hreg x hx ⟨(hf x).mdifferentiableAt (by simp), h0⟩
  exact ⟨L, δ, β, hδ, by linarith, by linarith, h⟩

end BordismB

end
