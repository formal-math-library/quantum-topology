/-
Two-dimensional bordisms embedded in space and height by a Morse function.
-/
import Canon.Lemmas.Bordism.MorseFunction

/-!
# Embedded Morse surfaces

A surface in `ℝ³ × ℝ` on which the height is a Morse function is studied through its levels.
Here the surface is a two-dimensional bordism `W`, the height is a normalised Morse function `f`
on it, and a map `Φ` to `ℝ³` completes `f` to an embedding of `W` in `ℝ³ × ℝ`.

## Main definitions

* `BordismB.IsMorseEmbedding W f Φ`: the map `x ↦ (Φ x, f x)` embeds the bordism `W` in
  `ℝ³ × ℝ`, and the height `f` is a normalised Morse function with distinct critical values.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The map `Φ` into `ℝ³`, together with the normalised Morse function `f` as height, **embeds
the two-dimensional bordism `W` in `ℝ³ × ℝ`**: `f` is a Morse function with values in `[0, 1]`,
normalised along the collars, with distinct critical values, and `x ↦ (Φ x, f x)` is smooth and
injective with injective differential. -/
structure IsMorseEmbedding (W : BordismB M N) (f : W.carrier → ℝ)
    (Φ : W.carrier → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The height is a normalised Morse function. -/
  isMorseOn : IsMorseOn W f 0 1
  /-- The critical values are distinct. -/
  injOn : InjOn f (criticalSet W f)
  /-- The map to space is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ
  /-- The map to space and height is injective. -/
  injective : Function.Injective fun x => (Φ x, f x)
  /-- The map to space and height has injective differential. -/
  injective_mfderiv : ∀ x, Function.Injective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x => (Φ x, f x)) x)

end BordismB
