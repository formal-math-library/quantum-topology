/-
The Heegaard splitting of genus one of the 3-sphere along the Clifford torus.
-/
import Canon.Surface.Torus
import Canon.WRT.HeegaardSplitting

/-!
# The splitting of the sphere along the Clifford torus

The vectors and operators of the torus in the skein theory of Blanchet, Habegger, Masbaum and
Vogel are formed for a Heegaard splitting of genus one of the 3-sphere with the torus
`Circle × Circle` as its surface.  This file names the usual one.

## Main definitions

* `Export.IsCliffordSplitting s`: the splitting `s` is the one along the Clifford torus, with the
  first circle factor of the torus a longitude and the second a meridian of the first solid torus.
-/

noncomputable section

namespace Export

/-- The Heegaard splitting `s` of genus one of the 3-sphere is the splitting **along the Clifford
torus**.  Writing a point of the sphere of `ℝ⁴` as two complex numbers `z₁ = x₀ + i x₁`,
`z₂ = x₂ + i x₃`, its first open solid torus is `|z₂| < |z₁|`, and its two-sided collar sends the
point `(u, w)` of the torus at the height `t` to `(√(1 - ρ) u, √ρ w)` with
`ρ = (1 + t / √(1 + t²)) / 2`.  The level `0` is the torus `|z₁| = |z₂|`; the circles
`{1} × Circle` bound discs in the first solid torus and the circles `Circle × {1}` in the second,
so the first are meridians and the second are longitudes of the first solid torus.

See more: clay-rolfsen-ordered-groups p.72
Convention: the source's `(x, w)`, `(y, z)` are here `(x₀, x₁)`, `(x₂, x₃)` and the solid torus `|z₂| < |z₁|` is the first; the collar and the identification of the Clifford torus with `Circle × Circle` are fixed by the formula, and the orientation of the sphere is then the one that the collar preserves. -/
structure IsCliffordSplitting (s : WRT.HeegaardSplitting Surface.torusOrientation 1) : Prop where
  /-- The first open solid torus is where the first complex coordinate is the larger one. -/
  mem_lower_iff : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ s.lower ↔
    x.1 2 ^ 2 + x.1 3 ^ 2 < x.1 0 ^ 2 + x.1 1 ^ 2
  /-- The collar in coordinates. -/
  bicollar_apply : ∀ (u w : Circle) (t : ℝ),
    (s.bicollar ((u, w), t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[√(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).re,
        √(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).im,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).re,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).im]

end Export

end
