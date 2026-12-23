/-
Links of a thickened surface seen through their projected components.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The projection of a link in a thickened surface

A framed oriented link in `F × ℝ` has a class in the framed HOMFLYPT skein, and for each component
a loop of the surface, the projection of its centre line.

## Main definitions

* `Homfly.linkClass o a z δ b hb`: the class of the link given by the bands `b`.
* `Homfly.IsLinkWithProjection o a z δ x c`: `x` is the class of a link that represents the
  curves `c i`, the free homotopy classes of its projected components.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {R : Type*} [CommRing R]

/-- The element of the framed HOMFLYPT skein of `F × ℝ` that a framed oriented link represents.  The
link is given by a family `b` of bands, one for each component, which is run in the direction of the
first variable; isotopic links represent the same element.  Any three scalars of a ring are allowed,
and `F` may have any dimension.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: ekholm-shende-skeins-branes p.6
Convention: the oriented 3-manifold is the thickened surface `F × ℝ`; the scalars are those of `FramedSkein`, `a` for one more positive twist, `z` for the smoothing and `δ` for a circle, which are `v⁻¹`, `s - s⁻¹` and `(a - a⁻¹) / z` in the sources. -/
abbrev linkClass (o : Manifold.Orientation I F) (a z δ : R) {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) : FramedSkein (thickenedOrientation o) a z δ :=
  FramedSkein.mk (thickenedOrientation o) a z δ b hb

/-- The element `x` of the skein algebra of `F × ℝ` is the class of a link that represents the
curves `c i` of the surface `F`: some framed oriented link of that class has `n` components, and the
projection on `F` of its component `i`, run once in its direction, is freely homotopic to `c i`.  So
`x` determines no diagram, and the `c i` matter only through their free homotopy classes, the
classes `[C]` of the components `C` in Turaev's quantisation theorem.  The definition makes sense
for `F` of any dimension.

See more: przytycki-skein-modules-handbook p.19
See more: morton-samuelson-homflypt-skein-algebra p.8
See more: Turaev, Skein quantization of Poisson algebras of loops on surfaces (1991)
Convention: knots representing curves, for links, read on a framed link through its class in the skein; framing and crossings are free, only the homotopy class of the projection being read; `F × ℝ` stands for `F × I`; components in any order, numbered to match c; a curve is a loop up to free homotopy. -/
def IsLinkWithProjection (o : Manifold.Orientation I F) (a z δ : R)
    (x : FramedSkein (thickenedOrientation o) a z δ) {n : ℕ} (c : Fin n → C(Circle, F)) : Prop :=
  ∃ (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (γ : Fin n → C(Circle, F)),
    (∀ i s, γ i (Circle.exp (2 * Real.pi * s)) = (b i (s, 0)).1) ∧
      (∀ i, (γ i).Homotopic (c i)) ∧ x = linkClass o a z δ b hb

end Homfly
