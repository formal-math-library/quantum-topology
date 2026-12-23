/-
Pseudo-Anosov homeomorphisms with their measured foliations, and isotopy of such foliations.
-/
import Canon.Surface.MeasuredFoliationPair
import Canon.Topology.Isotopy

/-!
# Pseudo-Anosov structures

The structure of a pseudo-Anosov homeomorphism `φ` of a marked surface is a transverse pair of
measured foliations that `φ` preserves, with the factor by which `φ` multiplies the transverse
measure of the first and divides that of the second.  Two such structures of isotopic homeomorphisms
agree up to isotopy and up to the scale of the two measures.

A marked surface `(Sbar, P)` is given by the inclusion `ι : S → Sbar` of the punctured surface
`S = Sbar ∖ P`, and a homeomorphism of the marked surface by its restriction to `S`, as in
`Surface.TransverseMeasuredFoliations`.

## Main definitions

* `FurtherTheorems.PseudoAnosov.IsPseudoAnosovWith F φ c`: the homeomorphism `φ` is pseudo-Anosov
  with the pair `F` and the stretch factor `c`.
* `FurtherTheorems.PseudoAnosov.IsIsotopicUpToScaling F F'`: a homeomorphism isotopic to the identity
  carries the pair `F` onto the pair `F'` and scales the two transverse measures.
-/

open Filter Surface
open scoped Topology

namespace FurtherTheorems.PseudoAnosov

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The homeomorphism `φ` of the marked surface `(Sbar, P)` is *pseudo-Anosov with the transverse
pair `F = (F⁺, F⁻)` of measured foliations and the stretch factor `c`*: `ι : S → Sbar` presents `S`
as the closed surface `Sbar` less the finite set `P`, the number `c` is greater than `1`, and `φ`
preserves both foliations.  It multiplies the transverse measure `|dy|` of `F⁺`, whose leaves are
horizontal, by `c`, and the transverse measure `|dx|` of `F⁻`, whose leaves are vertical, by `c⁻¹`.
So `φ⁻¹ (F⁺, F⁻) = (c F⁺, c⁻¹ F⁻)`.

See more: bmw-thurston-s-theorem p.3
Convention: a homeomorphism of `(Sbar, P)` is given by its restriction `φ` to `S = Sbar ∖ P`, which may permute the punctures; surfaces are connected and orientable; on the torus this includes the linear Anosov maps. -/
def IsPseudoAnosovWith (F : TransverseMeasuredFoliations ι) (φ : S ≃ₜ S) (c : ℝ) : Prop :=
  (∃ g n : ℕ, IsPuncturedSurface ι g n) ∧ 1 < c ∧ F.IsStretchedBy φ c⁻¹

/-- Two transverse pairs `F` and `F'` of measured foliations of the marked surface `(Sbar, P)` are
*isotopic up to scaling*: there is a homeomorphism `h` of `(Sbar, P)`, isotopic to the identity
relative to `P`, that takes the two foliations of `F` to those of `F'` and multiplies their transverse
measures `|dx|` and `|dy|` by positive constants `a` and `b`.  So `h` maps the singular points of `F`
onto those of `F'`, and in natural coordinates of `F` and `F'` it is
`(x, y) ↦ (± a x + u, ± b y + v)`.

See more: bmw-thurston-s-theorem p.3
Convention: a pseudo-Anosov structure is unique up to isotopy when the two measures are taken up to scale, each with a factor of its own; homeomorphisms and isotopies of `(Sbar, P)` are given on `S = Sbar ∖ P`; the natural coordinates of `F` and `F'` may give opposite orientations, so the two signs are independent. -/
def IsIsotopicUpToScaling (F F' : TransverseMeasuredFoliations ι) : Prop :=
  ∃ (h : S ≃ₜ S) (a b : ℝ), h.IsotopicB (Homeomorph.refl S) ∧ 0 < a ∧ 0 < b ∧
    h '' F.singular = F'.singular ∧
      ∀ e ∈ F.charts, ∀ e' ∈ F'.charts, ∀ x ∈ e.source, h x ∈ e'.source →
        ∃ (σ τ : ℤˣ) (u v : ℝ), ∀ᶠ w in 𝓝 x,
          (e' (h w)).re = (σ : ℤ) * a * (e w).re + u ∧
            (e' (h w)).im = (τ : ℤ) * b * (e w).im + v

end FurtherTheorems.PseudoAnosov
