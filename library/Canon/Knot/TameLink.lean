/-
Ambient isotopy of oriented links given by closed curves, and tame links of the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Knot.Polygonal
import Canon.Knot.Stereographic
import Canon.Topology.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Hom.Basic

/-!
# Ambient isotopy of oriented links, and tame links

An oriented link with `l` components in a space `M` is given here by `l` closed curves
`γ i : ℝ → M` of period `2π`, each run in the direction of its component, in the way the
components of a smooth link `Knot.Link` are given.  No smoothness is asked of the curves: this is
the setting of the links of point-set topology, among which the tame ones are singled out.

## Main definitions

* `Knot.OrientedLinkAmbientIsotopic γ γ'`: a homeomorphism of the ambient space isotopic to the
  identity carries the oriented link `γ` onto the oriented link `γ'`, directions included; the
  components are not numbered.
* `Knot.IsTameLink L`: the closed curves `L i` in the 3-sphere are pairwise disjoint embedded
  circles, and their union is ambient isotopic to a polygonal link.

For a single closed curve parametrized by the unit circle, ambient isotopy of oriented knots is
`Knot.OrientedAmbientIsotopic` of `Canon.Knot.OrientedAmbient`; for the images alone, it is
`Knot.AmbientIsotopic` of `Canon.Knot.Ambient`.  Tame knots as subsets of the sphere are
`Knot.IsTameKnot` of `Canon.Knot.TameKnot`.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M] {l : ℕ}

/-- Two oriented links `γ` and `γ'` with `l` components in a space `M`, each component given by a
closed curve `ℝ → M` of period `2π` run in its direction, are *ambient isotopic as oriented
links* if a homeomorphism `g` of `M` isotopic to the identity (the end of a continuous family of
homeomorphisms of `M` that starts at the identity) carries `γ` onto `γ'`, directions included.
In formulas: there are a bijection `σ` of the set of indices, matching the components of `γ` with
those of `γ'`, and for each component an increasing bijection `θ i` of the line that commutes
with the translation by `2π` (a change of parameter of the circle that keeps its direction), such
that `g (γ i t) = γ' (σ i) (θ i t)` for all `i` and `t`.

See more: hass-lagarias-pippenger-complexity p.7
See more: purcell-hyperbolic-knot-theory p.14
Convention: the links are oriented and their components are not numbered; a component is a curve of period 2π, as for `Knot.Link`, and curves that differ by an increasing bijection of the line commuting with the translation by 2π give the same oriented circle; `M` is any space. -/
def OrientedLinkAmbientIsotopic (γ γ' : Fin l → ℝ → M) : Prop :=
  ∃ (g : M ≃ₜ M) (σ : Equiv.Perm (Fin l)) (θ : Fin l → ℝ ≃o ℝ),
    (Homeomorph.refl M).IsotopicB g ∧
      (∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
      ∀ i t, g (γ i t) = γ' (σ i) (θ i t)

/-- A link `L` with `l` components in the 3-sphere, each component given by a closed curve
`L i : ℝ → S³`, is *tame* if it is ambient isotopic to a polygonal link.  In detail, `L` is a
link of `l` embedded circles: every `L i` is continuous and has period `2π`, and two parameters
have the same image only if they lie on the same component and differ by a multiple of `2π`, so
that the components are pairwise disjoint closed curves without double points.  And the union of
the components is ambient isotopic in the sphere (`Knot.AmbientIsotopic`) to the image, under the
inverse stereographic projection (`Knot.stereoInv`), of a polygonal link with `l` components of
Euclidean 3-space (`Knot.IsPolygonalLink`).  The curves `L i` need not be polygonal or smooth.

See more: hass-lagarias-pippenger-complexity p.7
Convention: the link lies in the 3-sphere, the one-point compactification of 3-space; the polygonal link lies in 3-space and is carried to the sphere by the inverse stereographic projection. Each component is a closed curve of period 2π, whose direction orients it and plays no role in tameness. -/
def IsTameLink (L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (∀ i, Continuous (L i)) ∧ (∀ i, Function.Periodic (L i) (2 * Real.pi)) ∧
    (∀ i j s t, L i s = L j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
      IsPolygonalLink P l ∧ AmbientIsotopic (⋃ i, Set.range (L i)) (stereoInv '' P)

end Knot
