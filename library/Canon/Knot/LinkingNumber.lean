/-
The linking number of two components of a link in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Linking numbers

The linking number of two components of a parametrized link in `ℝ³ = EuclideanSpace ℝ (Fin 3)`,
given by the integral formula of Gauss, its transport to links in the 3-sphere `S³ = ℝ³ ∪ {∞}`,
and the notions built directly on them.

## Main definitions

* `Knot.curveLinkingNumber α β`: the integer nearest to the Gauss linking integral
  `Knot.linkingIntegral α β` of two closed curves of period `2π`, divided by `4π`.
* `Knot.Link.linkingNumber L i j`: the linking number of the components `i` and `j` of a link `L`
  in `ℝ³`, an integer.
* `Knot.Link.totalLinkingNumber L`: the sum of the linking numbers over the pairs of components of
  a link in `ℝ³`.
* `Knot.Link.sphereLinkingNumber L i j`: the linking number of the components `i` and `j` of a
  link `L` in `S³`.
* `Knot.Link.linkingMatrix L f`: the linking matrix of a link `L` in `S³` with the integers `f i`
  as framings.
* `Knot.Link.IsAlgebraicallySplit L`: different components of the link `L` in `S³` always have
  linking number zero.

For a link `L` in `ℝ³`, the last two notions are read on its image `L.toSphere` in `S³`.
-/

open scoped Manifold

noncomputable section

namespace Knot

/-- The linking number of two closed curves `α`, `β` of period `2π` in `ℝ³` by the formula of
Gauss: the integer nearest to
`(1 / 4π) ∫₀^{2π} ∫₀^{2π} det (α'(s), β'(t), α(s) - β(t)) / |α(s) - β(t)|³ dt ds`,
the double integral being `Knot.linkingIntegral α β`.  It is used for smooth curves that do not
meet, where the integrand is defined everywhere. -/
def curveLinkingNumber (α β : ℝ → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  round (linkingIntegral α β / (4 * Real.pi))

namespace Link

variable {n : ℕ}

/-- The linking number of the components `i` and `j` of a link `L` in `ℝ³`, by the integral
formula of Gauss: the integer nearest to
`(1 / 4π) ∫₀^{2π} ∫₀^{2π} det (L_i'(s), L_j'(t), L_i(s) - L_j(t)) / |L_i(s) - L_j(t)|³ dt ds`.
For two different components this number is an integer already, so that nothing is lost in taking
the nearest one.

See more: cdm-vassiliev-book p.42
See more: cdm-vassiliev-book p.44
Convention: a component has linking number `0` with itself; the sign is that of the intersection number with a spanning disc and of the crossing formula, a positive crossing counting `+1/2`: the mixed product is that of `L_j(t) - L_i(s)` with its derivatives `-L_i'(s)` and `L_j'(t)`. -/
def linkingNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) : ℤ :=
  if i = j then 0 else curveLinkingNumber (L i) (L j)

/-- The total linking number of a link in `ℝ³`: the sum of the linking numbers of its components
over all unordered pairs of distinct components.

See more: standard textbooks -/
def totalLinkingNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : ℤ :=
  ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0

/-- The linking number of the components `i` and `j` of a link `L` in the 3-sphere
`S³ = ℝ³ ∪ {∞}`: the linking number `Knot.Link.linkingNumber` of the components `i` and `j` of a
link of `ℝ³` whose image `Knot.Link.toSphere` in the sphere is isotopic to `L`.  There is such a
link of `ℝ³` (`Knot.Link.exists_isotopic_toSphere`), two of them are isotopic in `ℝ³`
(`Knot.Link.isotopic_of_isotopic_toSphere_both`), and the value does not depend on the one chosen
(`Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere`).

See more: standard textbooks
Convention: a component has linking number `0` with itself; the 3-sphere is oriented so that the inverse stereographic projection `Knot.stereoInv` from `ℝ³` preserves orientation (two fibres `t ↦ (e^{it} z, e^{it} w)` of the Hopf fibration then have linking number `+1`). -/
def sphereLinkingNumber (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i j : Fin n) : ℤ :=
  (Classical.choose L.exists_isotopic_toSphere).linkingNumber i j

/-- The linking matrix of a link `L` in the 3-sphere whose `i`-th component carries the integer
framing `f i`: the square matrix with the framings on the diagonal and the linking numbers of the
pairs of distinct components off the diagonal.

See more: beke-hayden-tour-dimension-four p.7
See more: habiro-le-unified-simple-lie p.19
See more: bcgp-non-semisimple-tqft p.51
Convention: a framed link of the 3-sphere is given by the link `L` and the integer framings `f i` of its components, the framing of a component being its linking number with its parallel. -/
def linkingMatrix (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then f i else L.sphereLinkingNumber i j

/-- Algebraically split links in the 3-sphere: whenever two components are different, their
linking number vanishes.

See more: habiro-le-unified-simple-lie p.10
See more: habiro-unified-wrt p.5 -/
def IsAlgebraicallySplit (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Prop :=
  ∀ i j, i ≠ j → L.sphereLinkingNumber i j = 0

end Link

end Knot
