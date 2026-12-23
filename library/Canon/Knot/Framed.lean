/-
Framed links in a real normed space: links with a normal vector field, their isotopy and
equivalence, and the blackboard framing.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Framed links

A framed link is a link together with a normal vector field: along every component a smooth
family of vectors that is nowhere tangent to the component.  Two framed links are isotopic if one
can be deformed into the other within the class of framed links.

## Main definitions

* `Knot.FramedLink F n`: framed parametrized links with `n ≥ 0` components in the real normed
  space `F`; the sources' case is `F = ℝ³`.
* `Knot.FramedLink.IsotopicB`: smooth isotopy of framed links.
* `Knot.FramedLink.Equivalent`: isotopy of framed oriented links with unnumbered components.
* `Knot.FramedLink.IsBlackboard`: the field of a framed link in `ℝ³` is the constant vector along
  the third coordinate axis, the field of the blackboard framing of a diagram.

Constructors, the relabelled framed link and the first lemmas are in `Canon.Lemmas.Knot.Framed`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A framed link with `n` components in the real normed space `F`: a parametrized link together
with a normal vector field.  The field along the `i`-th component is the smooth `2π`-periodic
family of vectors `framing i t`, attached at the point of parameter `t`; it is nowhere tangent to
the component, that is, `framing i t` is never a real multiple of the velocity of the component at
`t`.  In particular the field vanishes nowhere.

See more: le-murakami-universal-vk p.5
See more: cdm-vassiliev-book p.32
Convention: a normal field is represented by a nowhere-tangent field, as for tangles; the ambient space is any real normed space, the sources' case being `ℝ³`. -/
structure FramedLink (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    extends Link 𝓘(ℝ, F) F n where
  /-- The vector of the field at the point of parameter `t` of the `i`-th component. -/
  framing (i : Fin n) (t : ℝ) : F
  /-- The field along each component is smooth. -/
  contDiff_framing' : ∀ i, ContDiff ℝ ∞ (framing i)
  /-- The field along each component has period `2π`. -/
  periodic_framing' : ∀ i, Function.Periodic (framing i) (2 * Real.pi)
  /-- The field is nowhere tangent to the link. -/
  not_tangent' : ∀ i t (c : ℝ), framing i t ≠ c • deriv (toFun i) t

namespace FramedLink

/-- Two framed links are isotopic if one can be deformed into the other within the class of
framed links: there is a family `G u` of framed links, whose curves and whose fields depend
smoothly on the real parameter `u` jointly with the parameter of the circles, with `G 0 = L` and
`G 1 = L'`.  Components keep their labels and their orientations.  For compact links the isotopy
extension theorem turns such a family into a family of diffeomorphisms of the space.

See more: le-murakami-universal-vk p.5
See more: cdm-vassiliev-book p.32
Convention: a deformation is taken in the standard equivalent form of a smooth family of framed links, as for isotopy of links, with its parameter on the real line and the two links at `0` and `1`; components are numbered and keep their numbers; for unnumbered components see `Knot.FramedLink.Equivalent`. -/
def IsotopicB (L L' : FramedLink F n) : Prop :=
  ∃ G : ℝ → FramedLink F n,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2) ∧ G 0 = L ∧ G 1 = L'

/-- Two framed links are equivalent as framed oriented links if they are isotopic, as framed
links, after a relabelling of the components: for some permutation `σ` of the labels, the framed
link `K` whose `i`-th component is the `σ i`-th component of `L`, with its field, is isotopic
to `L'`.

See more: le-murakami-universal-vk p.5
See more: cdm-vassiliev-book p.32
Convention: the framed links of the sources have no numbering of their components, so a relabelling of the components is allowed; the orientations are kept; with numbered components the relation is `Knot.FramedLink.IsotopicB`. -/
def Equivalent (L L' : FramedLink F n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (K : FramedLink F n),
    (∀ i t, K.toFun i t = L.toFun (σ i) t) ∧ (∀ i t, K.framing i t = L.framing (σ i) t) ∧
      K.IsotopicB L'

/-- The field of the framed link `L` in `ℝ³` is the constant vector `(0, 0, 1)`, the unit vector
of the third coordinate axis.  This is the field of the blackboard framing of a link diagram:
diagrams are projections along the third coordinate axis, and the field is perpendicular to the
plane of the diagram at every point of every component, so the curve of the framing is the link
shifted perpendicularly to this plane.  Le and Murakami frame the tangle of a tangle diagram in
this way, by one normal vector at every point.  A field that lies in the plane of the diagram
and is perpendicular to the link, the other usual form of the blackboard framing, gives an
isotopic framed link.

See more: le-murakami-universal-vk p.6
See more: cdm-vassiliev-book p.268
Convention: a condition on the framed link alone, its diagram being its projection along the third axis; the field is the unit vector `(0, 0, 1)` of this axis, perpendicular to the plane of projection, where Le and Murakami project along the second axis and take `(0, -1, 0)`; the projection need not be generic. -/
def IsBlackboard (L : FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, L.framing i t = EuclideanSpace.single 2 1

end FramedLink

end Knot
