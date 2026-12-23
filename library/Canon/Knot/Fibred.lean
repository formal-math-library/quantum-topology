/-
Fibred knots and their fibre surfaces.
-/
import Canon.Knot.Seifert
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.Complex.Circle

/-!
# Fibred knots

A knot `K` in a 3-manifold `M` is fibred when its complement is the total space of a locally
trivial fibre bundle over the circle whose fibres are the interiors of Seifert surfaces of `K`:
the closure in `M` of each fibre is a Seifert surface of `K`.  A Seifert surface is a fibre
surface of `K` when it arises in this way.  The ambient manifold is any manifold modelled on
`ℝ³`; the case of the sources is the 3-sphere, and only a compact manifold contains a fibred
knot, since the closures of the fibres are compact and cover it.

## Main definitions

* `Knot.IsFibration K p`: the map `p` from the complement of `K` to the circle is such a bundle
  (auxiliary).
* `Knot.IsFibred K`: the knot `K` is fibred.
* `Knot.IsFibreSurface K F`: the set `F` is a fibre surface of the knot `K`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `p` from the complement of the knot `K` to the circle is a fibration of the knot
complement by Seifert surfaces: it is a locally trivial fibre bundle (every point `z` of the
circle has a neighbourhood over which `p` is the projection of a product with the fibre
`p ⁻¹' {z}`), and the closure in `M` of every fibre is a Seifert surface of `K`. -/
def IsFibration (K : Link (𝓡 3) M 1) (p : ↥(K.carrierᶜ) → Circle) : Prop :=
  (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
    ∀ z : Circle, IsSeifertSurface K (closure (Subtype.val '' (p ⁻¹' {z})))

/-- The knot `K` in the 3-manifold `M` is **fibred**: there is a locally trivial fibre bundle
from the complement of `K` onto the circle such that the closure in `M` of each fibre is a
Seifert surface of `K`, that is, a compact connected orientable surface with boundary `K`.
These closures cover `M`, so a Hausdorff `M` that contains a fibred knot is compact.

See more: clay-rolfsen-ordered-groups p.44
See more: ni-knot-floer-fibred p.2
Convention: the bundle is a topological one, and that its fibres are surfaces bounded by the knot is said through their closures; the ambient space is any manifold modelled on `ℝ³`, the source's case being the 3-sphere; in a Hausdorff manifold that is not compact, such as `ℝ³`, no knot is fibred. -/
def IsFibred (K : Link (𝓡 3) M 1) : Prop :=
  ∃ p : ↥(K.carrierᶜ) → Circle, IsFibration K p

/-- The subset `F` of `M` is a **fibre surface** of the knot `K`: it contains the knot, and what
is left of it after removing the knot is one of the fibres of a locally trivial fibre bundle
from the complement of `K` onto the circle, the closure of each of whose fibres is a Seifert
surface of `K`.  Then `F` is itself the closure of that fibre, hence a Seifert surface of `K`.

See more: ni-knot-floer-fibred p.2
Convention: the bundle is a topological one, as for `Knot.IsFibred`. -/
def IsFibreSurface (K : Link (𝓡 3) M 1) (F : Set M) : Prop :=
  K.carrier ⊆ F ∧ ∃ p : ↥(K.carrierᶜ) → Circle, IsFibration K p ∧
    ∃ z : Circle, Subtype.val '' (p ⁻¹' {z}) = F \ K.carrier

end Knot
