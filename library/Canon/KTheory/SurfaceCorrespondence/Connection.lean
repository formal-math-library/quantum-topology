/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Flat connections of a surface

Let `Σ` be a connected surface of genus `g` with `p` incoming and `m + 1` outgoing circles, based
at the first outgoing circle, with a base point on each other circle.  A flat `G`-connection on it
is given by the holonomies `a_i`, `b_i` of the handles, `c_j` of the incoming circles and `d_k` of
the outgoing ones, and parallel transports `δ_k` to the base points of the outgoing circles after
the first, the first outgoing holonomy being determined by the relation of the surface.  The
gauge transformations at the base points of the incoming circles are used up by making the
transports to them trivial, so the stack is the space of these data divided by `G^(m+1)`.

## Main definitions

* `KTheory.ConjugationTwisting.SurfaceConnection`: the flat connections of the surface.
* `KTheory.ConjugationTwisting.SurfaceConnection.gaugeAction`: the action of the gauge
  transformations at the base points.
-/

noncomputable section

open Topology

namespace KTheory.ConjugationTwisting

/-- The parallel transports that are free in a flat connection of a surface of genus `g` with `p`
incoming and `m + 1` outgoing circles: those of the `2 g` loops of the handles, of the `p`
incoming circles and of the `m` paths to the outgoing circles after the first. -/
abbrev SurfaceSlot (g p m : ℕ) : Type :=
  (Fin g ⊕ Fin g) ⊕ Fin p ⊕ Fin m

/-- The end point of a path: the base point `0` for a loop, and the base point of the outgoing
circle for a path to it. -/
def slotEnd {g p m : ℕ} : SurfaceSlot g p m → Fin (m + 1) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Fin.succ)

/-- **Flat connections of a surface** of genus `g` with `p` incoming and `m + 1` outgoing circles,
as the data of a based presentation: the free parallel transports and the holonomies of the
outgoing circles after the first.  The gauge transformations `G^(m+1)` at the base points act on
them by `SurfaceConnection.gaugeAction`.  Every one comes from a connection with a base point inside
the surface and one on each circle
(`QuantisationTheory.SurfacePresentation.BasedConnection.reduce_expand`), and the choices are harmless
(`QuantisationTheory.SurfacePresentation.BasedConnection.existsUnique_smul`).  On an actual surface
the flat connections are the parallel transports between the base points of the outgoing circles:
every multiplicative function on the homotopy classes of these paths comes from exactly one of them
(`QuantisationTheory.SurfacePresentation.existsUnique_transportAlong`, and for all components together
`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11
Convention: base points as in the source, the one of the surface on the first outgoing circle; transports to incoming circles are gauged to one; the surface is connected and has an outgoing circle, as in Theorem 2.16 (ii), so closed surfaces are not of this kind. -/
def SurfaceConnection (G : Type*) (g p m : ℕ) : Type _ :=
  (SurfaceSlot g p m → G) × (Fin m → G)

namespace SurfaceConnection

variable {G : Type*} {g p m : ℕ}

/-- The parallel transports of a connection. -/
def transport (x : SurfaceConnection G g p m) : SurfaceSlot g p m → G :=
  Prod.fst x

/-- The holonomies of the outgoing circles after the first. -/
def tailHolonomy (x : SurfaceConnection G g p m) : Fin m → G :=
  Prod.snd x

instance [TopologicalSpace G] : TopologicalSpace (SurfaceConnection G g p m) :=
  instTopologicalSpaceProd

instance [TopologicalSpace G] [CompactSpace G] : CompactSpace (SurfaceConnection G g p m) :=
  inferInstanceAs (CompactSpace ((SurfaceSlot g p m → G) × (Fin m → G)))

variable [Group G]

/-- **The gauge action** of `G^(m+1)` on flat connections: a gauge transformation, given by its
values at the base points, conjugates the holonomy of a loop or of a circle by its value at the base
point there, and multiplies the parallel transport along a path by its values at the two ends. The
gauge transformations at all base points, the one inside the surface and those on all circles
included, act on the connections with these base points; a gauge transformation between two reduced
connections comes from exactly one of those between the connections that they reduce, so both
actions have equivalent groupoids:
`QuantisationTheory.SurfacePresentation.BasedConnection.existsUnique_smul`,
`QuantisationTheory.SurfacePresentation.BasedConnection.reduce_expand`. On an actual surface the gauge
action is that on its parallel transports, at the two ends of each path
(`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11 -/
instance gaugeAction : MulAction (Fin (m + 1) → G) (SurfaceConnection G g p m) where
  smul u x := (fun s => u 0 * x.transport s * (u (slotEnd s))⁻¹,
    fun k => u k.succ * x.tailHolonomy k * (u k.succ)⁻¹)
  one_smul x := by refine Prod.ext (funext fun s => ?_) (funext fun k => ?_) <;>
    exact (congrArg _ inv_one).trans ((mul_one _).trans (one_mul _))
  mul_smul u v x := Prod.ext
    (funext fun _ => by
      change u 0 * v 0 * _ * (u _ * v _)⁻¹ = u 0 * (v 0 * _ * (v _)⁻¹) * (u _)⁻¹; group)
    (funext fun _ => by
      change u _ * v _ * _ * (u _ * v _)⁻¹ = u _ * (v _ * _ * (v _)⁻¹) * (u _)⁻¹; group)

variable [TopologicalSpace G] [IsTopologicalGroup G]

instance : ContinuousSMul (Fin (m + 1) → G) (SurfaceConnection G g p m) :=
  ⟨show Continuous fun q : (Fin (m + 1) → G) × ((SurfaceSlot g p m → G) × (Fin m → G)) =>
      ((fun s => q.1 0 * q.2.1 s * (q.1 (slotEnd s))⁻¹),
        fun k => q.1 (Fin.succ k) * q.2.2 k * (q.1 (Fin.succ k))⁻¹) by fun_prop⟩

end SurfaceConnection

end KTheory.ConjugationTwisting

end
