/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.TopManifold.Closed
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# The Teichmüller space of marked hyperbolic surfaces

A closed hyperbolic surface is a compact hyperbolic manifold of dimension 2
(`Hyperbolic.ManifoldStructure 2`). A *marking* of a closed hyperbolic surface `M` by a space
`S` is a homotopy equivalence `f : S → M`. Two marked surfaces `(M, f)` and `(M', f')` are
equivalent when there is an isometry `h : M → M'` with `h ∘ f` homotopic to `f'`. The
Teichmüller space of a closed connected surface `S` is the set of the classes of the closed
hyperbolic surfaces marked by `S` for this relation.

## Main definitions

* `Hyperbolic.ManifoldStructure.IsIsometry s s' h`: the homeomorphism `h` is an isometry of the
  hyperbolic structures `s` and `s'`.
* `Hyperbolic.ManifoldStructure.IsMarkedIsometric s f s' f'`: an isometry of the hyperbolic
  structures `s` and `s'` carries the map `f` to the map `f'`, up to homotopy.
* `Hyperbolic.MarkedSurface S`: the closed hyperbolic surfaces marked by the space `S`.
* `Hyperbolic.MarkedSurface.IsEquivalent`: the equivalence of marked hyperbolic surfaces.
* `Hyperbolic.IsClosedConnectedSurface S`: the space `S` is a closed connected surface.
* `Hyperbolic.TeichmullerSpace S`: the Teichmüller space of the closed connected surface `S`.
-/

universe u

open Topology

namespace Hyperbolic

/-- The homeomorphism `h : M → M'` is an isometry of the hyperbolic structures `s` of `M` and
`s'` of `M'`: for every chart `φ` of `s` and every chart `ψ` of `s'`, near each point `x` of the
domain of `φ` which `h` sends into the domain of `ψ`, the map `ψ ∘ h` is `φ` followed by an
isometry of hyperbolic space. -/
def ManifoldStructure.IsIsometry {d : ℕ} {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] (s : ManifoldStructure d M) (s' : ManifoldStructure d M')
    (h : M ≃ₜ M') : Prop :=
  ∀ φ ∈ s.atlas, ∀ ψ ∈ s'.atlas, ∀ x ∈ φ.source, h x ∈ ψ.source →
    ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, ψ (h y) = g (φ y)

/-- The hyperbolic manifolds `M` and `M'`, with the hyperbolic structures `s` and `s'` and the
continuous maps `f : S → M` and `f' : S → M'` of a space `S`, are isometric by an isometry which
carries `f` to `f'` up to homotopy: there is an isometry `h : M → M'` of the structures for which
`h ∘ f` is homotopic to `f'`. -/
def ManifoldStructure.IsMarkedIsometric {d : ℕ} {S M M' : Type*} [TopologicalSpace S]
    [TopologicalSpace M] [TopologicalSpace M'] (s : ManifoldStructure d M) (f : C(S, M))
    (s' : ManifoldStructure d M') (f' : C(S, M')) : Prop :=
  ∃ h : M ≃ₜ M', s.IsIsometry s' h ∧ ((h : C(M, M')).comp f).Homotopic f'

/-- A closed hyperbolic surface marked by the space `S`: a compact space `M` with a hyperbolic
structure of dimension 2, which makes it a Hausdorff space with a countable basis, and a
continuous map `f : S → M`, the marking, which is a homotopy equivalence, that is, which has an
inverse up to homotopy.

See more: standard textbooks
Convention: the space of the surface lies in the universe of `S`; `S` may be any topological space here, and the Teichmüller space asks it to be a closed connected surface. -/
structure MarkedSurface (S : Type u) [TopologicalSpace S] where
  /-- The space of the surface. -/
  carrier : Type u
  /-- The topology of the surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The surface is closed: its space is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The hyperbolic structure of dimension 2 of the surface. -/
  hyperbolic : ManifoldStructure 2 carrier
  /-- The marking of the surface. -/
  marking : C(S, carrier)
  /-- The marking has an inverse up to homotopy. -/
  exists_homotopyInverse : ∃ g : C(carrier, S),
    (g.comp marking).Homotopic (ContinuousMap.id S) ∧
      (marking.comp g).Homotopic (ContinuousMap.id carrier)

variable {S : Type u} [TopologicalSpace S]

/-- The topology of the space of a marked hyperbolic surface. -/
instance MarkedSurface.instTopologicalSpace (m : MarkedSurface S) : TopologicalSpace m.carrier :=
  m.topologicalSpace

/-- The space of a marked hyperbolic surface is compact. -/
instance MarkedSurface.instCompactSpace (m : MarkedSurface S) : CompactSpace m.carrier :=
  m.compactSpace

/-- Two closed hyperbolic surfaces `(M, f)` and `(M', f')` marked by `S` are equivalent: there
is an isometry `h : M → M'` of their hyperbolic structures for which `h ∘ f` is homotopic to
`f'`. -/
def MarkedSurface.IsEquivalent (m m' : MarkedSurface S) : Prop :=
  m.hyperbolic.IsMarkedIsometric m.marking m'.hyperbolic m'.marking

/-- The space `S` is a closed connected surface: a closed manifold of dimension 2 which is
connected. -/
def IsClosedConnectedSurface (S : Type*) [TopologicalSpace S] : Prop :=
  TopManifold.IsClosedManifold 2 S ∧ ConnectedSpace S

variable (S) in
/-- **The Teichmüller space** `𝒯_S` of a closed connected surface `S`: the set of the pairs
`(M, f)` of a closed hyperbolic surface `M` and a homotopy equivalence `f : S → M`, the marking,
where `(M, f)` and `(M', f')` are identified when there is an isometry `h : M → M'` for which
`h ∘ f` is homotopic to `f'`.

When `S` is not a closed connected surface the Teichmüller space is empty, whatever closed
hyperbolic surfaces `S` marks; it is also empty when `S` is a closed connected surface which is
homotopy equivalent to no closed hyperbolic surface.

See more: goldman-invariant-functions p.23
See more: goldman-symplectic-nature p.12; goldman-invariant-functions p.23
Convention: `S` is any closed connected surface, where the source takes an orientable one of genus at least 2; the definition is the same for the others, and gives the empty set when `S` is not a closed connected surface. Isometries are homeomorphisms that are isometries of the hyperbolic plane in charts. -/
def TeichmullerSpace : Type (u + 1) :=
  Quot fun m m' : {_m : MarkedSurface S // IsClosedConnectedSurface S} => m.1.IsEquivalent m'.1

/-- The point of the Teichmüller space of the closed connected surface `S` defined by a closed
hyperbolic surface marked by `S`. -/
def TeichmullerSpace.mk (hS : IsClosedConnectedSurface S) (m : MarkedSurface S) :
    TeichmullerSpace S :=
  Quot.mk _ ⟨m, hS⟩

end Hyperbolic
