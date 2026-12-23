/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Stellar
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orientation-preserving piecewise linear homeomorphisms in dimension three

An orientation of a finite complex of dimension at most three is given by the set of the positive
orderings of its tetrahedra (`PreAbstractSimplicialComplex.IsOrientation`).  Two oriented complexes
can be compared by moves on the complexes and by maps between their realisations.

## Main definitions

* `ComparisonTheorems.OrientedPL.IsOrientedStellarEquivalent K P L Q`: stellar moves and renamings of the
  vertices lead from the complex `K` with the orientation `P` to `L` with the orientation `Q`.
* `ComparisonTheorems.OrientedPL.IsPLHomeomorphism h`: the map `h` from `|K|` to `|L|` is a piecewise
  linear homeomorphism.
* `ComparisonTheorems.OrientedPL.PreservesOrientation h P Q`: it carries the orientation `P` to `Q`.
-/

noncomputable section

namespace ComparisonTheorems.OrientedPL

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The complex `K` with the orientation `P` and the complex `L` with the orientation `Q` are
*stellar equivalent*: once the vertices of both are renamed injectively by natural numbers, a finite
chain of steps and inverses of steps joins them.  A step renames the vertices injectively, or it
subdivides the complex on a simplex `s` with a new vertex `a`.  It carries the orientation along:
after a subdivision an ordering of a tetrahedron is positive if it was positive before, or if it
arises from a positive ordering of a tetrahedron that contains `s` by putting `a` in the place of a
vertex of `s`.

In the theory of piecewise linear invariants this relation stands for orientation-preserving
piecewise linear homeomorphism (`PreAbstractSimplicialComplex.IsPLInvariant`).

See more: barrett-westbury-pl-invariants p.17
See more: barrett-westbury-pl-invariants p.2
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
Convention: taken for complexes of dimension at most three with an orientation, as the manifolds of the first source are, and every move carries the orientation along; renamings of the vertices count as moves, since manifolds are taken up to isomorphism. -/
def IsOrientedStellarEquivalent (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)) : Prop :=
  PreAbstractSimplicialComplex.IsPLInvariant.OrientedPLHomeomorphic K P L Q

variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- The map `h` from `|K|` to `|L|` is a *piecewise linear homeomorphism*: it is a bijection, and it
is affine on each simplex of some finite linear subdivision of `K`.  These are the maps that
underlie the piecewise linear homeomorphisms `Geometry.SimplicialComplex.PLEquiv`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: only the map itself is asked to be piecewise linear; its inverse is then piecewise linear too. -/
def IsPLHomeomorphism (h : K.realization.space → L.realization.space) : Prop :=
  Function.Bijective h ∧ K.realization.IsPLMap fun x => (h x : W →₀ ℝ)

/-- The tetrahedron with the vertices `v 0, …, v 3` in the standard realisation: the convex hull of
their basis vectors. -/
def tetrahedron (v : Fin 4 → V) : Set (V →₀ ℝ) :=
  convexHull ℝ (Set.range fun i => Finsupp.single (v i) 1)

/-- The map `h` from `|K|` to `|L|` *preserves the orientations* `P` of `K` and `Q` of `L`, which
are given by the positive orderings of the tetrahedra.

Some finite linear subdivision `T` of `K` is so fine that `h` takes each of its simplices affinely
into a simplex of `L`.  Let a 3-simplex `s` of `T` lie in the tetrahedron of `v ∈ P`, with its image
in the tetrahedron of `w ∈ Q`.  Then the affine map `a` with which `h` agrees on `s` has a positive
determinant in the barycentric coordinates of the two tetrahedra, in the orders `v` and `w`.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Lurie, Piecewise Linear Topology, Lecture 2, Definition 6)
Convention: stated for every map that is affine on a fine subdivision, and used for piecewise linear homeomorphisms; for these one fine subdivision gives the same answer as every other. -/
def PreservesOrientation (h : K.realization.space → L.realization.space) (P : Set (Fin 4 → V))
    (Q : Set (Fin 4 → W)) : Prop :=
  ∃ (T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)) (hT : T.space = K.realization.space),
    T.faces.Finite ∧ T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT) ∧
    T.IsSimplexwiseLinear L.realization (h ∘ Equiv.setCongr hT) ∧
    ∀ s ∈ T.faces, s.card = 4 → ∀ v ∈ P, ∀ w ∈ Q, ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      (∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
        (x : V →₀ ℝ) ∈ tetrahedron v ∧ (h x : W →₀ ℝ) = a x ∧ a x ∈ tetrahedron w) →
      0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det

end ComparisonTheorems.OrientedPL

end
