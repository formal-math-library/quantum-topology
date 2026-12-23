import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.Triangulation.Simplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Oriented singular combinatorial manifolds, bistellar and piecewise linear equivalence

The state sum of Douglas and Reutter lives on oriented singular combinatorial 4-manifolds with
ordered vertices.  A finite complex with ordered vertices is here a complex on `Fin n`, read
with the increasing order; it triangulates its own realisation, and an orientation is a sign on
each 4-simplex, comparing that order with the orientation, such that the signed sum is a cycle
(`TriangulationB.Orientation`).

## Main definitions

* `PreAbstractSimplicialComplex.IsSingularCombinatorialManifold`: singular combinatorial
  manifolds, the finite complexes whose vertex links are combinatorial manifolds of one
  dimension less.
* `AbstractSimplicialComplex.stdTriangulation`: a complex on `Fin n` as a triangulation of its
  realisation.
* `TriangulationB.IsOrientedBistellarEquivalent`: finitely many bistellar moves that
  carry the orientation over, and orientation-preserving simplicial isomorphisms.
* `TriangulationB.IsOrientedPLHomeomorphic`: an orientation-preserving piecewise
  linear homeomorphism between the realisations.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- `K` is a *singular combinatorial `n`-manifold*: it has finitely many faces and the link of
each of its vertices, realised on the basis vectors, is a combinatorial `(n - 1)`-manifold
(`Geometry.SimplicialComplex.IsCombinatorialManifold`).  The links need not be spheres, and they
are closed, as combinatorial manifolds are.  For `n = 0` the links have no faces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: as in the source's definition nothing asks a link to be non-empty or connected, so an isolated vertex is allowed and two manifolds may share a vertex. -/
def IsSingularCombinatorialManifold (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  K.faces.Finite ∧ ∀ v ∈ K.vertices, match n with
    | 0 => (K.link {v}).faces = ∅
    | m + 1 => (K.link {v}).realization.IsCombinatorialManifold m

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {n m : ℕ}

/-- A complex on the vertices `0, …, n - 1` as a triangulation of its standard realisation, by
the identity. -/
noncomputable abbrev stdTriangulation (K : AbstractSimplicialComplex (Fin n)) :
    TriangulationB K.stdRealization :=
  TriangulationB.ofHomeomorph K (Homeomorph.refl _)

/-- The orientations `o` of `K` and `o'` of `L` agree when the vertices are renamed by `φ` and
`ψ`: a 4-simplex `s` of `K` and a 4-simplex `t` of `L` with the same new vertices have the same
orientation.  If the `i`-th vertex of `t` is renamed like the `π i`-th vertex of `s`, this says
that the sign of `t` is the sign of `π` times that of `s`. -/
def AgreeUnderRenaming {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} (φ : Fin n ↪ ℕ) (ψ : Fin m ↪ ℕ)
    (o : K.stdTriangulation.Orientation 4) (o' : L.stdTriangulation.Orientation 4) : Prop :=
  ∀ (s : K.stdTriangulation.Simplex 4) (t : L.stdTriangulation.Simplex 4)
    (π : Equiv.Perm (Fin 5)), (∀ i, ψ (t.vertex i) = φ (s.vertex (π i))) →
      o'.sign t = Equiv.Perm.sign π * o.sign s

/-- One step of oriented bistellar equivalence from `(K, o)` to `(L, o')`: after renaming the
vertices inside `ℕ` the complexes are equal or differ by one bistellar move of dimension `4`, and
the orientations agree on the 4-simplices that both have in common. -/
def IsOrientedBistellarStep
    (x y : Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      K.stdTriangulation.Orientation 4) : Prop :=
  ∃ (φ : Fin x.1 ↪ ℕ) (ψ : Fin y.1 ↪ ℕ),
    (x.2.1.toPreAbstractSimplicialComplex.map φ = y.2.1.toPreAbstractSimplicialComplex.map ψ ∨
      (x.2.1.toPreAbstractSimplicialComplex.map φ).IsBistellarMoveOfDim 4
        (y.2.1.toPreAbstractSimplicialComplex.map ψ)) ∧
    AgreeUnderRenaming φ ψ x.2.2 y.2.2

open Geometry.SimplicialComplex in
/-- The piecewise linear homeomorphism `e` of the standard realisations carries the orientation
`o` of `K` to the orientation `o'` of `L`.  Let five points `p i` lie in a 4-simplex `s` of `K`,
with images in a 4-simplex `t` of `L`, such that `e` is affine on their convex hull.  Then the
ordered tuple of the points and that of their images are not oppositely oriented: the sign of
`s` times the determinant of the barycentric coordinates of the points in `s`, and the sign of
`t` times that of the images in `t`, have non-negative product. -/
def IsOrientationPreservingPL {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)}
    (e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization)
    (o : K.stdTriangulation.Orientation 4) (o' : L.stdTriangulation.Orientation 4) : Prop :=
  ∀ (s : K.stdTriangulation.Simplex 4) (t : L.stdTriangulation.Simplex 4)
    (p : Fin 5 → K.toPreAbstractSimplicialComplex.realization.space),
    (∀ i, ∀ v ∉ s.1, (p i : Fin n →₀ ℝ) v = 0) →
    (∀ i, ∀ v ∉ t.1, (e.toEquiv (p i) : Fin m →₀ ℝ) v = 0) →
    (∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
        (x : Fin n →₀ ℝ) = ∑ i, w i • (p i : Fin n →₀ ℝ) →
          (e.toEquiv x : Fin m →₀ ℝ) = ∑ i, w i • (e.toEquiv (p i) : Fin m →₀ ℝ)) →
      0 ≤ ((o.sign s : ℤ) : ℝ) *
          (Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j)).det *
        (((o'.sign t : ℤ) : ℝ) *
          (Matrix.of fun i j => (e.toEquiv (p i) : Fin m →₀ ℝ) (t.vertex j)).det)

end AbstractSimplicialComplex

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
  {T' : TriangulationB Y}

/-- An orientation of `T`, read as one of the complex of `T` on its standard realisation. -/
noncomputable abbrev Orientation.onComplex {d : ℕ} (o : T.Orientation d) :
    T.complex.stdTriangulation.Orientation d :=
  ⟨o.sign, o.boundary_eq_zero⟩

/-- The oriented triangulations `(T, o)` and `(T', o')` of dimension four, with ordered vertices,
are *bistellar equivalent*: a finite series of bistellar moves and simplicial isomorphisms, through
oriented complexes, leads from the first to the second.  A bistellar move replaces a part that
is a copy of a ball in the boundary of the 5-simplex by the complementary ball
(`PreAbstractSimplicialComplex.IsBistellarMoveOfDim`), and the orientations before and after it
agree on every 4-simplex outside that part.  A simplicial isomorphism preserves the orientation;
it may change the order of the vertices, and then the signs change by the signs of the induced
permutations.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: douglas-reutter-fusion-2-categories-4-manifolds p.84
Convention: the relation on oriented complexes, orientation carried over each move; vertices ordered by number, renamed inside ℕ; moves taken up to orientation-preserving simplicial isomorphism, as the source glues in copies; used on singular combinatorial 4-manifolds, where it is symmetric. -/
def IsOrientedBistellarEquivalent (o : T.Orientation 4) (o' : T'.Orientation 4) : Prop :=
  Relation.ReflTransGen AbstractSimplicialComplex.IsOrientedBistellarStep
    ⟨_, T.complex, o.onComplex⟩ ⟨_, T'.complex, o'.onComplex⟩

open Geometry.SimplicialComplex in
/-- The oriented triangulations `(T, o)` and `(T', o')` of dimension four are
*orientation-preservingly piecewise linearly homeomorphic*: a piecewise linear homeomorphism of
the standard realisations of their complexes carries the first orientation to the second.
Whether it does is read off wherever it is affine from a 4-simplex of `T` into one of `T'`, by
comparing the signs of the two simplices with the sign of the determinant of the map.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.8
Convention: this is piecewise linear homeomorphism of oriented complexes; preserving orientation is tested on the pieces where the map is affine from one 4-simplex into another, which fill both realisations up to lower dimension; a degenerate tuple imposes no condition. -/
def IsOrientedPLHomeomorphic (o : T.Orientation 4) (o' : T'.Orientation 4) : Prop :=
  ∃ e : PLEquiv T.complex.toPreAbstractSimplicialComplex.realization
      T'.complex.toPreAbstractSimplicialComplex.realization,
    AbstractSimplicialComplex.IsOrientationPreservingPL e o.onComplex o'.onComplex

end TriangulationB
