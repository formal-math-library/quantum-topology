/-
The canonical correspondence between combinatorial and smooth Euler structures (Turaev).
-/
import Canon.EulerStructure.Combinatorial
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.EulerStructure.Smooth
import Canon.Triangulation.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Combinatorial and smooth Euler structures of a triangulated manifold

Let `M` be a compact manifold, possibly with boundary, with a `C¹` triangulation `T`, and regard
the triangulation as a CW structure on `M`: the closed cells are the closed simplices.  Turaev's
canonical correspondence relates the combinatorial Euler structures of this CW structure to the
smooth Euler structures of `M`; it is a bijection when the dimension of `M` is at least two.  It
is built from the singular vector field of the triangulation, which vanishes exactly at the
barycentres of the simplices and flows from the barycentre of each simplex towards the
barycentres of the simplices containing it: an Euler chain whose points are the barycentres is
enclosed in balls, one in each component of `M`, and the singular field is deformed outside the
balls, and replaced inside them, so as to have no zeros and to point outwards on the boundary.

## Main definitions

* `TriangulationB.IsOfClass I r T`: the triangulation `T` of the manifold `M` with model `I` is
  of class `C^r`: its homeomorphism, restricted to every closed simplex, is a `C^r` map of
  maximal rank, so every simplex is differentiably embedded in `M`, with corners along its
  faces.  The class `∞` gives the smooth triangulations, the class `1` the `C¹`-triangulations.
* `TriangulationB.barycentreField`: the vector field on `Fin n → ℝ` whose restriction to the
  standard simplex is tangent to every face and vanishes exactly at the barycentres of the faces.
* `TriangulationB.IsCanonicalFieldOn I T u A`: on the set `A`, the vector field `u` on `M` is
  the image of this field under the triangulation.
* `SmoothEulerStructure.IsCanonical I T e' e`: the combinatorial Euler structure `e'` and the
  smooth Euler structure `e` correspond to each other.
* `SmoothEulerStructure.IsMaximalAbelianTorsion I e ω q`: the element `q` is the maximal abelian
  torsion `τ(M, e, ω)` of the smooth Euler structure `e`, computed in the `C¹` triangulations.

The correspondence is stated as a relation.  By Turaev's theorem it is the graph of a bijection when
the dimension is at least two: `SmoothEulerStructure.exists_equiv_isCanonical_iff_of_boundary`. The
source identifies the two sets in that range of dimensions only; the same relation in dimension one
is the default outside it, and there it is no bijection: on a circle the nonsingular vector fields
have two homotopy classes, and the combinatorial Euler structures form a `ℤ`-torsor.

## Implementation notes

The realisation of the complex lies in `Fin n → ℝ`, and a closed face is a convex subset of it of
lower dimension.  Differentiability on a closed face is Mathlib's differentiability within a set
(`ContMDiffOn`, `HasMFDerivWithinAt`) for a function defined on all of `Fin n → ℝ`; only the values
of the function on the face matter.  A derivative within the face is determined on the direction
space of the face, the vectors with coordinates of sum zero that vanish outside the face.
-/

universe u

open scoped Manifold
open AbstractSimplicialComplex

namespace TriangulationB

/-- The vector field on `ι → ℝ` with components `y i * (∑ j, y j ^ 2 - y i)`.  On the standard
simplex it is tangent to every face: its components have sum zero there, and a component
vanishes where the coordinate does.  Its zeros on the simplex are the barycentres of the faces,
and along it the function `∑ j, y j ^ 2` decreases: the barycentre of a face attracts inside
the face and repels in the directions of the larger faces. -/
def barycentreField {ι : Type*} [Fintype ι] (y : ι → ℝ) : ι → ℝ :=
  fun i => y i * (∑ j, y j ^ 2 - y i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The triangulation `T` of the manifold `M` is of class `C^r`, for a class `r ≥ 1`: for every
simplex `s` of `T`, the homeomorphism of `T` restricted to the closed simplex `s` is of class
`C^r` and its differential is injective at every point of the closed simplex.  For `r = ∞`
these are the smooth triangulations of Munkres, whose restriction to every closed simplex extends
to a smooth map near every point and whose differential is injective on the star of every point:
`TriangulationB.isOfClass_infty_iff_exists_extension`, for manifolds with or without boundary.  For
`r = 1` they are the `C¹`-triangulations.

In detail, `1 ≤ r` and there is a function `g` on `Fin n → ℝ` which agrees on the closed face
spanned by `s` with the homeomorphism of `T`, which is of class `C^r` on this closed face, and
such that every derivative `L` of `g` within the closed face, at any of its points, is injective
on the direction space of the face: a vector `v` vanishing outside `s`, with coordinates of sum
zero and with `L v = 0`, is zero.  The manifold `M` is of class `C^r` for the model `I`, and it
may have boundary.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
Convention: the class r ≥ 1 is a parameter: r = ∞ gives the smooth triangulations of the passage (Munkres' Definition 8.3), r = 1 the C¹-triangulations of Turaev; differentiability on a closed simplex is differentiability within this convex set, one-sided along its faces. -/
def IsOfClass (r : WithTop ℕ∞) [IsManifold I r M] (T : TriangulationB M) : Prop :=
  1 ≤ r ∧ ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → M,
    (∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
    ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I r g (closedFace s) ∧
    ∀ y ∈ closedFace s, ∀ L,
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) y L →
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0

/-- The point `x` of the triangulated space is the barycentre of the simplex with vertex set
`s`: the image of the point of the realisation with coordinates `1 / card s` on `s` and `0`
elsewhere. -/
def IsBarycentre (T : TriangulationB M) (s : Finset (Fin T.numVertices)) (x : M) : Prop :=
  ∃ y : T.complex.stdRealization,
    (∀ i, (y : Fin T.numVertices → ℝ) i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∧
      T.toHomeomorph y = x

/-- On the set `A`, the vector field `u` on `M` is the singular vector field of the
triangulation `T`: at the image of a point `y` of a closed simplex, `u` is the image of the
vector `barycentreField y`, which is tangent to the simplex, under the differential of the
homeomorphism of `T` restricted to this closed simplex.

The differential is taken as in `TriangulationB.IsOfClass`: for every function `g` on `Fin n → ℝ`
agreeing with the homeomorphism of `T` on the closed face spanned by a simplex `s`, and every
derivative `L` of `g` within this face at `y`, the value of `u` is `L (barycentreField y)`. -/
def IsCanonicalFieldOn [IsManifold I 1 M] (T : TriangulationB M)
    (u : ∀ x : M, TangentSpace I x) (A : Set M) : Prop :=
  ∀ s ∈ T.complex.faces, ∀ g : (Fin T.numVertices → ℝ) → M,
    (∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) →
    ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
      T.toHomeomorph y ∈ A →
      ∀ L, HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) y L →
        u (T.toHomeomorph y) = L (barycentreField (y : Fin T.numVertices → ℝ))

end TriangulationB

namespace SmoothEulerStructure

open Topology Topology.CWComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The combinatorial Euler structure `e'` and the smooth Euler structure `e` of the compact
manifold `M`, which may have boundary and several components, correspond under the canonical
correspondence of Turaev, for the `C¹` triangulation `T` of `M` and the CW structure of `M` whose
closed cells are the closed simplices of `T`.  By Turaev's theorem, proved for every such `T` in
every dimension from two on, with or without boundary, the relation is the graph of a bijection:
`SmoothEulerStructure.exists_equiv_isCanonical_iff_of_boundary`.  For a linear subdivision the two
bijections identify the Euler structures of both triangulations as the subdivision does:
`SmoothEulerStructure.exists_equiv_isSubdivisionImage_iff`.  On a connected three-manifold the
bijection carries the action of `H₁(M)` to translation:
`SmoothEulerStructure.exists_equiv_isTranslate_iff`.

Convention: a relation between the Euler structures of one triangulation and the smooth ones; below dimension two, outside the usual domain, the same relation, no bijection; the singular field is `barycentreField`. 

The conditions are:

* `T` is of class `C¹`, every closed `n`-cell is the closed simplex of a simplex of `T` with
  `n + 1` vertices, and every such simplex is a closed `n`-cell;
* `e'` is the class of an Euler chain `ξ` whose point in each cell is its barycentre;
* `ξ` is the image of a singular chain of a set `B` which meets each component of `M` in the
  interior of an embedded closed ball `φ`; the ball may touch the boundary of `M`;
* `e` is the class of a relative vector field `u` which, outside `B`, is nowhere opposite to the
  singular field `v` of the triangulation (`TriangulationB.IsCanonicalFieldOn`), so that the
  segments from `v x` to `u x` deform `v` into `u` there without zeros.

The zeros of `v` are the barycentres, which lie in `B`.  On the boundary of `M` the field `v` is
tangent and `u` points outwards, so they cannot agree outside `B`; on a closed connected manifold
the fields `u` that agree with `v` outside `B` give the same relation.

See more: turaev-surgery-formula-torsions-sw p.15
Original citation: Turaev, Euler structures, nonsingular vector fields, and torsions of Reidemeister type.
See more: Nicolaescu, Notes on the Reidemeister Torsion, §3.1; Salamon, Spin Geometry and Seiberg-Witten
Invariants (after Turaev, 1989) -/
def IsCanonical (T : TriangulationB M)
    [cw : CWComplex (Set.univ : Set M)] [fin : CWComplex.Finite (Set.univ : Set M)]
    (e' : EulerStructure M) (e : SmoothEulerStructure I M) : Prop :=
  T.IsOfClass I 1 ∧
  (∀ n (i : cell (Set.univ : Set M) n), ∃ s ∈ T.complex.faces,
    s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
  (∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (Set.univ : Set M) n),
    s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
  ∃ ξ : EulerChain M, EulerStructure.mk ξ = e' ∧
    (∀ (c : Σ n, cell (Set.univ : Set M) n) (s : Finset (Fin T.numVertices)),
      s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (ξ.point c)) ∧
    ∃ B : Set M,
      (∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
        B ∩ connectedComponent x = interior (Set.range φ)) ∧
      (∃ ζ : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥B)).X 1,
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, M)))).f 1).hom ζ = ξ.chain) ∧
      ∃ (u v : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u),
        SmoothEulerStructure.mk u hu = e ∧ T.IsCanonicalFieldOn I v Bᶜ ∧
          ∀ x ∉ B, ¬ SameRay ℝ (u x) (-v x)

/-- The element `q` of the ring of fractions `Q(H)` of the group ring `ℤ[H]`, `H = H₁(M)`, is
the torsion `τ(M, e, ω)` of the smooth Euler structure `e` and the homology orientation `ω` of
the connected compact manifold `M`, possibly with boundary; for a closed 3-manifold, it is the
torsion whose coefficients Turaev compares with the Seiberg–Witten invariants.  On a closed
connected oriented 3-manifold with any `C¹` triangulation `T`, the Euler structures of `T`
correspond to the smooth ones by a bijection, and the torsion of `M` with `e` is that of the finite
complex `T` with the Euler structure of `e`:
`SmoothEulerStructure.exists_equiv_isMaximalAbelianTorsion_iff`.  There each `e` has exactly one
torsion (`SmoothEulerStructure.existsUnique_isMaximalAbelianTorsion`).

Convention: the source defines τ(X, e, ω) for a finite connected CW space X and e in Eul(X) (7.2), and writes τ(M, e, ω) for a class e of vector fields (12.1), as vect(M) = Eul(M) = Eul(X) for C¹ triangulations X of M (4.1); so here X is M with the cells of such a triangulation, and q the common value over all of them; it is a relation holding of at most one q, and of none if M has no C¹ triangulation or is not connected; any dimension, no orientation chosen, boundary allowed, where the source compares it with the Seiberg–Witten invariants of closed 3-manifolds.

It is the maximal abelian torsion `τ(X, e', ω)` of a finite CW complex `X`
(`Topology.CWComplex.IsMaximalAbelianTorsion`): a `C¹` triangulation `T` of `M`, whose closed
cells are the closed simplices of `T`, with the combinatorial Euler structure `e'` of `X` that
corresponds to `e` (`SmoothEulerStructure.IsCanonical`).  The source identifies the Euler
structures of all these complexes `X` with one another and with the smooth ones, so each of them
gives the torsion.  The element `q` is the torsion when some such `T`, `X` and `e'` have the
torsion `q`, and all of them have it; so `q` is the common value of these torsions, when there
is one.

See more: turaev-surgery-formula-torsions-sw p.40
See more: turaev-surgery-formula-torsions-sw p.15
See more: turaev-surgery-formula-torsions-sw p.25 -/
def IsMaximalAbelianTorsion [T2Space M]
    (e : SmoothEulerStructure I M) (ω : AlgebraicTopology.HomologyOrientation M)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))) : Prop :=
  (∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
    (_ : CWComplex.Finite (Set.univ : Set M)) (e' : EulerStructure M),
    IsCanonical I T e' e ∧ Topology.CWComplex.IsMaximalAbelianTorsion e' ω q) ∧
  ∀ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
    (_ : CWComplex.Finite (Set.univ : Set M)) (e' : EulerStructure M),
    IsCanonical I T e' e → Topology.CWComplex.IsMaximalAbelianTorsion e' ω q

end SmoothEulerStructure
