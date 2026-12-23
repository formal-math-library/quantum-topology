/-
The chart of an ideal triangulation on framed local systems: triangle and edge invariants.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Order.Interval.Finset.Nat

/-!
# Coordinates attached to an ideal triangulation

An ideal triangulation of a punctured surface, with an orientation of each edge, attaches to a
framed local system the vertex functions of the three flags at the corners of each triangle and
the edge functions of the four flags at the corners of the two triangles along each edge.  The
flags are moved into one fibre by parallel transport inside the triangles.

## Main definitions

* `FockGoncharov.ChartIndex F E m`: the index set of the coordinates.
* `FockGoncharov.FramedLocalSystem.IsGivenByMatrices L A B`: matrices representing `L`.
* `FockGoncharov.IsCornerFlag`: the flag of a framing at a corner of a triangle.
* `FockGoncharov.HasCoordinates T σ L x`: `L` is generic for `T` and has coordinates `x`.
* `FockGoncharov.mappedTriangulation`: the image of a triangulation by a homeomorphism.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

/-- The **index set** `I_T` of the chart of a triangulation with faces `F` and edges `E`: for
each triangle the triples `(a, b, c)` of positive integers with sum `m`, and for each edge the
integers `a` with `0 < a < m`.

See more: fock-goncharov-moduli-local-systems p.130
Convention: a triple follows the corners of its triangle, a belongs to the tail of the oriented edge. -/
abbrev ChartIndex (F E : Type*) (m : ℕ) : Type _ :=
  (F × {a // a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0}) ⊕
    (E × Finset.Ioo 0 m)

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*}

/-- The pair `(ℒ, β)` of a framed local system `L`, read in its trivialisation, is **given by
the matrices** `A` and `B`: with the fibres trivialised at every point, the parallel transport
along each path `γ` is described by an element of `PGL_m`, the class of the invertible matrix
`A γ`, and the section `β` at the point `z` near the puncture `p` is the flag spanned successively
by the columns of the invertible matrix `B p z`.

See more: fock-goncharov-moduli-local-systems p.8
See more: fock-goncharov-moduli-local-systems p.190
Convention: trivialisation: the functor's; every framed local system is so given, by matrices unique up to a scalar on each path and an upper triangular change of each frame; the matrices which a chart builds from its coordinates on a graph are one such family, claimed in the theorem and not part of the notion. -/
def FramedLocalSystem.IsGivenByMatrices (L : FramedLocalSystem K m P)
    (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K)
    (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ ⦃a b : ↥((P : Set M)ᶜ)⦄ (γ : Path a b), ∃ u : GL (Fin m) K,
    (u : Matrix (Fin m) (Fin m) K) = A γ ∧
      transport L.localSystem γ = Matrix.ProjGenLinGroup.mk u) ∧
  ∀ p z, ∃ u : GL (Fin m) K,
    (u : Matrix (Fin m) (Fin m) K) = B p z ∧ L.flag p z = (u : Flag K m)

/-- The centre of the ideal triangle. -/
def triangleCentre : idealTriangle :=
  ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩

/-- The **flag at a corner** of a triangle seen from a point: `G` is, in the fibre at the point
`y` of the face `f`, the flag that the framing has at the puncture to which the corner `i` tends,
carried to `y` along a segment of the triangle.

See more: fock-goncharov-moduli-local-systems p.77 -/
def IsCornerFlag (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) (f : F) (i : Fin 3) (y : idealTriangle) (G : Flag K m) : Prop :=
  ∃ p : P, Tendsto (fun z => (T.faceMap f z : M))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : M)) ∧
    ∀ᶠ z in comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)),
      G = transport L.localSystem ((trianglePath z y).map (T.faceC f).continuous) •
        L.flag p (T.faceMap f z)

/-- The framed local system `L` **has coordinates** `x` in the chart of the triangulation `T`
with the orientation `σ` of its edges: the side `σ e` lies on `e` and is read from its start to
its end.  The flags at the corners of every triangle are generic, the coordinate at `(f, a)` is their
vertex function, and the coordinate at `(e, a)` is the edge function of the tail `X` of `e`, the
third corner `Y` of the triangle on the other side of `e`, the head `Z` and the third corner `T`
of the triangle of `σ e`, taken at the midpoint of `e`.

See more: fock-goncharov-moduli-local-systems p.77
See more: fock-goncharov-moduli-local-systems p.134
Convention: the projection to a triangle is read in the coordinates of its generic configurations of three flags, the vertex functions, and the H-invariant of an oriented edge as the m - 1 edge functions, as on pp. 133-134; every edge is interior, as on a surface without boundary; reversing an edge only exchanges a and m - a there. -/
def HasCoordinates (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K) : Prop :=
  (∀ f, ∃ G : Fin 3 → Flag K m, (∀ i, IsCornerFlag T L f i triangleCentre (G i)) ∧
    IsGenericTriple G ∧ ∀ a, x (.inl (f, a)) = vertexCoordinate G a) ∧
  ∀ e, T.side (σ e).1 (σ e).2 = e ∧ ∃ (g : F) (l : Fin 3), T.side g l = e ∧ (g, l) ≠ σ e ∧
    ∃ G : Fin 4 → Flag K m,
      IsCornerFlag T L (σ e).1 (σ e).2 (triangleMid (σ e).2) (G 0) ∧
      IsCornerFlag T L g (l + 2) (triangleMid l) (G 1) ∧
      IsCornerFlag T L (σ e).1 ((σ e).2 + 1) (triangleMid (σ e).2) (G 2) ∧
      IsCornerFlag T L (σ e).1 ((σ e).2 + 2) (triangleMid (σ e).2) (G 3) ∧
      ∀ a, x (.inr (e, a)) = edgeCoordinate G a

/-- The **image of a triangulation** `T` under a homeomorphism `h` of the surface preserving the
punctures: the same faces and sides, with face maps followed by `h`.

See more: fock-goncharov-moduli-local-systems p.77
Convention: the faces and edges keep their names, which gives the bijection of index sets. -/
def mappedTriangulation (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P)
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E :=
  T.congr (FramedLocalSystem.restrictHomeomorph h hP)

end FockGoncharov
