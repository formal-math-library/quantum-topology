/-
The upper polyhedron of a link diagram and the number of its complex product discs.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Medial
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.PrimeDecomposition
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Surface
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.Data.Set.Card

/-!
# The upper polyhedron of a link diagram

The complement of the all-`A` state surface of a connected `A`-adequate diagram is cut along the
regions of the diagram, pushed slightly below the plane, and along non-prime arcs.  This leaves one
ball above the plane and some balls below it.  Each is an ideal polyhedron with a checkerboard
colouring: white faces lie on the regions and shaded faces on the surface, an ideal edge has a white
face on one side and a shaded one on the other, and four ideal edges end at every ideal vertex.

An ideal polyhedron is given by the combinatorial map on its boundary, whose vertices are the ideal
vertices.  It is drawn on the unit ball, where its product discs lie.

## Main definitions

* `FurtherTheory.upperPolyhedron`: the polyhedron above the plane.
* `FurtherTheory.IdealPolyhedron.ProductDisc e`: the essential product discs of a polyhedron drawn
  on the ball.
* `FurtherTheory.IdealPolyhedron.Spans E`: the family `E` of discs spans the interval bundle.
* `FurtherTheory.complexDiscNumber`: the number `‖E_c‖` of a diagram.

## See more

* D. Futer, E. Kalfagianni, J. Purcell, *Guts of surfaces and the colored Jones polynomial*,
  chapters 2, 4 and 5.
-/

namespace FurtherTheory

open Diagram Equiv Equiv.Perm

namespace IdealPolyhedron

open MapSurface TameDisc

variable {Dart IdealVertex IdealEdge WhiteFace ShadedFace : Type*} [Finite Dart]
  (P : CombinatorialMapB Dart IdealVertex IdealEdge (WhiteFace ⊕ ShadedFace))

/-- A **drawing** of an ideal polyhedron carries its boundary onto the unit sphere. -/
abbrev Drawing : Type _ := Surface P ≃ₜ Sphere

variable {P} (e : Drawing P)

/-- The boundary of the polyhedron, drawn on the ball. -/
def draw (b : Surface P) : Ball := ofSphere (e b)

/-- The ideal vertices, as points of the ball. -/
def vertexPoints : Set Ball := Set.range fun d => draw e (corner P d)

/-- The set `U` is a **side** of the disc `D`: one of the parts into which `D` cuts the ball. -/
def IsSide (D U : Set Ball) : Prop := ∃ x ∉ D, connectedComponentIn Dᶜ x = U

/-- An **essential product disc** of an ideal polyhedron: a disc properly embedded in the ball,
whose boundary runs in the shaded faces and meets the ideal vertices twice.  It is essential because
there are white faces on both of its sides, so it is not parallel to a disc in the shaded faces. -/
def ProductDisc : Type :=
  {D : Set Ball // IsTame D ∧ draw e ⁻¹' D ⊆ shadedPart P ∧ (D ∩ vertexPoints e).ncard = 2 ∧
    ∀ U, IsSide D U → (draw e ⁻¹' U ∩ whitePart P).Nonempty}

variable {e}

/-- The discs `D` and `D'` are **disjoint** in the polyhedron, whose ideal vertices lie at
infinity. -/
def AreDisjoint (D D' : ProductDisc e) : Prop :=
  D.1 ∩ D'.1 ⊆ vertexPoints e

/-- The disc `D` **compresses parabolically** to the discs `D₁` and `D₂`.  The compression disc is
an embedded half disc `K`.  It meets `D` in its diameter and the sphere in its half circle, which
passes through one ideal vertex.  Each of `D₁` and `D₂` is made of `K` and one of the two parts into
which the diameter cuts `D`. -/
def Compresses (D D₁ D₂ : ProductDisc e) : Prop :=
  ∃ K : {z : ℂ // ‖z‖ ≤ 1 ∧ 0 ≤ z.im} → Ball, Topology.IsEmbedding K ∧
    (∀ z, K z ∈ D.1 ↔ z.1.im = 0) ∧ (∀ z, ‖(K z).1‖ = 1 ↔ ‖z.1‖ = 1) ∧
      (Set.range K ∩ vertexPoints e).ncard = 1 ∧
        D₁.1 ∪ D₂.1 = D.1 ∪ Set.range K ∧ D₁.1 ∩ D₂.1 = Set.range K

/-- Parabolic compressions, and isotopies that keep the shaded faces, turn the disc `D` into discs
of the family `E`. -/
def CompressesInto (E : Set (ProductDisc e)) (D : ProductDisc e) : Prop :=
  ∀ T ⊇ E,
    (∀ D₁ D₂, Manifold3.IsIsotopicInto (draw e '' shadedPart P) D₁.1 D₂.1 → D₂ ∈ T → D₁ ∈ T) →
      (∀ D' D₁ D₂, Compresses D' D₁ D₂ → D₁ ∈ T → D₂ ∈ T → D' ∈ T) → D ∈ T

/-- The disc `D` **runs** in the shaded face `F`. -/
def RunsIn (D : ProductDisc e) (F : ShadedFace) : Prop :=
  (draw e ⁻¹' D.1 ∩ openFace P (.inr F)).Nonempty

/-- What is left of the polyhedron, whose ideal vertices lie at infinity, after a cut along the
discs of the family `E` that run in both of the shaded faces `F` and `G`. -/
def cut (E : Set (ProductDisc e)) (F G : ShadedFace) : Set Ball :=
  (vertexPoints e ∪ ⋃ D ∈ {D ∈ E | RunsIn D F ∧ RunsIn D G}, D.1)ᶜ

/-- The **free sides** of the piece at the point `x`, after a cut between the shaded faces `F` and
`G`: the boundary of the polyhedron outside these faces, as far as it belongs to the piece. -/
def freeSides (E : Set (ProductDisc e)) (F G : ShadedFace) (x : Ball) : Set (Surface P) :=
  draw e ⁻¹' connectedComponentIn (cut E F G) x \ (openFace P (.inr F) ∪ openFace P (.inr G))

/-- The family `E` of discs **spans** the interval bundle of the polyhedron: a cut along the discs
leaves prisms and solid tori.

Between two shaded faces the bundle is a product with these faces as its ends.  It fills the
polyhedron up to isotopy, and it goes on along the link at the free sides.  So a piece without free
sides is a prism, a piece with a single one closes up to a solid torus, and no other piece may be
left. -/
def Spans (E : Set (ProductDisc e)) : Prop :=
  ∀ F G, F ≠ G → ∀ x ∈ cut E F G, freeSides E F G x = ∅ ∨ IsConnected (freeSides E F G x)

/-- The disc `D` is **simple**: it is the boundary of a neighbourhood of a white bigon, so the bigon
is the only white face on one side of `D`. -/
def IsSimple (D : ProductDisc e) : Prop :=
  ∃ (W : WhiteFace) (U : Set Ball), {d | P.face d = .inl W}.ncard = 2 ∧ IsSide D.1 U ∧
    ∀ W', (draw e ⁻¹' U ∩ openFace P (.inl W')).Nonempty ↔ W' = W

/-- The disc `D` is **semi-simple**: it is not simple, and it compresses parabolically to simple
discs. -/
def IsSemisimple (D : ProductDisc e) : Prop :=
  ¬IsSimple D ∧ CompressesInto {D' | IsSimple D'} D

/-- The disc `D` is **complex**: it is neither simple nor semi-simple. -/
def IsComplex (D : ProductDisc e) : Prop :=
  ¬IsSimple D ∧ ¬IsSemisimple D

variable (e) in
/-- The least number of complex discs in a finite family of disjoint essential product discs that
spans the interval bundle of an ideal polyhedron. -/
noncomputable def numComplexDiscs : ℕ :=
  sInf {n | ∃ E : Set (ProductDisc e), E.Finite ∧ E.Pairwise AreDisjoint ∧ Spans E ∧
    {D ∈ E | IsComplex D}.ncard = n}

end IdealPolyhedron

variable (P : PD)

/-- The other end of the strand that starts at an undercrossing end: follow the link over the
crossings to the next undercrossing. -/
def alongStrand : Perm (UnderEnd P) :=
  firstReturn (P.edgePerm * P.oppPerm) (fun d => P.isOver d = false) * throughCrossing P

/-- From the other end, a strand leads back. -/
theorem alongStrand_alongStrand (d : UnderEnd P) : alongStrand P (alongStrand P d) = d :=
  (firstReturn_throughCrossing_firstReturn P _).trans (throughCrossing_throughCrossing P d)

/-- The two ends of a strand are different. -/
theorem alongStrand_ne (d : UnderEnd P) : alongStrand P d ≠ d := fun h =>
  firstReturn_ne_throughCrossing P _ (h.trans (throughCrossing_throughCrossing P d).symm)

/-- The walk round the white faces of the prime decomposition. -/
noncomputable def whiteFaceWalk : Perm (UnderEnd P) := (existsUnique_isWhiteFaceWalk P).choose

/-- The white faces of the prime decomposition are the only ones without a non-prime arc. -/
theorem IsWhiteFaceWalk.eq {w : Perm (UnderEnd P)} (hw : IsWhiteFaceWalk P w) :
    whiteFaceWalk P = w :=
  ((existsUnique_isWhiteFaceWalk P).choose_spec.2 w hw).symm

/-- The **upper polyhedron** of a link diagram: the ball above the plane in the prime decomposition
of the complement of the all-`A` state surface.  Its ideal vertices are the strands of the link from
one undercrossing to the next.  There is an ideal edge for every undercrossing end `e`: it follows
the white face of `e` from the strand of `e` to the strand of the next undercrossing end.

See more: fkp-guts-surfaces-colored p.26
See more: fkp-guts-surfaces-colored p.27
See more: fkp-guts-surfaces-colored p.30
Convention: the polyhedron is given by the graph on its boundary, seen from above; it is defined for every diagram, the source has it for connected A-adequate ones. -/
noncomputable def upperPolyhedron :
    CombinatorialMapB (UnderEnd P × Bool) (Quotient (SameCycle.setoid (alongStrand P))) (UnderEnd P)
      (Quotient (SameCycle.setoid (whiteFaceWalk P)) ⊕
        Quotient (SameCycle.setoid (alongStrand P * whiteFaceWalk P))) :=
  medialMap (mapOfWalk (whiteFaceWalk P) (alongStrand P) (alongStrand_alongStrand P)
    (alongStrand_ne P))

/-- The number `‖E_c‖` of a link diagram: the least number of complex discs that are needed to span
the interval bundle of the upper polyhedron.  Let the diagram be connected and `A`-adequate with `c`
crossings, and let its reduced state graph have `e'` edges and not be a tree.  Then `c - e' + ‖E_c‖`
is the least number of essential product discs that cut the interval bundles of the cut exterior
into prisms and solid tori (`StatementNotions.StateSurfaceGuts.isLeast_card_spans`).

As in the source, two shaded faces that meet at `n > 0` ideal vertices need `n - 1` disjoint discs.

See more: fkp-guts-surfaces-colored p.79
See more: fkp-guts-surfaces-colored p.77
See more: fkp-guts-surfaces-colored p.72
See more: fkp-guts-surfaces-colored p.53
Convention: any diagram is allowed, with value 0 if no finite disjoint family spans; discs span if they cut the bundle into prisms and solid tori, instead of asking that all essential product discs compress to them up to isotopy, which is the same for disjoint discs of an A-adequate diagram; a piece of the bundle with a single free side counts as a solid torus, to which it closes up along the link; discs are tame, in the unit ball, and ideal vertices are points. -/
noncomputable def complexDiscNumber : ℕ :=
  ⨅ e : IdealPolyhedron.Drawing (upperPolyhedron P), IdealPolyhedron.numComplexDiscs e

end FurtherTheory
