import Canon.Jacobi.StackDiagram
import Canon.Jacobi.Stack
import Canon.Jacobi.StrandAlgebra
import Canon.Jacobi.UnionAt.Sanity
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.StrandChords

/-!
# Tests for the product of Jacobi diagrams on lines

The product of two diagrams has the vertices, the legs and the edges of both, and on every line
the legs of the first, in their order, are followed by the legs of the second, in their order. On
one line the strut times the tripod has the two ends of the strut first and then the three legs
of the tripod. Degrees and numbers of legs add. The product is associative and the empty diagram
is a unit, both up to the bijections of vertices and legs that identify diagrams; diagrams with
no line in common commute, but on three lines the chords `0 — 1` and `1 — 2` do not, and the
difference of their two products is a tripod in the space of diagrams. The class of a product
depends only on the classes of the factors: on `n` lines the classes of the products are the
products of the algebra of diagrams on `n` lines. On one line, when 2 is invertible in the ground
ring, the class of a product does not depend on the order of the factors.
-/

namespace Jacobi

namespace StackDiagramTest

open SmallDiagram TangleDiagram TangleSpace

/-- On every site the legs of the product are the legs of the first diagram, in their order,
followed by the legs of the second, in their order. -/
theorem stack_legs {S : Type} (D E : TangleDiagram S) (s : S) :
    (D.stack E).legs s = (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr :=
  rfl

/-- On one line the strut times the tripod has five legs: the two ends of the strut come first,
then the three legs of the tripod in their order. -/
theorem stack_strut_tripod_legs :
    (strut.stack tripod).legs ()
      = ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2] : List (Fin 2 ⊕ Fin 3)) :=
  rfl

/-- The tripod times the strut has the three legs of the tripod first. -/
theorem stack_tripod_strut_legs :
    (tripod.stack strut).legs ()
      = ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1] : List (Fin 3 ⊕ Fin 2)) :=
  rfl

/-- The lists of legs of the two ways of bracketing a product of three diagrams agree under the
bijection that rebrackets the disjoint union of the three sets of legs. -/
theorem stack_stack_legs {S : Type} (D E F : TangleDiagram S) (s : S) :
    ((D.stack E).stack F).legs s
      = ((D.stack (E.stack F)).legs s).map (Equiv.sumAssoc D.L E.L F.L).symm := by
  change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map Sum.inl ++ (F.legs s).map Sum.inr
    = ((D.legs s).map Sum.inl ++ (((E.legs s).map Sum.inl ++ (F.legs s).map Sum.inr).map
      Sum.inr)).map (Equiv.sumAssoc D.L E.L F.L).symm
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

section shape

variable {S : Type} (D E F : TangleDiagram S)

/-- Every edge of the first diagram is an edge of the product. -/
theorem stack_pair_left (x : HalfEdge D.V D.L) :
    (D.stack E).graph.pair (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl x))
      = Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl (D.graph.pair x)) :=
  stack_pair_inl D E x

/-- Every edge of the second diagram is an edge of the product. -/
theorem stack_pair_right (y : HalfEdge E.V E.L) :
    (D.stack E).graph.pair (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr y))
      = Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair y)) :=
  stack_pair_inr D E y

/-- Degrees add. -/
theorem stack_degree : (D.stack E).degree = D.degree + E.degree :=
  degree_stack D E

/-- The numbers of legs on a site add. -/
theorem stack_numLegs (s : S) : (D.stack E).numLegs s = D.numLegs s + E.numLegs s := by
  change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

variable (κ : S → SiteKind)

/-- The product is associative up to identification of diagrams. -/
theorem stack_assoc_iso : Iso κ ((D.stack E).stack F) (D.stack (E.stack F)) :=
  iso_stack_assoc D E F

/-- The empty diagram is a left unit up to identification of diagrams. -/
theorem empty_stack_iso : Iso κ ((empty S).stack E) E :=
  iso_empty_stack E

/-- The empty diagram is a right unit up to identification of diagrams. -/
theorem stack_empty_iso : Iso κ (E.stack (empty S)) E :=
  iso_stack_empty E

/-- Two diagrams that have no site in common commute up to identification of diagrams. -/
theorem stack_comm_iso_of_disjoint (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    Iso κ (D.stack E) (E.stack D) :=
  iso_stack_comm_of_disjoint D E h

end shape

/-- On three lines the two products of the chords `0 — 1` and `1 — 2` are different diagrams:
no bijections of their vertices and legs identify them. -/
theorem not_iso_stack_chord_chord :
    ¬ Iso (fun _ : Fin 3 => SiteKind.interval)
      ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
      ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)) :=
  fun h => of_stack_chord01_chord12_ne ℚ (of_iso h).symm

/-- On three lines, in the space of diagrams, the difference of the two products of the chords
`0 — 1` and `1 — 2` is the tripod whose vertex sees the lines `1`, `2`, `0` in its cyclic order. -/
theorem of_stack_chord_sub_of_stack_chord_eq :
    of ℚ (fun _ : Fin 3 => SiteKind.interval) ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
      - of ℚ (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1))
      = of ℚ (fun _ : Fin 3 => SiteKind.interval) (strandTripod (1 : Fin 3) 2 0) :=
  of_stack_chord_sub_of_stack_chord ℚ

section classes

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

include hκ in
/-- On lines and free colours the class of a product depends only on the classes of the
factors. -/
theorem of_stack_congr {D D' E E' : TangleDiagram S} (h : of k κ D = of k κ D')
    (h' : of k κ E = of k κ E') : of k κ (D.stack E) = of k κ (D'.stack E') := by
  rw [← stack_of_of k κ hκ, ← stack_of_of k κ hκ, h, h']

/-- The bilinear stacking product of the space of diagrams takes the classes of two diagrams to
the class of their product. -/
theorem stack_of_of_eq (D E : TangleDiagram S) :
    TangleSpace.stack k κ hκ (of k κ D) (of k κ E) = of k κ (D.stack E) :=
  stack_of_of k κ hκ D E

/-- On `n` lines the product of the classes of two diagrams in the algebra of diagrams on the
lines is the class of the product of the diagrams. -/
theorem of_mul_of_eq (n : ℕ) (D E : TangleDiagram (Fin n)) :
    of k (fun _ : Fin n => SiteKind.interval) D * of k (fun _ : Fin n => SiteKind.interval) E
      = of k (fun _ : Fin n => SiteKind.interval) (D.stack E) :=
  stack_of_of k _ _ D E

/-- On one line, when 2 is invertible, the class of a product does not depend on the order of
the factors, although the two products are different diagrams: the algebra of diagrams on one
line is commutative. -/
theorem of_stack_comm_line [Invertible (2 : k)] (D E : TangleDiagram Unit) :
    of k (fun _ : Unit => SiteKind.interval) (D.stack E)
      = of k (fun _ : Unit => SiteKind.interval) (E.stack D) := by
  have h : ∀ A B : TangleDiagram Unit, of k (fun _ : Unit => SiteKind.interval) (A.stack B)
      = of k (fun _ : Unit => SiteKind.interval) (unionAt () A B) := fun A B =>
    of_iso (Iso.of_same rfl (fun t => by cases t; rfl) _ _ _ _ _ _ _ _)
  rw [h, h]
  exact UnionAtTest.of_unionAt_comm k _ E D

end classes

end StackDiagramTest

end Jacobi
