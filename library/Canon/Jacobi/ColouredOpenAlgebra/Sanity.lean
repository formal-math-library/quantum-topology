import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra

/-!
# Tests for the algebra of coloured open Jacobi diagrams

The algebra `Jacobi.colouredOpenAlgebra` is checked against its description: its diagrams have a
univalent vertex in every component and one colour at every univalent vertex; the classes of the
diagrams span it and are subject to the identification of diagrams by colour-preserving
bijections and to the relations AS and IHX only; the product is the disjoint union, it is
commutative and its unit is the empty diagram. The struts and the tripods give diagrams whose
classes are told apart by their colours. Without colours the algebra consists of the scalars,
and for one colour it is the algebra `B` of open Jacobi diagrams.
-/

noncomputable section

namespace Jacobi

namespace ColouredOpenAlgebraSanity

open TangleSpace TangleDiagram SmallDiagram
open colouredOpenAlgebra (cls)

variable (k : Type*) [CommRing k] (p : ℕ)

/-! ### The diagrams -/

/-- Every univalent vertex of a `p`-coloured diagram carries exactly one of the `p` colours. -/
theorem existsUnique_colour (D : TangleDiagram (Colour p)) (l : D.L) :
    ∃! s : Colour p, l ∈ D.legs s := by
  obtain ⟨s, hs⟩ := D.legs_cover l
  refine ⟨s, hs, fun t ht => ?_⟩
  by_contra hts
  exact D.legs_disjoint t s hts ht hs

/-- Every trivalent vertex of a `p`-coloured diagram is joined to a univalent vertex by a chain
of edges: every connected component has a univalent vertex. -/
theorem exists_linked_leg (D : TangleDiagram (Colour p)) (v : D.V) :
    ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l) :=
  D.linked_leg v

/-- A `p`-coloured diagram without univalent vertices is empty: a trivalent graph without
univalent vertices, such as the theta graph, is not a coloured diagram. -/
theorem isEmpty_of_isEmpty_legs (D : TangleDiagram (Colour p)) [IsEmpty D.L] : IsEmpty D.V :=
  ⟨fun v => isEmptyElim (D.linked_leg v).choose⟩

/-! ### The classes of the diagrams and the relations -/

/-- The class `cls k p D` of a `p`-coloured diagram `D` in `B(p)` is its class in the space of
diagrams on the `p` colours. -/
theorem cls_eq_of (D : TangleDiagram (Colour p)) : cls k p D = of k (colourKinds p) D :=
  rfl

/-- The classes of the `p`-coloured diagrams span `B(p)`. -/
theorem span_range_cls_eq_top : Submodule.span k (Set.range (cls k p)) = ⊤ :=
  span_range_of

/-- Two `p`-coloured diagrams have the same class when bijections of their trivalent and of
their univalent vertices carry the edges and the cyclic orders of the first to those of the
second and preserve the colours. -/
theorem cls_eq_of_equiv {D E : TangleDiagram (Colour p)} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hcol : ∀ (s : Colour p) (l : D.L), g l ∈ E.legs s ↔ l ∈ D.legs s) :
    cls k p E = cls k p D :=
  of_iso (colouredOpenAlgebra.iso_of_equiv f g hpair hcol)

/-- AS: reversing the cyclic order at one trivalent vertex changes the sign of the class. -/
theorem cls_swapSlots_eq_neg (D : TangleDiagram (Colour p)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : cls k p (D.swapSlots v i j) = - cls k p D :=
  of_swapSlots D v hij

/-- Only the cyclic order at a trivalent vertex matters: a cyclic rotation of its three
half-edges does not change the class. -/
theorem cls_swapSlots_swapSlots (D : TangleDiagram (Colour p)) (v : D.V) :
    cls k p ((D.swapSlots v 0 1).swapSlots v 1 2) = cls k p D := by
  have h1 := of_swapSlots (k := k) (κ := colourKinds p) D v (i := 0) (j := 1) (by decide)
  have h2 := of_swapSlots (k := k) (κ := colourKinds p) (D.swapSlots v 0 1) v (i := 1) (j := 2)
    (by decide)
  exact h2.trans (by rw [h1, neg_neg, cls_eq_of])

/-- IHX: for an edge that joins two trivalent vertices `v` and `w`, the class of the diagram is
the sum of the classes of the two diagrams in which the last edge at `v` is exchanged with one
of the two other edges at `w`. -/
theorem cls_eq_ihx (D : TangleDiagram (Colour p)) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    cls k p D = cls k p (D.ihxSwap v w 1 hD (by decide)) +
      cls k p (D.ihxSwap v w 2 hD (by decide)) :=
  of_ihx D hD hvw

/-- IHX with the signs of the source, `I = H - X`: the diagram is the picture `I`, the diagram
in which the last edges at `v` and at `w` are exchanged is the picture `H`, and the picture `X`,
drawn in the plane with a crossing, is the diagram in which the last edge at `v` is exchanged
with the middle edge at `w`, with the cyclic order at `v` reversed. -/
theorem cls_eq_ihx_sub (D : TangleDiagram (Colour p)) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    cls k p D = cls k p (D.ihxSwap v w 2 hD (by decide)) -
      cls k p ((D.ihxSwap v w 1 hD (by decide)).swapSlots v 1 2) := by
  have h1 := of_swapSlots (k := k) (κ := colourKinds p) (D.ihxSwap v w 1 hD (by decide)) v
    (i := 1) (j := 2) (by decide)
  have h2 := of_ihx (k := k) (κ := colourKinds p) D hD hvw
  exact h2.trans (by rw [cls_eq_of, cls_eq_of, h1, sub_neg_eq_add, add_comm])

/-- There is no further relation: a function on `p`-coloured diagrams that takes the same value
on identified diagrams and respects AS and IHX extends to exactly one linear map on `B(p)`. -/
theorem existsUnique_linearMap_of_relations {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleDiagram (Colour p) → M)
    (hiso : ∀ D E, TangleDiagram.Iso (colourKinds p) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (Colour p)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : TangleDiagram (Colour p)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide))) :
    ∃! F : colouredOpenAlgebra k p →ₗ[k] M, ∀ D, F (cls k p D) = f D :=
  colouredOpenAlgebra.existsUnique_linearMap k p f hiso has hihx

/-! ### The product -/

/-- The product of the classes of two diagrams is the class of their disjoint union: its graph
is the disjoint union of the two graphs, and its univalent vertices of a colour `s` are those of
the first and those of the second diagram of the colour `s`. -/
theorem cls_mul_cls (D E : TangleDiagram (Colour p)) :
    cls k p D * cls k p E = cls k p (D.stack E) ∧
      (D.stack E).graph = D.graph.sum E.graph ∧
      ∀ s, (D.stack E).legs s = (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr :=
  ⟨colouredOpenAlgebra.of_mul_of k p D E, rfl, fun _ => rfl⟩

/-- The unit is the class of the empty diagram, and it is the class of every diagram without
vertices. -/
theorem one_eq_cls (D : TangleDiagram (Colour p)) [IsEmpty D.V] [IsEmpty D.L] :
    (1 : colouredOpenAlgebra k p) = cls k p D := by
  rw [colouredOpenAlgebra.one_def, cls_eq_of, of_iso (iso_empty_of_isEmpty D)]

/-- A diagram without univalent vertices has no vertex at all, every component having a
univalent vertex, so its class is the unit. -/
theorem cls_eq_one_of_isEmpty_legs (D : TangleDiagram (Colour p)) [IsEmpty D.L] :
    cls k p D = 1 := by
  have : IsEmpty D.V := isEmpty_of_isEmpty_legs p D
  exact (one_eq_cls k p D).symm

/-- The disjoint union does not depend on the order of the two diagrams: `B(p)` is a commutative
algebra. -/
theorem mul_comm (a b : colouredOpenAlgebra k p) : a * b = b * a :=
  colouredOpenAlgebra.mul_comm k p a b

/-- The product adds the degrees, the halves of the numbers of vertices. -/
theorem mul_mem_degreePart {i j : ℕ} {a b : colouredOpenAlgebra k p}
    (ha : a ∈ degreePart k (colourKinds p) i) (hb : b ∈ degreePart k (colourKinds p) j) :
    a * b ∈ degreePart k (colourKinds p) (i + j) :=
  colouredOpenAlgebra.mul_mem_degreePart k p ha hb

/-- The multiples of the empty diagram are a copy of the scalars in `B(p)`. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (colouredOpenAlgebra k p)) :=
  colouredOpenAlgebra.algebraMap_injective k p

/-! ### Struts and tripods -/

variable {p}

/-- Over a nontrivial ring the class of a strut, an edge between two univalent vertices of the
colours `a` and `b`, is not zero. -/
theorem cls_strandChord_ne_zero [Nontrivial k] (a b : Colour p) :
    cls k p (strandChord a b) ≠ 0 :=
  of_ne_zero_of_card_eq_zero k _ _ rfl

/-- Over a nontrivial ring a strut is not a multiple of the unit: the algebra is more than the
scalars as soon as there is a colour. -/
theorem cls_strandChord_ne_smul_one [Nontrivial k] (a b : Colour p) (c : k) :
    cls k p (strandChord a b) ≠ c • (1 : colouredOpenAlgebra k p) :=
  colouredOpenAlgebra.of_strandChord_ne_smul_one k a b c

/-- Over a nontrivial ring two struts have the same class exactly when their ends have the same
two colours: the colours are part of a diagram, and the order of the two ends is not. -/
theorem cls_strandChord_eq_iff [Nontrivial k] (a b c d : Colour p) :
    cls k p (strandChord a b) = cls k p (strandChord c d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  colouredOpenAlgebra.of_strandChord_eq_iff k a b c d

/-- The product of two struts is the class of the diagram with two edges and four univalent
vertices, and over a nontrivial ring it is not zero. -/
theorem cls_strandChord_mul_cls_strandChord [Nontrivial k] (a b c d : Colour p) :
    cls k p (strandChord a b) * cls k p (strandChord c d) =
        cls k p ((strandChord a b).stack (strandChord c d)) ∧
      cls k p (strandChord a b) * cls k p (strandChord c d) ≠ 0 := by
  have h := colouredOpenAlgebra.of_mul_of k p (strandChord a b) (strandChord c d)
  refine ⟨h, ?_⟩
  rw [cls_eq_of, cls_eq_of, h]
  exact of_ne_zero_of_card_eq_zero k _ _ rfl

/-- When 2 is invertible, a tripod, one trivalent vertex joined to three univalent ones, vanishes
when two of its univalent vertices have the same colour: exchanging them reverses the cyclic
order. In particular the tripod with three legs of one colour vanishes. -/
theorem cls_strandTripod_eq_zero [Invertible (2 : k)] (a c : Colour p) :
    cls k p (strandTripod a a c) = 0 :=
  colouredOpenAlgebra.of_strandTripod_eq_zero k a c

/-- Over a nontrivial ring the tripod with univalent vertices of three different colours is not
zero in `B(3)`. -/
theorem cls_strandTripod_ne_zero [Nontrivial k] :
    cls k 3 (strandTripod (0 : Colour 3) 1 2) ≠ 0 :=
  colouredOpenAlgebra.of_strandTripod_ne_zero k

/-! ### No colour and one colour -/

/-- Without colours the only diagram is the empty one: every element of `B(0)` is a multiple of
the unit. -/
theorem eq_smul_one (x : colouredOpenAlgebra k 0) :
    ∃ c : k, x = c • (1 : colouredOpenAlgebra k 0) :=
  colouredOpenAlgebra.eq_smul_one k x

/-- Without colours the algebra is the ring of scalars. -/
theorem algebraMap_bijective : Function.Bijective (algebraMap k (colouredOpenAlgebra k 0)) :=
  ⟨colouredOpenAlgebra.algebraMap_injective k 0, fun x => by
    obtain ⟨c, rfl⟩ := colouredOpenAlgebra.eq_smul_one k x
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩⟩

/-- For one colour the algebra is the algebra `B` of open Jacobi diagrams, a one-coloured diagram
being read as an open diagram: the same graph with the same univalent vertices. -/
theorem toOpen_cls [Invertible (2 : k)] (D : TangleDiagram (Colour 1)) :
    colouredOpenAlgebra.toOpen k (cls k 1 D) =
        of k _ (D.embedSites colouredOpenAlgebra.isPartialInv_unit) ∧
      (D.embedSites colouredOpenAlgebra.isPartialInv_unit).graph = D.graph ∧
      (D.embedSites colouredOpenAlgebra.isPartialInv_unit).legs () = D.legs 0 :=
  ⟨colouredOpenAlgebra.toOpen_of k D, rfl, rfl⟩

end ColouredOpenAlgebraSanity

end Jacobi

end
