import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.Jacobi.StringLinkAlgebra

/-!
# Tests for the algebra of closed Jacobi diagrams for string links

The algebra `Jacobi.stringLinkAlgebra` is checked against its description: every leg of a diagram
lies on one strand and every component of a diagram meets a strand; the classes of the diagrams
span the algebra and are subject to the identification of diagrams that keeps the order of the
legs on every strand and to the relations STU, AS and IHX only; the product places the first
diagram above the second and the unit is the empty diagram. On three strands two chords with a
strand in common do not commute, and their commutator is a tripod, while diagrams without a
common strand commute. Without strands the algebra consists of the scalars, and in general it is
the ring of diagrams on the strands `Fin n` with the stacking product.
-/

noncomputable section

namespace Jacobi

namespace StringLinkAlgebraSanity

open TangleSpace TangleDiagram SmallDiagram
open stringLinkAlgebra (cls)

variable (k : Type*) [CommRing k] (n : ℕ)

/-! ### The diagrams -/

/-- Every leg of a diagram lies on exactly one of the `n` strands. -/
theorem existsUnique_strand (D : TangleDiagram (StringLinkStrand n)) (l : D.L) :
    ∃! s : StringLinkStrand n, l ∈ D.legs s := by
  obtain ⟨s, hs⟩ := D.legs_cover l
  refine ⟨s, hs, fun t ht => ?_⟩
  by_contra hts
  exact D.legs_disjoint t s hts ht hs

/-- Every trivalent vertex of a diagram is joined to a leg by a chain of edges: every connected
component of a diagram meets a strand. -/
theorem exists_linked_leg (D : TangleDiagram (StringLinkStrand n)) (v : D.V) :
    ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l) :=
  D.linked_leg v

/-- A diagram without legs on the strands is empty: a trivalent graph that does not meet the
skeleton, such as the theta graph, is not a diagram. -/
theorem isEmpty_of_isEmpty_legs (D : TangleDiagram (StringLinkStrand n)) [IsEmpty D.L] :
    IsEmpty D.V :=
  ⟨fun v => isEmptyElim (D.linked_leg v).choose⟩

/-! ### The classes of the diagrams and the relations -/

/-- The class `cls k n D` of a diagram `D` on `n` strands in the algebra is its class in the
space of diagrams on `n` intervals. -/
theorem cls_eq_of (D : TangleDiagram (StringLinkStrand n)) :
    cls k n D = of k (stringLinkKinds n) D :=
  rfl

/-- The classes of the diagrams on `n` strands span the algebra. -/
theorem span_range_cls_eq_top : Submodule.span k (Set.range (cls k n)) = ⊤ :=
  span_range_of

/-- Two diagrams have the same class when bijections of their trivalent vertices and of their
legs carry the edges and the cyclic orders of the first to those of the second, and the list of
the legs on every strand, in their order along the strand, to the list of the legs on the same
strand. -/
theorem cls_eq_of_equiv {D E : TangleDiagram (StringLinkStrand n)} (f : D.V ≃ E.V)
    (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hlegs : ∀ s, E.legs s = (D.legs s).map g) :
    cls k n E = cls k n D :=
  of_iso (stringLinkAlgebra.iso_of_equiv f g hpair hlegs)

/-- STU: for two legs `p` and `q` that follow each other on a strand, the class of the diagram
in which they are merged into one leg below a new trivalent vertex is the class of the diagram
minus the class of the diagram in which the two legs are exchanged. -/
theorem cls_fuse_eq_sub (D : TangleDiagram (StringLinkStrand n)) {s : StringLinkStrand n}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    cls k n (D.fuse p q hpq) = cls k n D - cls k n (D.permLegs (Equiv.swap p q)) :=
  stringLinkAlgebra.of_fuse k D hpq hl

/-- AS: reversing the cyclic order at one trivalent vertex changes the sign of the class. -/
theorem cls_swapSlots_eq_neg (D : TangleDiagram (StringLinkStrand n)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : cls k n (D.swapSlots v i j) = - cls k n D :=
  of_swapSlots D v hij

/-- IHX: for an edge that joins two trivalent vertices `v` and `w`, the class of the diagram is
the sum of the classes of the two diagrams in which the last edge at `v` is exchanged with one
of the two other edges at `w`. -/
theorem cls_eq_ihx (D : TangleDiagram (StringLinkStrand n)) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    cls k n D = cls k n (D.ihxSwap v w 1 hD (by decide)) +
      cls k n (D.ihxSwap v w 2 hD (by decide)) :=
  of_ihx D hD hvw

/-- There is no further relation: a function on diagrams on `n` strands that takes the same
value on identified diagrams and respects AS, IHX and STU extends to exactly one linear map on
the algebra. -/
theorem existsUnique_linearMap_of_relations {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleDiagram (StringLinkStrand n) → M)
    (hiso : ∀ D E, TangleDiagram.Iso (stringLinkKinds n) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (StringLinkStrand n)) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : TangleDiagram (StringLinkStrand n)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide)))
    (hstu : ∀ (D : TangleDiagram (StringLinkStrand n)) (s : StringLinkStrand n)
      (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q), D.legs s = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    ∃! F : stringLinkAlgebra k n →ₗ[k] M, ∀ D, F (cls k n D) = f D :=
  stringLinkAlgebra.existsUnique_linearMap k n f hiso has hihx hstu

/-! ### The product -/

/-- The product of the classes of two diagrams `D` and `E` is the class of `D` placed above `E`:
the graph is the disjoint union of the two graphs, and on every strand the legs of `D`, in their
order, are followed by the legs of `E`, in their order. -/
theorem cls_mul_cls (D E : TangleDiagram (StringLinkStrand n)) :
    cls k n D * cls k n E = cls k n (D.stack E) ∧
      (D.stack E).graph = D.graph.sum E.graph ∧
      ∀ s, (D.stack E).legs s = (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr :=
  ⟨stringLinkAlgebra.of_mul_of k n D E, rfl, fun _ => rfl⟩

/-- The unit is the class of the empty diagram, and it is the class of every diagram without
vertices. -/
theorem one_eq_cls (D : TangleDiagram (StringLinkStrand n)) [IsEmpty D.V] [IsEmpty D.L] :
    (1 : stringLinkAlgebra k n) = cls k n D := by
  rw [stringLinkAlgebra.one_def, cls_eq_of, of_iso (iso_empty_of_isEmpty D)]

/-- The product adds the degrees, the halves of the numbers of vertices. -/
theorem mul_mem_degreePart {i j : ℕ} {a b : stringLinkAlgebra k n}
    (ha : a ∈ degreePart k (stringLinkKinds n) i) (hb : b ∈ degreePart k (stringLinkKinds n) j) :
    a * b ∈ degreePart k (stringLinkKinds n) (i + j) :=
  stringLinkAlgebra.mul_mem_degreePart k n ha hb

/-- The classes of two diagrams that have no strand in common commute: each can be moved past
the other. -/
theorem cls_mul_cls_comm_of_disjoint (D E : TangleDiagram (StringLinkStrand n))
    (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    cls k n D * cls k n E = cls k n E * cls k n D :=
  stringLinkAlgebra.of_mul_of_comm_of_disjoint k n D E h

/-- The multiples of the empty diagram are a copy of the scalars in the algebra. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (stringLinkAlgebra k n)) :=
  stringLinkAlgebra.algebraMap_injective k n

/-! ### Chords -/

/-- Over a nontrivial ring the class of a chord between two strands, or with both ends on one
strand, is not zero, and it is not a multiple of the unit. -/
theorem cls_strandChord_ne_smul_one [Nontrivial k] (a b : StringLinkStrand n) (c : k) :
    cls k n (strandChord a b) ≠ 0 ∧ cls k n (strandChord a b) ≠ c • (1 : stringLinkAlgebra k n) :=
  ⟨of_ne_zero_of_card_eq_zero k _ _ rfl, stringLinkAlgebra.of_strandChord_ne_smul_one k n a b c⟩

/-- Over a nontrivial ring, on three strands the chord between the first two strands above the
chord between the last two is not the same two chords in the other order: the order of the legs
on the middle strand is part of a diagram. -/
theorem cls_strandChord_mul_cls_strandChord_ne [Nontrivial k] :
    cls k 3 (strandChord (0 : StringLinkStrand 3) 1) * cls k 3 (strandChord 1 2) ≠
      cls k 3 (strandChord (1 : StringLinkStrand 3) 2) * cls k 3 (strandChord 0 1) :=
  stringLinkAlgebra.of_strandChord_mul_of_strandChord_ne k

/-- Over a nontrivial ring the algebra on three strands is not commutative. -/
theorem exists_mul_ne_mul [Nontrivial k] : ∃ a b : stringLinkAlgebra k 3, a * b ≠ b * a :=
  ⟨_, _, stringLinkAlgebra.of_strandChord_mul_of_strandChord_ne k⟩

/-- On three strands let `a` be the class of the chord between the first two strands and `b`
that of the chord between the last two. Their commutator `a * b - b * a` is the class of a tripod
with one leg on each strand, by the STU relation on the middle strand: the upper chord minus the
lower one. With the factors of the products in the other order the tripod would get the opposite
sign. -/
theorem strandChord_mul_strandChord_sub {a b : stringLinkAlgebra k 3}
    (ha : a = of k (stringLinkKinds 3) (strandChord (0 : StringLinkStrand 3) 1))
    (hb : b = of k (stringLinkKinds 3) (strandChord (1 : StringLinkStrand 3) 2)) :
    a * b - b * a = of k (stringLinkKinds 3) (strandTripod (1 : StringLinkStrand 3) 2 0) := by
  subst ha hb
  exact stringLinkAlgebra.of_strandChord_mul_of_strandChord_sub k

/-! ### No strand, and the ring of diagrams on strands -/

/-- Without strands the only diagram is the empty one: every element of the algebra on no strand
is a multiple of the unit. -/
theorem eq_smul_one (x : stringLinkAlgebra k 0) :
    ∃ c : k, x = c • (1 : stringLinkAlgebra k 0) :=
  stringLinkAlgebra.eq_smul_one k x

/-- Without strands the algebra is the ring of scalars. -/
theorem algebraMap_bijective : Function.Bijective (algebraMap k (stringLinkAlgebra k 0)) :=
  ⟨stringLinkAlgebra.algebraMap_injective k 0, fun x => by
    obtain ⟨c, rfl⟩ := stringLinkAlgebra.eq_smul_one k x
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩⟩

/-- The algebra is the ring `Jacobi.TangleSpace.strandRing` of Jacobi diagrams on the strands
`Fin n` with the stacking product: the class of a diagram corresponds to the class of the same
diagram. -/
theorem toStrandSpace_cls (D : TangleDiagram (StringLinkStrand n)) :
    stringLinkAlgebra.toStrandSpace k n (cls k n D) =
      of k (fun _ : Fin n => SiteKind.interval) D :=
  stringLinkAlgebra.toStrandSpace_of k n D

end StringLinkAlgebraSanity

end Jacobi

end
