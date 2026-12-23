import Canon.Jacobi.Stack
import Canon.Jacobi.StrandAlgebra
import Canon.Jacobi.Algebra
import Canon.Jacobi.UnionAt.Sanity
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.ComposeValues
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.VertexFree
import Mathlib.Algebra.CharP.Invertible

/-!
# Tests for the stacking product of Jacobi diagrams on strands

The stacking product takes the classes of two diagrams to the class of the diagram made of both
graphs in which, on every strand, the legs of the first come before the legs of the second, and it
is the only bilinear map that does. The diagram without vertices is a unit on both sides, the
product is associative and degrees add. Diagrams that have no strand in common commute, but the
product is not commutative: on three strands the commutator of the chords `0 — 1` and `1 — 2` is
a tripod, which is not zero. On the strands the product is the multiplication of the algebra of
diagrams on strands, for one free colour it is the disjoint union of open diagrams, and on one
strand it is the connected sum of closed diagrams and, when 2 is invertible, it is commutative.

The pairing along a concatenation of two skeletons takes the classes of two diagrams to the class
of the diagram made of both graphs in which the legs on every component are those on its pieces,
piece after piece; it is the only bilinear map that does, degrees add, and the piece with which
the list of the pieces of a circle begins does not matter. For a skeleton of strands, each the
strand of the first factor followed by that of the second, it is the stacking product, and for
strands that run up the same in the other order; for a cap over a cup it is the product of closed
diagrams; for a disjoint union, where nothing is joined,
it places the diagrams side by side; for two caps over two cups it takes the chord
between the caps and the chord between the cups to two crossing chords, not to two chords side
by side; for the zigzag it takes a chord and the empty diagram to a chord on one strand. Joining
the pieces alone, for one strand closed up into a circle, takes a diagram on the strand to the
same diagram on the circle. The pairing is defined only for concatenations: not for two pieces
of one skeleton in a row, one interval or three intervals closed up into a circle, a component
without pieces, a strand left out, or a circle joined to a strand; three intervals are joined
into a strand.
-/

namespace Jacobi

namespace StackTest

open SmallDiagram TangleDiagram TangleSpace

section laws

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

/-- The product of the classes of two diagrams is the class of the first diagram followed by the
second. -/
theorem stack_of_of_eq (D E : TangleDiagram S) :
    stack k κ hκ (of k κ D) (of k κ E) = of k κ (D.stack E) :=
  stack_of_of k κ hκ D E

/-- The product of the classes of two diagrams `D`, `E` is the class of a diagram `F` made of the
vertices and the legs of both, in which every edge of `D` and every edge of `E` is an edge and, at
every site, the legs of `D` in their order are followed by the legs of `E` in their order. -/
theorem stack_of_of_legs (D E : TangleDiagram S) :
    ∃ (F : TangleDiagram S) (eV : D.V ⊕ E.V ≃ F.V) (eL : D.L ⊕ E.L ≃ F.L),
      stack k κ hκ (of k κ D) (of k κ E) = of k κ F ∧
      (∀ s, F.legs s = (D.legs s).map (eL ∘ Sum.inl) ++ (E.legs s).map (eL ∘ Sum.inr)) ∧
      (∀ x : HalfEdge D.V D.L,
        F.graph.pair (Sum.map (Prod.map (eV ∘ Sum.inl) id) (eL ∘ Sum.inl) x)
          = Sum.map (Prod.map (eV ∘ Sum.inl) id) (eL ∘ Sum.inl) (D.graph.pair x)) ∧
      ∀ y : HalfEdge E.V E.L,
        F.graph.pair (Sum.map (Prod.map (eV ∘ Sum.inr) id) (eL ∘ Sum.inr) y)
          = Sum.map (Prod.map (eV ∘ Sum.inr) id) (eL ∘ Sum.inr) (E.graph.pair y) := by
  refine ⟨D.stack E, Equiv.refl _, Equiv.refl _, stack_of_of k κ hκ D E, fun s => rfl,
    fun x => ?_, fun y => ?_⟩
  · have h := stack_pair_inl D E x
    rcases x with ⟨v, i⟩ | l
    · rcases hx : D.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | m <;> rw [hx] at h <;> exact h
    · rcases hx : D.graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rw [hx] at h <;> exact h
  · have h := stack_pair_inr D E y
    rcases y with ⟨v, i⟩ | l
    · rcases hy : E.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | m <;> rw [hy] at h <;> exact h
    · rcases hy : E.graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rw [hy] at h <;> exact h

/-- The stacking product is the only bilinear map that takes the classes of two diagrams to the
class of the first followed by the second. -/
theorem stack_unique (f : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ)
    (hf : ∀ D E : TangleDiagram S, f (of k κ D) (of k κ E) = of k κ (D.stack E)) :
    f = stack k κ hκ :=
  hom_ext fun D => hom_ext fun E => (hf D E).trans (stack_of_of k κ hκ D E).symm

/-- The class of a diagram without vertices and without legs is a left unit. -/
theorem stack_empty_left_eq (O : TangleDiagram S) [IsEmpty O.V] [IsEmpty O.L]
    (x : TangleSpace k κ) : stack k κ hκ (of k κ O) x = x := by
  rw [of_iso (iso_empty_of_isEmpty O)]
  exact stack_empty_left k κ hκ x

/-- The class of a diagram without vertices and without legs is a right unit. -/
theorem stack_empty_right_eq (O : TangleDiagram S) [IsEmpty O.V] [IsEmpty O.L]
    (x : TangleSpace k κ) : stack k κ hκ x (of k κ O) = x := by
  rw [of_iso (iso_empty_of_isEmpty O)]
  exact stack_empty_right k κ hκ x

/-- The stacking product is associative. -/
theorem stack_assoc_eq (a b c : TangleSpace k κ) :
    stack k κ hκ (stack k κ hκ a b) c = stack k κ hκ a (stack k κ hκ b c) :=
  stack_assoc k κ hκ a b c

/-- Degrees add under the stacking product. -/
theorem stack_mem_degreePart_add {i j : ℕ} {a b : TangleSpace k κ}
    (ha : a ∈ degreePart k κ i) (hb : b ∈ degreePart k κ j) :
    stack k κ hκ a b ∈ degreePart k κ (i + j) :=
  stack_mem_degreePart k κ hκ ha hb

/-- The classes of two diagrams that have no site in common commute. -/
theorem stack_comm_of_disjoint (D E : TangleDiagram S)
    (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    stack k κ hκ (of k κ D) (of k κ E) = stack k κ hκ (of k κ E) (of k κ D) :=
  stack_of_of_comm_of_disjoint k κ hκ D E h

end laws

section algebras

variable (k : Type*) [CommRing k]

/-- The multiplication of the algebra of diagrams on strands is the stacking product. -/
theorem mul_eq_stack (S : Type) (a b : TangleSpace k (fun _ : S => SiteKind.interval)) :
    a * b = stack k (fun _ : S => SiteKind.interval) (fun _ => Or.inl rfl) a b :=
  rfl

/-- For one free colour the stacking product is the product of the algebra of open diagrams, the
disjoint union; in particular it is commutative there. -/
theorem stack_eq_mul_openSpace [Invertible (2 : k)] (a b : OpenSpace k) :
    stack k (fun _ : Unit => SiteKind.asterisk) (fun _ => Or.inr rfl) a b = a * b := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, OpenSpace.of_mul_of]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      cases t
      rfl
    | hadd b b' hb hb' => rw [map_add, mul_add, hb, hb']
    | hsmul r b hb => rw [map_smul, mul_smul_comm, hb]
  | hadd a a' ha ha' => rw [map_add, LinearMap.add_apply, add_mul, ha, ha']
  | hsmul r a ha => rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]

/-- On one strand the stacking product is the connected sum, the product of the algebra of
closed diagrams: the product of the classes of two diagrams `D` and `E` is the connected sum of
the class of `D`, read as a closed diagram, with the class of `E`. -/
theorem stack_eq_connSum [Invertible (2 : k)] (D E : TangleDiagram Unit) :
    stack k (fun _ : Unit => SiteKind.interval) (fun _ => Or.inl rfl) (of k _ D) (of k _ E)
      = connSum k (fun _ : Unit => SiteKind.interval) () (Or.inl rfl)
        (of k (fun _ : Unit => SiteKind.circle) D) (of k _ E) := by
  rw [stack_of_of, connSum_of_of]
  refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
  cases t
  rfl

/-- On one strand, when 2 is invertible, the stacking product is commutative. -/
theorem stack_comm_strand [Invertible (2 : k)]
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    stack k (fun _ : Unit => SiteKind.interval) (fun _ => Or.inl rfl) a b
      = stack k (fun _ : Unit => SiteKind.interval) (fun _ => Or.inl rfl) b a := by
  have h : ∀ A B : TangleDiagram Unit, of k (fun _ : Unit => SiteKind.interval) (A.stack B)
      = of k (fun _ : Unit => SiteKind.interval) (unionAt () A B) := fun A B =>
    of_iso (Iso.of_same rfl (fun t => by cases t; rfl) _ _ _ _ _ _ _ _)
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, stack_of_of, h, h]
      exact UnionAtTest.of_unionAt_comm k _ E D
    | hadd b b' hb hb' => rw [map_add, map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => rw [map_smul, map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => rw [map_add, LinearMap.add_apply, map_add, ha, ha']
  | hsmul r a ha => rw [map_smul, LinearMap.smul_apply, map_smul, ha]

/-- For one strand the algebra is the algebra of closed diagrams: closing the strand into the
Wilson loop takes the stacking product to the product of closed diagrams. -/
theorem join_closure_stack [Invertible (2 : k)]
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    TangleSpace.join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
        (fun _ => [()]) isJoining_closure
        (stack k (fun _ : Unit => SiteKind.interval) (fun _ => Or.inl rfl) a b)
      = (TangleSpace.join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
          (fun _ => [()]) isJoining_closure a : ClosedSpace k)
        * TangleSpace.join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
          (fun _ => [()]) isJoining_closure b := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, join_closure_of, join_closure_of, join_closure_of, ClosedSpace.of_mul_of]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      cases t
      rfl
    | hadd b b' hb hb' => rw [map_add, map_add, map_add, mul_add, hb, hb']
    | hsmul r b hb => rw [map_smul, map_smul, map_smul, mul_smul_comm, hb]
  | hadd a a' ha ha' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, ha, ha']
  | hsmul r a ha =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc, ha]

/-- When all sites are free colours nothing is ordered: the product is the disjoint union of
coloured diagrams and is commutative, for every set of colours. -/
theorem stack_comm_colours (S : Type) (a b : TangleSpace k (fun _ : S => SiteKind.asterisk)) :
    stack k (fun _ : S => SiteKind.asterisk) (fun _ => Or.inr rfl) a b
      = stack k (fun _ : S => SiteKind.asterisk) (fun _ => Or.inr rfl) b a := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, stack_of_of]
      exact (of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L,
        Diagram.sum_comm D.graph E.graph, fun t =>
          SameLegs.congr rfl (legs_sumComm (D.legs t) (E.legs t))
            (SameLegs.append_comm (c := SiteKind.asterisk) (by decide) _ _)⟩).symm
    | hadd b b' hb hb' => rw [map_add, map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => rw [map_smul, map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => rw [map_add, LinearMap.add_apply, map_add, ha, ha']
  | hsmul r a ha => rw [map_smul, LinearMap.smul_apply, map_smul, ha]

end algebras

section values

/-- On three strands, the chord `0 — 1` times the chord `1 — 2`, minus the product in the other
order, is the tripod whose vertex sees the strands `1`, `2`, `0` in its cyclic order. -/
theorem stack_chord_sub_stack_chord :
    stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 1 2))
      - stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 1 2)) (of ℚ _ (strandChord 0 1))
      = of ℚ _ (strandTripod 1 2 0) := by
  rw [stack_of_of, stack_of_of]
  exact of_stack_chord_sub_of_stack_chord ℚ

/-- On three strands the chords `0 — 1` and `1 — 2` do not commute. -/
theorem stack_chord_ne_stack_chord :
    stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 1 2))
      ≠ stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 1 2)) (of ℚ _ (strandChord 0 1)) := by
  rw [stack_of_of, stack_of_of]
  exact of_stack_chord01_chord12_ne ℚ

/-- The stacking product on three strands is not commutative. -/
theorem stack_not_comm :
    ∃ a b : TangleSpace ℚ (fun _ : Fin 3 => SiteKind.interval),
      stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl) a b
        ≠ stack ℚ (fun _ : Fin 3 => SiteKind.interval) (fun _ => Or.inl rfl) b a :=
  ⟨_, _, stack_chord_ne_stack_chord⟩

/-- On four strands the chords `0 — 1` and `2 — 3` commute. -/
theorem stack_chord_comm_far :
    stack ℚ (fun _ : Fin 4 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 2 3))
      = stack ℚ (fun _ : Fin 4 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 2 3)) (of ℚ _ (strandChord 0 1)) :=
  stack_of_of_comm_of_disjoint ℚ _ _ _ _ (by decide)

/-- The square of the chord `0 — 1` on two strands is not zero. -/
theorem stack_chord_chord_ne_zero :
    stack ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ => Or.inl rfl)
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 0 1)) ≠ 0 := by
  rw [stack_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by decide)

end values

section pairing

variable (k : Type*) [CommRing k] {S₁ S₂ S : Type} (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind)
  (κ : S → SiteKind) (c : S → List (S₁ ⊕ S₂)) (hc : IsConcatenation κ₁ κ₂ κ c)

/-- The pairing of the classes of two diagrams `D`, `E` is the class of a diagram `F` made of the
vertices and the legs of both, in which every edge of `D` and every edge of `E` is an edge and,
on every component `s`, the legs are those that `D` and `E` have on the pieces of `s`, piece
after piece in the order of the list `c s`, the legs on each piece in their own order. -/
theorem compose_of_of_legs (D : TangleDiagram S₁) (E : TangleDiagram S₂) :
    ∃ (F : TangleDiagram S) (eV : D.V ⊕ E.V ≃ F.V) (eL : D.L ⊕ E.L ≃ F.L),
      compose k κ₁ κ₂ κ c hc (of k κ₁ D) (of k κ₂ E) = of k κ F ∧
      (∀ s, F.legs s = (c s).flatMap (Sum.elim (fun t => (D.legs t).map (eL ∘ Sum.inl))
        fun t => (E.legs t).map (eL ∘ Sum.inr))) ∧
      (∀ x : HalfEdge D.V D.L,
        F.graph.pair (Sum.map (Prod.map (eV ∘ Sum.inl) id) (eL ∘ Sum.inl) x)
          = Sum.map (Prod.map (eV ∘ Sum.inl) id) (eL ∘ Sum.inl) (D.graph.pair x)) ∧
      ∀ y : HalfEdge E.V E.L,
        F.graph.pair (Sum.map (Prod.map (eV ∘ Sum.inr) id) (eL ∘ Sum.inr) y)
          = Sum.map (Prod.map (eV ∘ Sum.inr) id) (eL ∘ Sum.inr) (E.graph.pair y) := by
  refine ⟨(D.beside E).join c hc.toIsCutting, Equiv.refl (D.V ⊕ E.V), Equiv.refl (D.L ⊕ E.L),
    compose_of_of k κ₁ κ₂ κ c hc D E, fun s => ?_, fun x => ?_, fun y => ?_⟩
  · refine List.flatMap_congr fun p _ => ?_
    rcases p with t | t
    · change ([t].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
        ++ (([] : List S₂).flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L) = _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil]
      rfl
    · change (([] : List S₁).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
        ++ ([t].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L) = _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
        List.nil_append]
      rfl
  · have h := beside_pair_inl D E x
    rcases x with ⟨v, i⟩ | l
    · rcases hx : D.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | m <;> rw [hx] at h <;> exact h
    · rcases hx : D.graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rw [hx] at h <;> exact h
  · have h := beside_pair_inr D E y
    rcases y with ⟨v, i⟩ | l
    · rcases hy : E.graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | m <;> rw [hy] at h <;> exact h
    · rcases hy : E.graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rw [hy] at h <;> exact h

/-- The pairing is the only bilinear map that takes the classes of two diagrams to the class of
the two diagrams side by side with the pieces of every component joined. -/
theorem compose_unique (f : TangleSpace k κ₁ →ₗ[k] TangleSpace k κ₂ →ₗ[k] TangleSpace k κ)
    (hf : ∀ (D : TangleDiagram S₁) (E : TangleDiagram S₂),
      f (of k κ₁ D) (of k κ₂ E) = of k κ ((D.beside E).join c hc.toIsCutting)) :
    f = compose k κ₁ κ₂ κ c hc :=
  hom_ext fun D => hom_ext fun E => (hf D E).trans (compose_of_of k κ₁ κ₂ κ c hc D E).symm

/-- Degrees add under the pairing. -/
theorem compose_mem_degreePart_add {i j : ℕ} {a : TangleSpace k κ₁} {b : TangleSpace k κ₂}
    (ha : a ∈ degreePart k κ₁ i) (hb : b ∈ degreePart k κ₂ j) :
    compose k κ₁ κ₂ κ c hc a b ∈ degreePart k κ (i + j) :=
  compose_mem_degreePart k κ₁ κ₂ κ c hc ha hb

/-- The pairing does not depend on the piece with which the list of the pieces of a circle
begins: two presentations of a concatenation that list the pieces of every interval in the same
order and those of every circle in the same cyclic order give the same pairing. -/
theorem compose_eq_of_rotation {c' : S → List (S₁ ⊕ S₂)} (hc' : IsConcatenation κ₁ κ₂ κ c')
    (h : ∀ s, (κ s = SiteKind.interval ∧ c' s = c s) ∨
      (κ s = SiteKind.circle ∧ (c' s).IsRotated (c s))) :
    compose k κ₁ κ₂ κ c hc = compose k κ₁ κ₂ κ c' hc' :=
  compose_eq_of_sameLegs k κ₁ κ₂ κ c hc hc' fun s => by
    rcases h s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> exact h2

/-- On a skeleton of strands the stacking product is the pairing for the concatenation of the
skeleton with itself in which every strand is the strand of the first factor followed by the
strand of the second. -/
theorem stack_eq_compose_strands (S : Type)
    (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    stack k (fun _ : S => SiteKind.interval) (fun _ => Or.inl rfl) x y
      = compose k (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.interval)
        (fun _ : S => SiteKind.interval) (fun s => [Sum.inl s, Sum.inr s])
        (isConcatenation_strands S) x y :=
  stack_eq_compose k S x y

/-- Strands that run up can be concatenated with themselves as well: each is the strand of the
second factor followed by that of the first, and the pairing is then the stacking product in the
other order. -/
theorem compose_upward_strands (S : Type) : ∃ h : IsConcatenation (fun _ : S => SiteKind.interval)
      (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.interval)
      fun s => [Sum.inr s, Sum.inl s],
    ∀ x y : TangleSpace k (fun _ : S => SiteKind.interval), compose k _ _ _ _ h x y =
      stack k (fun _ : S => SiteKind.interval) (fun _ => Or.inl rfl) y x := by
  have h : IsConcatenation (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.interval)
      (fun _ : S => SiteKind.interval) fun s => [Sum.inr s, Sum.inl s] := by
    refine ⟨⟨⟨fun s => by simp, fun s s' h => ?_, fun p => ?_⟩,
      fun s => Or.inr ⟨fun p _ => by rcases p with t | t <;> rfl, Or.inl rfl⟩⟩, fun s => by simp,
      fun s => by simp, fun s h => by simp at h⟩
    · simpa using h.symm
    · rcases p with t | t <;> exact ⟨t, by simp⟩
  refine ⟨h, fun x y => ?_⟩
  have key : (compose k _ _ _ _ h).flip =
      stack k (fun _ : S => SiteKind.interval) (fun _ => Or.inl rfl) := by
    refine stack_unique k _ _ _ fun E D => ?_
    rw [LinearMap.flip_apply, compose_of_of]
    refine (of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, Diagram.sum_comm D.graph E.graph,
      fun t => ?_⟩).symm
    refine SiteKind.SameLegs.of_eq _ ?_
    change (E.legs t).map Sum.inl ++ (D.legs t).map Sum.inr =
      ((((([] : List S).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
          ++ ([t].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L))
        ++ ((([t].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
          ++ (([] : List S).flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L)) ++ []))).map
            (Equiv.sumComm D.L E.L)
    simp [Function.comp_def]
  exact LinearMap.congr_fun (LinearMap.congr_fun key y) x

/-- For the disjoint union of two skeletons of intervals and circles, where nothing is joined,
the pairing places the two diagrams side by side: the class of a diagram on the first skeleton
and the class of a diagram on the second go to the class of the diagram with the legs of the
first on the components of the first skeleton and the legs of the second on those of the
second. -/
theorem compose_disjointUnion_eq_beside
    (h₁ : ∀ s, κ₁ s = SiteKind.interval ∨ κ₁ s = SiteKind.circle)
    (h₂ : ∀ s, κ₂ s = SiteKind.interval ∨ κ₂ s = SiteKind.circle)
    (x : TangleSpace k κ₁) (y : TangleSpace k κ₂) :
    compose k κ₁ κ₂ (Sum.elim κ₁ κ₂) (fun p => [p]) (isConcatenation_disjointUnion h₁ h₂) x y
      = TangleSpace.beside k κ₁ κ₂ (fun s => by rcases h₁ s with h | h <;> simp [h])
        (fun s => by rcases h₂ s with h | h <;> simp [h]) x y := by
  rw [compose_singleton]

/-- A cap over a cup is a circle, and the pairing is then the product of the algebra of closed
diagrams: the classes of a diagram `D` on the cap and of a diagram `E` on the cup go to the
product of the classes of `D` and of `E` on the Wilson loop. -/
theorem compose_capCup_eq_mul [Invertible (2 : k)] (D E : TangleDiagram Unit) :
    compose k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.interval)
        (fun _ : Unit => SiteKind.circle) (fun _ => [Sum.inl (), Sum.inr ()])
        isConcatenation_capCup (of k _ D) (of k _ E)
      = (of k (fun _ : Unit => SiteKind.circle) D : ClosedSpace k) * of k _ E :=
  compose_capCup_of_of k D E

/-- Two caps over two cups that join them into one circle, met in the order first cap, first cup,
second cap, second cup: the chord between the caps paired with the chord between the cups is the
diagram of two crossing chords on the Wilson loop. -/
theorem compose_capsCups_chord_chord :
    compose ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Fin 2 => SiteKind.interval)
        (fun _ : Unit => SiteKind.circle)
        (fun _ => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) isConcatenation_capsCups
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 0 1))
      = of ℚ (fun _ : Unit => SiteKind.circle) crossedChords :=
  TangleSpace.compose_capsCups_chord_chord ℚ

/-- For two caps over two cups the order of the pieces along the circle matters: the chord
between the caps paired with the chord between the cups is not the diagram of two chords side by
side, which is what would come out if the legs on the caps were listed before those on the
cups. -/
theorem compose_capsCups_chord_chord_ne :
    compose ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Fin 2 => SiteKind.interval)
        (fun _ : Unit => SiteKind.circle)
        (fun _ => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) isConcatenation_capsCups
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (strandChord 0 1))
      ≠ of ℚ (fun _ : Unit => SiteKind.circle) parallelChords := by
  rw [TangleSpace.compose_capsCups_chord_chord ℚ]
  intro h
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ (sub_eq_zero.mpr h.symm)

/-- The zigzag, a strand and a cap over a cup and a strand, is one strand: the chord between the
first strand and the cap, paired with the empty diagram on the cup and the second strand, is the
chord with both legs on that strand. -/
theorem compose_zigzag_chord_empty :
    compose ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Fin 2 => SiteKind.interval)
        (fun _ : Unit => SiteKind.interval)
        (fun _ => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) isConcatenation_zigzag
        (of ℚ _ (strandChord 0 1)) (of ℚ _ (empty (Fin 2)))
      = of ℚ (fun _ : Unit => SiteKind.interval) (strandChord () ()) :=
  TangleSpace.compose_zigzag_chord_empty ℚ

/-- Joining the pieces of a skeleton, by itself: for one strand closed up into a circle it takes
the class of a diagram on the strand to the class of the same diagram on the Wilson loop. -/
theorem join_closure_of_eq (D : TangleDiagram Unit) :
    TangleSpace.join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
        (fun _ => [()]) isJoining_closure (of k _ D)
      = of k (fun _ : Unit => SiteKind.circle) D :=
  join_closure_of k D

/-- The pairing as a partial map of the lists of pieces: it is defined when the lists present a
concatenation of the two skeletons, and it is then the pairing. -/
noncomputable def composePart : Part (TangleSpace k κ₁ →ₗ[k] TangleSpace k κ₂ →ₗ[k] TangleSpace k κ) :=
  ⟨IsConcatenation κ₁ κ₂ κ c, compose k κ₁ κ₂ κ c⟩

/-- Two pieces of the first skeleton in a row are no concatenation, and the pairing is not
defined: the pieces of a component come in turn from the two skeletons. -/
theorem not_dom_composePart_two_of_first (κ : Unit → SiteKind) :
    ¬ (composePart ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Empty => SiteKind.interval) κ
      (fun _ => [Sum.inl 0, Sum.inl 1])).Dom := by
  intro h
  have h1 := IsConcatenation.alternate h ()
  simp at h1

/-- One interval closed up into a circle is no concatenation, and the pairing is not defined: a
circle made of intervals has an even number of pieces. -/
theorem not_dom_composePart_closed_interval :
    ¬ (composePart ℚ (fun _ : Unit => SiteKind.interval) (fun _ : Empty => SiteKind.interval)
      (fun _ : Unit => SiteKind.circle) (fun _ => [Sum.inl ()])).Dom := by
  intro h
  rcases IsConcatenation.even h () rfl with ⟨p, hp, hp'⟩ | h1
  · obtain rfl : Sum.inl () = p := by simpa using hp
    simp at hp'
  · simp at h1

/-- Three intervals, two of the first skeleton and between them one of the second, are joined
into one strand. -/
theorem dom_composePart_three_interval :
    (composePart ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Unit => SiteKind.interval)
      (fun _ : Unit => SiteKind.interval) (fun _ => [Sum.inl 0, Sum.inr (), Sum.inl 1])).Dom :=
  isConcatenation_of_one (by decide) (fun p => by rcases p with p | p <;> fin_cases p <;> simp)
    (fun p => by rcases p with p | p <;> rfl) (by decide) (by decide) (Or.inl rfl)

/-- The same three intervals are not joined into a circle: the two ends of the chain are a top
end and a bottom end of the first skeleton, which are not glued to each other. -/
theorem not_dom_composePart_three_circle :
    ¬ (composePart ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Unit => SiteKind.interval)
      (fun _ : Unit => SiteKind.circle) (fun _ => [Sum.inl 0, Sum.inr (), Sum.inl 1])).Dom := by
  intro h
  rcases IsConcatenation.even h () rfl with ⟨p, hp, -⟩ | h1
  · simp at hp
  · exact absurd h1 (by decide)

/-- A component without pieces is no component of a concatenation. -/
theorem not_dom_composePart_nil (κ : Unit → SiteKind) :
    ¬ (composePart ℚ (fun _ : Empty => SiteKind.interval) (fun _ : Empty => SiteKind.interval) κ
      (fun _ => [])).Dom :=
  fun h => h.2.2.1 () rfl

/-- Every component of the two skeletons is a piece of the concatenation: the pairing is not
defined when a strand of the first skeleton is left out. -/
theorem not_dom_composePart_piece_left_out (κ : Unit → SiteKind) :
    ¬ (composePart ℚ (fun _ : Fin 2 => SiteKind.interval) (fun _ : Unit => SiteKind.interval) κ
      (fun _ => [Sum.inl 0, Sum.inr ()])).Dom := by
  intro h
  obtain ⟨-, hs⟩ := (IsConcatenation.toIsCutting h).cover (Sum.inl 1)
  simp at hs

/-- A circle of the first skeleton has no ends, so it is not joined to a strand of the second. -/
theorem not_dom_composePart_circle_joined (κ : Unit → SiteKind) :
    ¬ (composePart ℚ (fun _ : Unit => SiteKind.circle) (fun _ : Unit => SiteKind.interval) κ
      (fun _ => [Sum.inl (), Sum.inr ()])).Dom := by
  intro h
  rcases (IsConcatenation.toIsJoining h).kind () with ⟨t, ht, -⟩ | ⟨h1, -⟩
  · simp at ht
  · have h2 := h1 (Sum.inl ()) (by simp)
    simp at h2

end pairing

end StackTest

end Jacobi
