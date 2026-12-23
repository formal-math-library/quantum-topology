import Canon.Jacobi.SkeletonSpace
import Canon.Jacobi.MixedSpace
import Canon.Jacobi.DiagramEquivalence.Sanity
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.LineClosure

/-!
# Tests for the space of closed Jacobi diagrams on a skeleton

* The space is spanned by the classes of the diagrams; equivalent diagrams have the same class;
  the STU relation holds for two neighbouring legs on any component, an interval or a circle,
  and the antisymmetry and IHX relations hold at the trivalent vertices.
* On a circle only the cyclic order of the legs matters: two chords side by side and two nested
  chords are equivalent there, and they are not equivalent on an interval. Two chords side by
  side and two crossing chords on a circle have different classes.
* On an interval the order of the legs is kept: two chords side by side and two nested chords
  are not equivalent diagrams there, although their classes agree by STU relations; two chords
  side by side and two crossing chords have different classes; a chord is not zero. Closing the
  interval is a linear bijection from the space of one interval onto the space of one circle.
* For one circle the space is the space of closed diagrams; for a skeleton of intervals it is
  the space of diagrams on strands; it is the space of mixed diagrams without labels. On the
  empty skeleton every diagram is empty and the space is a line.
-/

noncomputable section

namespace Jacobi

namespace SkeletonSpaceSanity

open TangleSpace TangleDiagram

section general

variable {k : Type*} [Field k] {X : Type} (closed : X → Bool)

/-- Every component of a skeleton is an interval or a circle. -/
theorem skeletonKinds_eq (x : X) :
    skeletonKinds closed x = SiteKind.interval ∨ skeletonKinds closed x = SiteKind.circle := by
  change cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.interval ∨
    cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.circle
  cases closed x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The space is spanned by the classes of the diagrams on the skeleton. -/
theorem span_range_of :
    Submodule.span k (Set.range (of k (skeletonKinds closed))) =
      (⊤ : Submodule k (TangleSpace k (skeletonKinds closed))) := by
  refine eq_top_iff.mpr fun x hx => ?_
  clear hx
  induction x using induction_on with
  | h0 => exact Submodule.zero_mem _
  | hof D => exact Submodule.subset_span ⟨D, rfl⟩
  | hadd x y hx hy => exact Submodule.add_mem _ hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx

/-- EquivalentAt diagrams, related by an isomorphism of graphs that keeps the components of the
skeleton with their orientations and the cyclic orders at the trivalent vertices, have the same
class. -/
theorem of_eq_of_equivalent {D E : TangleDiagram X}
    (h : EquivalentAt (skeletonKinds closed) D E) :
    @Eq (TangleSpace k (skeletonKinds closed)) (of k _ E) (of k _ D) := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  exact of_eq_of_turnMap f g r hpair hlegs

/-- STU, for two legs that follow each other on a component of the skeleton, an interval or a
circle: the diagram in which they are merged at a new trivalent vertex is the difference of the
diagram and the diagram with the two legs exchanged. -/
theorem of_fuse_skeleton (D : TangleDiagram X) (x : X) {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    @Eq (TangleSpace k (skeletonKinds closed)) (of k _ (D.fuse p q hpq))
      (of k _ D - of k _ (D.permLegs (Equiv.swap p q))) :=
  of_stu D hpq (skeletonKinds_eq closed x) hl

/-- Antisymmetry: exchanging two half-edges at a trivalent vertex changes the sign. -/
theorem of_swapSlots_skeleton (D : TangleDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    @Eq (TangleSpace k (skeletonKinds closed)) (of k _ (D.swapSlots v i j)) (- of k _ D) :=
  of_swapSlots D v hij

/-- IHX, for an edge that joins the first half-edges of two trivalent vertices. -/
theorem of_ihx_skeleton (D : TangleDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    @Eq (TangleSpace k (skeletonKinds closed)) (of k _ D)
      (of k _ (D.ihxSwap v w 1 hD (by decide)) + of k _ (D.ihxSwap v w 2 hD (by decide))) :=
  of_ihx D hD hvw

/-- On a circle of the skeleton only the cyclic order of the legs matters. -/
theorem of_setLegs_isRotated_skeleton [DecidableEq X] (D : TangleDiagram X) {x : X}
    (hx : closed x = true) {l : List D.L} (hl : l.Perm (D.legs x))
    (hr : l.IsRotated (D.legs x)) :
    @Eq (TangleSpace k (skeletonKinds closed)) (of k _ (D.setLegs x l)) (of k _ D) := by
  have hkind : skeletonKinds closed x = SiteKind.circle := by
    change cond (closed x) SiteKind.circle SiteKind.interval = SiteKind.circle
    rw [hx]
    rfl
  exact of_iso (Iso.setLegs_of_isRotated D hkind hl hr)

/-- For a skeleton of one circle the space is the space of closed diagrams. -/
theorem skeletonSpace_circle (k : Type*) [Field k] :
    TangleSpace k (skeletonKinds (fun _ : Unit => true)) = ClosedSpace k :=
  rfl

/-- For a skeleton of intervals the space is the space of diagrams on strands. -/
theorem skeletonSpace_strands (k : Type*) [Field k] (S : Type) :
    TangleSpace k (skeletonKinds (fun _ : S => false)) = TangleSpace k (fun _ : S => SiteKind.interval) :=
  rfl

/-- The space is the space of mixed diagrams on the same skeleton without labels: the passage
from the diagrams on the skeleton to the mixed diagrams is a bijection. -/
theorem embedSites_mixed_bijective :
    @Function.Bijective (TangleSpace k (skeletonKinds closed)) (MixedSpace k closed Empty)
      (embedSites k (skeletonKinds closed) _ (isPartialInv_inl X Empty) fun _ => rfl) :=
  embedSites_bijective k _ _ _ _ fun s => by
    rcases s with x | y
    · exact ⟨x, rfl⟩
    · exact y.elim

/-- On the empty skeleton every diagram is the empty diagram: a component of a diagram must
contain a component of the skeleton. So the space is spanned by the class of the empty
diagram. -/
theorem exists_eq_smul_of_empty (x : TangleSpace k (skeletonKinds (fun e : Empty => e.elim))) :
    ∃ c : k, x = c • of k _ (TangleDiagram.empty Empty) := by
  induction x using induction_on with
  | h0 => exact ⟨0, (zero_smul _ _).symm⟩
  | hof D =>
    have hL : IsEmpty D.L := ⟨fun l => (D.legs_cover l).choose.elim⟩
    have hV : IsEmpty D.V := ⟨fun v => hL.false (D.linked_leg v).choose⟩
    have hL' : IsEmpty (TangleDiagram.empty Empty).L := inferInstanceAs (IsEmpty Empty)
    have hV' : IsEmpty (TangleDiagram.empty Empty).V := inferInstanceAs (IsEmpty Empty)
    refine ⟨1, ?_⟩
    rw [one_smul]
    refine of_iso ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, ?_, fun s => s.elim⟩
    refine Diagram.ext fun y => ?_
    rcases y with ⟨v, _⟩ | l
    · exact hV.elim v
    · exact hL.elim l
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, (mul_smul _ _ _).symm⟩

/-- The class of the empty diagram on the empty skeleton is not zero. -/
theorem of_empty_ne_zero :
    @Ne (TangleSpace k (skeletonKinds (fun e : Empty => e.elim))) (of k _ (TangleDiagram.empty Empty)) 0 :=
  of_ne_zero_of_card_eq_zero k _ _ rfl

end general

section examples

open SmallDiagram

/-- The circle with one chord is not zero. -/
theorem of_strut_ne_zero :
    @Ne (TangleSpace ℚ (skeletonKinds fun _ : Unit => true)) (of ℚ _ strut) 0 :=
  of_ne_zero_of_card_eq_zero ℚ _ _ rfl

/-- On a circle, two chords side by side and two nested chords are equivalent diagrams: the
circle is cut at another point. -/
theorem equivalent_parallelChords_nestedChords :
    EquivalentAt (skeletonKinds fun _ : Unit => true) parallelChords nestedChords :=
  DiagramEquivalenceSanity.equivalent_of_iso iso_parallelChords_nestedChords

/-- On an interval, two chords side by side and two nested chords are not equivalent: the order
of the legs along an interval is kept. -/
theorem not_equivalent_parallelChords_nestedChords :
    ¬ EquivalentAt (skeletonKinds fun _ : Unit => false) parallelChords nestedChords :=
  DiagramEquivalenceSanity.not_equivalent_parallelChords_nestedChords

/-- On a circle, two chords side by side and two nested chords have the same class. -/
theorem of_parallelChords_eq_of_nestedChords :
    @Eq (TangleSpace ℚ (skeletonKinds fun _ : Unit => true)) (of ℚ _ nestedChords) (of ℚ _ parallelChords) :=
  of_eq_of_equivalent _ equivalent_parallelChords_nestedChords

/-- On a circle, two chords side by side and two crossing chords have different classes: the
legs on a component of the skeleton are not free legs, which could be reordered at will. -/
theorem of_parallelChords_ne_of_crossedChords :
    @Ne (TangleSpace ℚ (skeletonKinds fun _ : Unit => true)) (of ℚ _ parallelChords) (of ℚ _ crossedChords) :=
  fun h => of_parallelChords_sub_of_crossedChords_ne_zero ℚ (sub_eq_zero.mpr h)

/-- An STU relation on a circle: the tripod is the difference of two chords side by side and
two crossing chords. -/
theorem of_tripod_eq :
    @Eq (TangleSpace ℚ (skeletonKinds fun _ : Unit => true)) (of ℚ _ tripod)
      (of ℚ _ parallelChords - of ℚ _ crossedChords) :=
  of_tripod_eq_sub

/-- The skeleton of one circle, `closed` being true at its only component: two chords side by
side and two nested chords are equivalent diagrams on it, and so they have the same class in
the space of that skeleton. On an interval they would not be equivalent. -/
theorem equivalent_and_of_eq_parallelChords_nestedChords :
    EquivalentAt (skeletonKinds fun _ : Unit => true) parallelChords nestedChords ∧
      @Eq (TangleSpace ℚ (skeletonKinds fun _ : Unit => true)) (of ℚ _ nestedChords)
        (of ℚ _ parallelChords) :=
  ⟨equivalent_parallelChords_nestedChords, of_parallelChords_eq_of_nestedChords⟩

/-- The skeleton of one interval, `closed` being false at its only component: a chord on the
interval is not zero. -/
theorem of_strut_ne_zero_interval :
    @Ne (TangleSpace ℚ (skeletonKinds fun _ : Unit => false)) (of ℚ _ strut) 0 :=
  of_ne_zero_of_card_eq_zero ℚ _ _ rfl

/-- On an interval the order of the legs is kept: two chords side by side and two nested chords
are not equivalent diagrams on the skeleton of one interval. Their classes in the space of that
skeleton agree all the same, by STU relations. -/
theorem not_equivalent_and_of_eq_parallelChords_nestedChords_interval :
    ¬ EquivalentAt (skeletonKinds fun _ : Unit => false) parallelChords nestedChords ∧
      @Eq (TangleSpace ℚ (skeletonKinds fun _ : Unit => false)) (of ℚ _ nestedChords)
        (of ℚ _ parallelChords) :=
  haveI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  ⟨not_equivalent_parallelChords_nestedChords, of_line_nestedChords ℚ⟩

/-- On an interval, two crossing chords and two chords side by side have different classes: the
legs on an interval are not free legs, which could be reordered at will. -/
theorem of_crossedChords_ne_of_parallelChords_interval :
    @Ne (TangleSpace ℚ (skeletonKinds fun _ : Unit => false)) (of ℚ _ crossedChords)
      (of ℚ _ parallelChords) :=
  of_line_crossedChords_ne ℚ

/-- Closing an interval to a circle: a linear bijection from the space of the skeleton of one
interval onto the space of the skeleton of one circle sends the class of each diagram on the
interval to the class of the same diagram on the circle. -/
theorem exists_bijective_interval_circle :
    ∃ f : TangleSpace ℚ (skeletonKinds fun _ : Unit => false) →ₗ[ℚ] TangleSpace ℚ (skeletonKinds fun _ : Unit => true),
      Function.Bijective f ∧ ∀ D : TangleDiagram Unit, f (of ℚ _ D) = of ℚ _ D :=
  haveI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  ⟨lineClosure ℚ, lineClosure_bijective ℚ, lineClosure_of ℚ⟩

end examples

end SkeletonSpaceSanity

end Jacobi

end
