import Canon.GaussDiagram.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Tests for Gauss diagrams

Gauss diagrams of the unknot, of both trefoils, of the figure-eight knot and of the Hopf link, a
Gauss diagram that no plane diagram gives, computed values, and the counting properties that the
two laws of the structure give.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The Gauss diagram of the round circle: one circle, no arrow. -/
abbrev unknotDiagram : GaussDiagramB 1 where
  arrows := 0
  circle := fun _ => Cycle.nil
  sign := fun _ => 1
  nodup := by decide
  mem_iff := by decide

/-- The Gauss diagram of the standard three-crossing diagram of a trefoil whose crossings all
have the sign `s`: along the knot one meets the crossings 0, 1, 2, 0, 1, 2, alternately above and
below. -/
abbrev trefoilDiagram (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 3
  circle := fun _ => ↑[tail (0 : Fin 3), head 1, tail 2, head 0, tail 1, head 2]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- The Gauss diagram of the standard alternating diagram of the figure-eight knot, with two
positive and two negative crossings. -/
abbrev figureEightDiagram : GaussDiagramB 1 where
  arrows := 4
  circle := fun _ =>
    ↑[tail (0 : Fin 4), head 3, tail 2, head 0, tail 1, head 2, tail 3, head 1]
  sign := ![1, 1, -1, -1]
  nodup := by decide
  mem_iff := by decide

/-- The Gauss diagram of the Hopf link with two crossings of sign `s`: each circle passes once
above and once below the other. -/
abbrev hopfDiagram (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[tail (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)), ↑[head (0 : Fin 2), tail 1]]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- Two arrows of sign `s` that cross each other on one circle.  No plane diagram has this Gauss
diagram, since in the plane every arrow meets an even number of others. -/
abbrev crossedDiagram (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), tail 1, head 0, head 1]
  sign := fun _ => s
  nodup := by decide
  mem_iff := by decide

/-- The empty Gauss diagram, on no circle. -/
abbrev emptyDiagram : GaussDiagramB 0 where
  arrows := 0
  circle := fun i => i.elim0
  sign := fun _ => 1
  nodup := fun i => i.elim0
  mem_iff := fun e => e.1.elim0

theorem trefoilDiagram_arrows (s : ℤˣ) : (trefoilDiagram s).arrows = 3 := rfl

theorem trefoilDiagram_writhe_pos : (trefoilDiagram 1).writhe = 3 := by decide

/-- The left trefoil, with three negative crossings, has writhe `-3`. -/
theorem trefoilDiagram_writhe_neg : (trefoilDiagram (-1)).writhe = -3 := by decide

theorem figureEightDiagram_writhe : figureEightDiagram.writhe = 0 := by decide

theorem hopfDiagram_writhe : (hopfDiagram 1).writhe = 2 := by decide

theorem unknotDiagram_writhe : unknotDiagram.writhe = 0 := by decide

theorem figureEightDiagram_length : (figureEightDiagram.circle 0).length = 8 := by decide

theorem hopfDiagram_length : ∀ i, ((hopfDiagram 1).circle i).length = 2 := by decide

/-- The cyclic word does not depend on where one starts to read it. -/
theorem trefoilDiagram_circle_rotate :
    (trefoilDiagram 1).circle 0 =
      ↑[tail (2 : Fin 3), head 0, tail 1, head 2, tail 0, head 1] := by
  decide

/-- Reading a circle backwards gives another cyclic word. -/
theorem trefoilDiagram_circle_ne_reverse :
    (trefoilDiagram 1).circle 0 ≠
      ↑[head (2 : Fin 3), tail 1, head 0, tail 2, head 1, tail 0] := by
  decide

theorem tail_ne_head {m : ℕ} (a b : Fin m) : tail a ≠ head b := by
  simp [tail, head]

theorem tail_injective {m : ℕ} : Function.Injective (tail : Fin m → Fin m × Bool) :=
  fun a b h => by simpa [tail] using h

theorem head_injective {m : ℕ} : Function.Injective (head : Fin m → Fin m × Bool) :=
  fun a b h => by simpa [head] using h

/-- Every arrow end is the tail or the head of an arrow. -/
theorem eq_tail_or_eq_head {m : ℕ} (e : Fin m × Bool) : e = tail e.1 ∨ e = head e.1 := by
  rcases e with ⟨a, _ | _⟩ <;> simp [tail, head]

/-- Every arrow end lies on some circle. -/
theorem exists_mem_circle (D : GaussDiagramB n) (e : Fin D.arrows × Bool) :
    ∃ i, e ∈ D.circle i := by
  obtain ⟨k, hk⟩ := D.mem_iff e
  exact ⟨k, (hk k).2 rfl⟩

/-- An arrow end does not lie on two circles. -/
theorem circle_unique (D : GaussDiagramB n) (e : Fin D.arrows × Bool) {i j : Fin n}
    (hi : e ∈ D.circle i) (hj : e ∈ D.circle j) : i = j := by
  obtain ⟨k, hk⟩ := D.mem_iff e
  rw [(hk i).1 hi, (hk j).1 hj]

/-- An arrow end occurs at most once on a circle. -/
theorem count_le_one (D : GaussDiagramB n) (i : Fin n) (e : Fin D.arrows × Bool) :
    (D.circle i).toMultiset.count e ≤ 1 := by
  have h := D.nodup i
  revert h
  refine Quotient.inductionOn' (D.circle i) fun l h => ?_
  rw [Cycle.mk''_eq_coe, Cycle.coe_toMultiset]
  exact Multiset.nodup_iff_count_le_one.1 (Multiset.coe_nodup.2 (Cycle.nodup_coe_iff.1 h)) e

/-- Each arrow end occurs exactly once on the circles taken together. -/
theorem sum_toMultiset (D : GaussDiagramB n) :
    ∑ i, (D.circle i).toMultiset = (Finset.univ : Finset (Fin D.arrows × Bool)).val := by
  classical
  ext e
  rw [Multiset.count_sum', Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ e)]
  obtain ⟨k, hk⟩ := D.mem_iff e
  rw [Finset.sum_eq_single k]
  · have hmem : e ∈ D.circle k := (hk k).2 rfl
    have h1 := D.count_le_one k e
    have h2 : 0 < (D.circle k).toMultiset.count e := by
      rw [Multiset.count_pos]
      revert hmem
      refine Quotient.inductionOn' (D.circle k) fun l hl => ?_
      exact hl
    omega
  · intro j _ hj
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hj
    apply (hk j).1
    revert hmem
    refine Quotient.inductionOn' (D.circle j) fun l hl => ?_
    exact hl
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The circles carry twice as many arrow ends as there are arrows. -/
theorem sum_length (D : GaussDiagramB n) : ∑ i, (D.circle i).length = 2 * D.arrows := by
  have h := congrArg Multiset.card D.sum_toMultiset
  rw [Multiset.card_sum] at h
  simp only [Cycle.card_toMultiset] at h
  rw [h]
  change Fintype.card (Fin D.arrows × Bool) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- On one circle this is the notion of the source: a circle with `2 * arrows` points on it. -/
theorem length_of_knot (D : GaussDiagramB 1) : (D.circle 0).length = 2 * D.arrows := by
  have h := D.sum_length
  simpa using h

/-- On one circle every arrow end lies on that circle. -/
theorem mem_of_knot (D : GaussDiagramB 1) (e : Fin D.arrows × Bool) : e ∈ D.circle 0 := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle e
  have : i = 0 := Subsingleton.elim _ _
  rwa [this] at hi

/-- A diagram on no circle has no arrow. -/
theorem arrows_of_no_circle (D : GaussDiagramB 0) : D.arrows = 0 := by
  have h := D.sum_length
  simpa using h.symm

/-- No Gauss diagram on one circle has a single arrow end: a word of odd length is not the word
of a Gauss diagram. -/
theorem length_ne_one (D : GaussDiagramB 1) : (D.circle 0).length ≠ 1 := by
  rw [D.length_of_knot]
  omega

/-! ### The writhe -/

/-- The writhe counts the positive arrows minus the negative ones. -/
theorem writhe_eq_card_sub_card (D : GaussDiagramB n) :
    D.writhe = ((Finset.univ.filter fun a => D.sign a = 1).card : ℤ) -
      (Finset.univ.filter fun a => D.sign a = -1).card := by
  unfold writhe
  have h : ∀ a, (D.sign a : ℤ) =
      (if D.sign a = 1 then 1 else 0) - if D.sign a = -1 then 1 else 0 := by
    intro a
    rcases Int.units_eq_one_or (D.sign a) with h | h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib]
  simp [Finset.sum_boole]

/-- The writhe is at most the number of arrows in absolute value. -/
theorem abs_writhe_le (D : GaussDiagramB n) : |D.writhe| ≤ D.arrows := by
  unfold writhe
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ a ∈ (Finset.univ : Finset (Fin D.arrows)), |(D.sign a : ℤ)| = 1 := by
    intro a _
    rcases Int.units_eq_one_or (D.sign a) with h | h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl h]
  simp

/-- The writhe has the parity of the number of arrows. -/
theorem even_writhe_add_arrows (D : GaussDiagramB n) : Even (D.writhe + D.arrows) := by
  have h : D.writhe + D.arrows = ∑ a : Fin D.arrows, ((D.sign a : ℤ) + 1) := by
    unfold writhe
    rw [Finset.sum_add_distrib]
    simp
  rw [h]
  refine Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun a _ => ?_
  rcases Int.units_eq_one_or (D.sign a) with h | h <;> rw [h] <;> decide

/-- Changing the sign of every arrow, as passing to the mirror image does, changes the sign of
the writhe. -/
theorem writhe_eq_neg_of_sign_eq_neg (D D' : GaussDiagramB n) (h : D.arrows = D'.arrows)
    (hs : ∀ a, D'.sign (Fin.cast h a) = -D.sign a) : D'.writhe = -D.writhe := by
  unfold writhe
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (finCongr h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finCongr_apply, hs]
  simp

/-- The writhe of a diagram in which every arrow has the sign `s` is `s` times the number of
arrows. -/
theorem writhe_of_sign_eq (D : GaussDiagramB n) (s : ℤˣ) (hs : ∀ a, D.sign a = s) :
    D.writhe = s * D.arrows := by
  unfold writhe
  rw [Finset.sum_congr rfl fun a _ => by rw [hs a]]
  simp [mul_comm]

/-- Along the circles every arrow is met twice, at its tail and at its head: the signs met there
add up to twice the writhe. -/
theorem sum_sign_circle (D : GaussDiagramB n) :
    ∑ i, ((D.circle i).toMultiset.map fun e => (D.sign e.1 : ℤ)).sum = 2 * D.writhe := by
  have h := congrArg (fun s : Multiset (Fin D.arrows × Bool) =>
    (s.map fun e => (D.sign e.1 : ℤ)).sum) D.sum_toMultiset
  have h1 : ∀ (s : Finset (Fin n)) (m : Fin n → Multiset (Fin D.arrows × Bool)),
      ((∑ i ∈ s, m i).map fun e => (D.sign e.1 : ℤ)).sum =
        ∑ i ∈ s, ((m i).map fun e => (D.sign e.1 : ℤ)).sum := by
    intro s m
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih]
  rw [← h1, h]
  change ∑ e : Fin D.arrows × Bool, (D.sign e.1 : ℤ) = _
  rw [Fintype.sum_prod_type]
  unfold writhe
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [two_mul]

/-! ### Renumbering the arrows -/

/-- The Gauss diagram `D` with its arrows renumbered by the permutation `σ`: the arrow `a` of `D`
is the arrow `σ a` of the new diagram, with the same ends on the circles and the same sign. -/
def relabel (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) : GaussDiagramB n where
  arrows := D.arrows
  circle i := (D.circle i).map (Prod.map σ id)
  nodup i := by
    have h := D.nodup i
    revert h
    refine Quotient.inductionOn' (D.circle i) fun l h => ?_
    exact Cycle.nodup_coe_iff.2
      ((Cycle.nodup_coe_iff.1 h).map (Function.Injective.prodMap σ.injective Function.injective_id))
  mem_iff e := by
    obtain ⟨i, hi⟩ := D.mem_iff (σ.symm e.1, e.2)
    refine ⟨i, fun j => ?_⟩
    rw [← hi j, Cycle.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨_, h, by simp⟩
  sign a := D.sign (σ.symm a)

theorem relabel_arrows (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) :
    (D.relabel σ).arrows = D.arrows := rfl

/-- The end `(a, b)` of `D` becomes the end `(σ a, b)` of the renumbered diagram, on the same
circle. -/
theorem mem_circle_relabel_iff (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) (i : Fin n)
    (a : Fin D.arrows) (b : Bool) : (σ a, b) ∈ (D.relabel σ).circle i ↔ (a, b) ∈ D.circle i := by
  change (σ a, b) ∈ (D.circle i).map (Prod.map σ id) ↔ _
  rw [Cycle.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, rfl⟩

/-- The renumbered arrow keeps its sign. -/
theorem sign_relabel (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) (a : Fin D.arrows) :
    (D.relabel σ).sign (σ a) = D.sign a := by
  change D.sign (σ.symm (σ a)) = D.sign a
  rw [Equiv.symm_apply_apply]

/-- The writhe does not depend on the numbering of the arrows. -/
theorem writhe_relabel (D : GaussDiagramB n) (σ : Equiv.Perm (Fin D.arrows)) :
    (D.relabel σ).writhe = D.writhe := by
  change ∑ a : Fin D.arrows, (D.sign (σ.symm a) : ℤ) = ∑ a : Fin D.arrows, (D.sign a : ℤ)
  exact Equiv.sum_comp σ.symm fun a => (D.sign a : ℤ)

/-- Renumbering by the identity changes nothing. -/
theorem relabel_refl (D : GaussDiagramB n) : D.relabel (Equiv.refl _) = D := by
  obtain ⟨m, c, hn, hm, s⟩ := D
  simp only [relabel, mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, rfl⟩
  funext i
  change (c i).map (Prod.map id id) = c i
  rw [Prod.map_id]
  exact Quotient.inductionOn' (c i) fun l => by
    change Cycle.map id (↑l : Cycle (Fin m × Bool)) = ↑l
    rw [Cycle.map_coe, List.map_id]

/-- The numbering of the arrows is part of the data: exchanging the names of two arrows of the
trefoil diagram gives another Gauss diagram. -/
theorem trefoilDiagram_relabel_ne :
    (trefoilDiagram 1).relabel (Equiv.swap 0 1) ≠ trefoilDiagram 1 := by
  intro h
  have h' := congrArg
    (fun D : GaussDiagramB 1 => (⟨D.arrows, D.circle 0⟩ : Σ m, Cycle (Fin m × Bool))) h
  revert h'
  decide

end GaussDiagramB
