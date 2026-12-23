import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# Cycle counts and closed curves

`Canon.Diagram.Basic` counts the circles of a smoothing through the cycles of a permutation of the
darts, `Canon.Lemmas.StateCircles.Basic` through the classes of an equivalence relation. This file
proves that the two counts agree, so that the abstract lemmas on closed curves apply to diagrams.

* `Diagram.numCycles_mul_eq`: for involutions `α`, `τ` without fixed points the permutation
  `τ α` has twice as many cycles as `circleSetoid α τ` has classes
  (from `StateCircles.card_sameCycle_quotient` in `Canon.Lemmas.StateCircles.TwoCycles`).
* `Diagram.PD.numCircles_eq`, `Diagram.PD.numComponents_eq`: the circles of a state and the
  components of a diagram, as numbers of closed curves.
* `Diagram.PD.isSmoothingPair`, `Diagram.PD.smooth_eq_statePairing`: the two smoothings of a
  diagram in the language of `StateCircles`.
* `Diagram.PD.out_smooth`, `Diagram.PD.sign_eq_one_iff`, `Diagram.PD.sign_eq_neg_one_iff`: the
  smoothing that respects an orientation at a crossing is the `A`-smoothing when the local writhe
  is `1` and the `B`-smoothing when it is `-1`.
-/

open Equiv

namespace Diagram

open StateCircles

/-- For involutions `α`, `τ` without fixed points, `τ α` has twice as many cycles as the smoothing
has closed curves. -/
theorem numCycles_mul_eq {H : Type*} [Fintype H] [DecidableEq H] {α τ : Equiv.Perm H}
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) :
    numCycles (τ * α) = 2 * numCircles α τ := by
  rw [numCycles_eq_natCard, card_sameCycle_quotient hα hαf hτ hτf]

namespace PD

/-- A smoothing never joins a dart to itself. -/
theorem smooth_ne (D : PD) (s : D.State) (d : D.Dart) : D.smooth s d ≠ d := by
  have h : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
  unfold smooth
  split
  · intro h'; exact (h d.2).1 (congrArg Prod.snd h')
  · intro h'; exact (h d.2).2 (congrArg Prod.snd h')

/-- The circles of a state, counted through cycles of a permutation, are the closed curves of
the smoothing together with the components without crossings. -/
theorem numCircles_eq (D : PD) (s : D.State) :
    D.numCircles s = StateCircles.numCircles D.edge (D.smooth s) + D.loops := by
  have h := numCycles_mul_eq (α := D.edgePerm) (τ := D.smoothPerm s) D.edge_edge D.edge_ne
    (D.smooth_involutive s) (D.smooth_ne s)
  unfold numCircles
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- The components of the link of a diagram are the closed curves obtained by passing straight
through every crossing, together with the components without crossings. -/
theorem numComponents_eq (D : PD) :
    D.numComponentsB = StateCircles.numCircles D.edge D.opp + D.loops := by
  have h := numCycles_mul_eq (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge D.edge_ne
    D.opp_opp D.opp_ne
  unfold numComponentsB
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- The smoothing of a dart only depends on the value of the state at its crossing. -/
theorem smooth_apply (D : PD) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c then i + 1 else i - 1) := by
  unfold smooth
  rw [isOver_eq]
  split <;> rfl

/-- The two smoothings of a crossing never send a dart to the same dart. -/
theorem smooth_false_ne_smooth_true (D : PD) (d : D.Dart) :
    D.smooth (fun _ => false) d ≠ D.smooth (fun _ => true) d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) ≠
        (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) := by decide
  obtain ⟨c, i⟩ := d
  rw [smooth_apply, smooth_apply]
  intro h'
  exact h (D.oddOver c) i (congrArg Prod.snd h')

/-- Applying the two smoothings of a crossing one after the other passes to the opposite dart. -/
theorem smooth_false_smooth_true (D : PD) (d : D.Dart) :
    D.smooth (fun _ => false) (D.smooth (fun _ => true) d) = D.opp d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      (if (decide ((if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) = 1 ∨
            (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) = 3) == b) = false
        then (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) + 1
        else (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) - 1) = i + 2 := by
    decide
  obtain ⟨c, i⟩ := d
  rw [smooth_apply, smooth_apply]
  exact Prod.ext rfl (h (D.oddOver c) i)

/-- The two smoothings of a crossing, applied in the other order, also pass to the opposite
dart. -/
theorem smooth_true_smooth_false (D : PD) (d : D.Dart) :
    D.smooth (fun _ => true) (D.smooth (fun _ => false) d) = D.opp d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      (if (decide ((if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) = 1 ∨
            (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) = 3) == b) = true
        then (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) + 1
        else (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) - 1) = i + 2 := by
    decide
  obtain ⟨c, i⟩ := d
  rw [smooth_apply, smooth_apply]
  exact Prod.ext rfl (h (D.oddOver c) i)

/-- The `A`-smoothing and the `B`-smoothing of all crossings form a smoothing pair in the sense
of `StateCircles`, with the arcs of the diagram as edge involution. -/
theorem isSmoothingPair (D : PD) :
    StateCircles.IsSmoothingPair D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
      (Prod.fst : D.Dart → D.Crossing) where
  α_α := D.edge_edge
  α_ne := D.edge_ne
  a_a := D.smooth_involutive _
  a_ne := D.smooth_ne _
  b_b := D.smooth_involutive _
  b_ne := D.smooth_ne _
  a_b d := by rw [smooth_false_smooth_true, smooth_true_smooth_false]
  cr_a := D.smooth_fst _
  cr_b := D.smooth_fst _
  fibre := by
    have h : ∀ (b : Bool) (i j : ZMod 4), j = i ∨
        j = (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) ∨
        j = (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) ∨ j = i + 2 := by
      decide
    rintro ⟨c, i⟩ ⟨c', j⟩ hc
    obtain rfl : c' = c := hc
    rw [smooth_false_smooth_true, smooth_apply, smooth_apply]
    rcases h (D.oddOver c') i j with h | h | h | h
    · exact Or.inl (Prod.ext rfl h)
    · exact Or.inr (Or.inl (Prod.ext rfl h))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))

/-- The smoothing of a state uses the `A`-smoothing at the crossings where the state is `false`
and the `B`-smoothing elsewhere. -/
theorem smooth_eq_statePairing (D : PD) (s : D.State) :
    D.smooth s = StateCircles.statePairing (D.smooth fun _ => false) (D.smooth fun _ => true)
      (Prod.fst : D.Dart → D.Crossing) (Finset.univ.filter fun c => s c = false) := by
  funext d
  obtain ⟨c, i⟩ := d
  unfold StateCircles.statePairing
  by_cases h : s c = false
  · have hm : (c, i).1 ∈ Finset.univ.filter fun c => s c = false := by simpa using h
    rw [if_pos hm, smooth_apply, smooth_apply, h]
  · have hm : (c, i).1 ∉ Finset.univ.filter fun c => s c = false := by simpa using h
    have h' : s c = true := by simpa using h
    rw [if_neg hm, smooth_apply, smooth_apply, h']

/-- The local writhe of a crossing is `1` or `-1`. -/
theorem sign_eq_one_or (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = 1 ∨ D.sign o c = -1 := by
  unfold sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An orientation at the four darts of a crossing, and whether a smoothing joins an outgoing end
to an incoming end there: the smoothing `t` reverses the orientation exactly when the local writhe
is `1` and `t` is the `A`-smoothing, or the local writhe is `-1` and `t` is the `B`-smoothing. -/
theorem out_smooth (D : PD) (o : D.Orientation) (c : D.Crossing) (t : Bool) (i : ZMod 4) :
    o.out (D.smooth (fun _ => t) (c, i)) =
      (o.out (c, i) == (((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) == t)) := by
  have key : ∀ (x0 x1 b t : Bool) (i : ZMod 4),
      (fun j : ZMod 4 => if j = 0 then x0 else if j = 1 then x1 else if j = 2 then !x0 else !x1)
          (if (decide (i = 1 ∨ i = 3) == b) = t then i + 1 else i - 1) =
        ((fun j : ZMod 4 => if j = 0 then x0 else if j = 1 then x1 else if j = 2 then !x0 else !x1)
          i == (((x0 == x1) != b) == t)) := by decide
  have hf : ∀ j : ZMod 4, o.out (c, j) =
      (fun j : ZMod 4 => if j = 0 then o.out (c, 0) else if j = 1 then o.out (c, 1)
        else if j = 2 then !o.out (c, 0) else !o.out (c, 1)) j := by
    have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    intro j
    fin_cases j
    · rfl
    · rfl
    · exact h2
    · exact h3
  rw [smooth_apply, hf, hf i]
  exact key _ _ _ _ _

/-- At a crossing of local writhe `1` the `A`-smoothing joins outgoing ends to incoming ends, and
conversely. -/
theorem sign_eq_one_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = 1 ↔ ∀ i, o.out (D.smooth (fun _ => false) (c, i)) = !o.out (c, i) := by
  unfold sign
  constructor
  · intro h i
    have hb : ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = true := by
      by_contra hb
      rw [if_neg hb] at h
      exact absurd h (by decide)
    rw [out_smooth, hb]
    cases o.out (c, i) <;> rfl
  · intro h
    have h0 := h 0
    rw [out_smooth] at h0
    have hb : ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = true := by
      revert h0
      cases o.out (c, 0) <;> cases ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) <;> simp
    rw [if_pos hb]

/-- At a crossing of local writhe `-1` the `B`-smoothing joins outgoing ends to incoming ends,
and conversely. -/
theorem sign_eq_neg_one_iff (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = -1 ↔ ∀ i, o.out (D.smooth (fun _ => true) (c, i)) = !o.out (c, i) := by
  unfold sign
  constructor
  · intro h i
    have hb : ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = false := by
      by_contra hb
      rw [if_pos (by simpa using hb)] at h
      exact absurd h (by decide)
    rw [out_smooth, hb]
    cases o.out (c, i) <;> rfl
  · intro h
    have h0 := h 0
    rw [out_smooth] at h0
    have hb : ¬ ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = true := by
      revert h0
      cases o.out (c, 0) <;> cases ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) <;> simp
    rw [if_neg hb]

/-- At a crossing of local writhe `1` the `B`-smoothing joins outgoing ends to outgoing ends and
incoming ends to incoming ends. -/
theorem out_smooth_true_of_sign_eq_one (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = 1) (i : ZMod 4) :
    o.out (D.smooth (fun _ => true) (c, i)) = o.out (c, i) := by
  unfold sign at h
  have hb : ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = true := by
    by_contra hb
    rw [if_neg hb] at h
    exact absurd h (by decide)
  rw [out_smooth, hb]
  cases o.out (c, i) <;> rfl

/-- At a crossing of local writhe `-1` the `A`-smoothing joins outgoing ends to outgoing ends and
incoming ends to incoming ends. -/
theorem out_smooth_false_of_sign_eq_neg_one (D : PD) (o : D.Orientation) (c : D.Crossing)
    (h : D.sign o c = -1) (i : ZMod 4) :
    o.out (D.smooth (fun _ => false) (c, i)) = o.out (c, i) := by
  unfold sign at h
  have hb : ((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) = false := by
    by_contra hb
    rw [if_pos (by simpa using hb)] at h
    exact absurd h (by decide)
  rw [out_smooth, hb]
  cases o.out (c, i) <;> rfl

end PD

end Diagram

namespace LinkPoly

open Diagram

/-- Every crossing of an oriented diagram is positive or negative, so the numbers of positive
and of negative crossings add up to the number of crossings. -/
theorem card_sign_add_card_sign (D : PD) (o : D.Orientation) :
    (Finset.univ.filter fun c => D.sign o c = 1).card +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings := by
  have h : (Finset.univ.filter fun c => D.sign o c = -1) =
      Finset.univ.filter fun c => ¬ D.sign o c = 1 := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h h'; rw [h] at h'; exact absurd h' (by decide)
    · intro h; exact (D.sign_eq_one_or o c).resolve_left h
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

end LinkPoly
