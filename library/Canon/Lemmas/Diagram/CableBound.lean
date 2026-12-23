/-
Crossings and all-A circles of the blackboard cables with fewer copies.
-/
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.Component

/-!
# Crossings and circles of the cables with fewer copies

For numbers of copies `m i ≤ N` of the parity of `N`, the number of crossings plus twice the
number of circles of the all-`A` state of the cable `D.cable m` is at most that of the cable with
`N` copies of every component, and smaller unless `m` is constantly `N`.

* `Diagram.PD.numCrossings_cable_add_le`, `Diagram.PD.numCrossings_cable_add_lt`.

The proof has three parts: the count of the curves of the all-`A` state of the cable through its
crossings (`Diagram.PD.numCycles_cable_le`, from the model-free count
`StateCircles.Cable.card_cycles_weighted_le`), the count of the crossings
(`Diagram.PD.sum_strandMult_mul_add_le`), and the count of the components without crossings
(`Diagram.PD.loops_cable_le`): a component all of whose crossings are removed gives such
components of the cable, and these are paid for by its darts, the free darts.
-/

namespace Diagram

namespace PD

open StateCircles

/-- A crossing is kept in a cable exactly when the strand through a dart at it and the other
strand through it are both drawn at least once. -/
theorem inCable_iff_strandMult (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.InCable m d.1 ↔
      0 < D.strandMult m d ∧ 0 < D.strandMult m (D.smooth (fun _ => false) d) := by
  rw [strandMult_smooth]
  obtain ⟨c, i⟩ := d
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h1 : D.rot (c, 0) = (c, 1) := rfl
  have h2 : D.rot (c, 1) = (c, 2) := rfl
  have h3 : D.rot (c, 2) = (c, 3) := rfl
  have h4 : D.rot (c, 3) = (c, 0) := rfl
  unfold InCable
  rcases hi i with rfl | rfl | rfl | rfl
  · rw [h1]
  · rw [h2, e2]
    exact and_comm
  · rw [h3, e2, e3]
  · rw [h4, e3]
    exact and_comm

/-- The number of copies of a strand does not change along the strand. -/
theorem strandMult_iterate_strandStep (D : PD) (m : D.Component → ℕ) (d : D.Dart) (i : ℕ) :
    D.strandMult m (D.strandStep^[i] d) = D.strandMult m d := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', strandStep, strandMult_opp, strandMult_edge, ih]

/-- Crossing a crossing and turning at it by the two smoothings in turn is one step along a
strand. -/
theorem smooth_smooth_edge_eq_strandStep (D : PD) :
    (fun e => D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.edge e))) = D.strandStep := by
  funext e
  rw [smooth_false_smooth_true]
  rfl


/-- A dart of a component that is drawn at least once in the cable and all of whose crossings
are removed, because the other strands through them are not drawn. -/
def IsFreeDart (D : PD) (m : D.Component → ℕ) (d : D.Dart) : Prop :=
  (∀ d' : D.Dart, D.componentOf d' = D.componentOf d → ¬ D.InCable m d'.1) ∧
    0 < D.strandMult m d

/-- The other end of the arc at a free dart is a free dart. -/
theorem isFreeDart_edge (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.IsFreeDart m (D.edge d) ↔ D.IsFreeDart m d := by
  unfold IsFreeDart
  rw [componentOf_edge, strandMult_edge]

/-- The dart opposite to a free dart is a free dart. -/
theorem isFreeDart_opp (D : PD) (m : D.Component → ℕ) (d : D.Dart) :
    D.IsFreeDart m (D.opp d) ↔ D.IsFreeDart m d := by
  unfold IsFreeDart
  rw [componentOf_opp, strandMult_opp]

/-- The other strand through the crossing of a free dart is not drawn. -/
theorem IsFreeDart.strandMult_smooth_eq_zero {D : PD} {m : D.Component → ℕ} {d : D.Dart}
    (hd : D.IsFreeDart m d) : D.strandMult m (D.smooth (fun _ => false) d) = 0 := by
  by_contra h1
  exact hd.1 d rfl ((D.inCable_iff_strandMult m d).2 ⟨hd.2, Nat.pos_of_ne_zero h1⟩)

open Classical in
/-- **The curves of the all-`A` state of a cable with fewer copies.**  The count of
`StateCircles.Cable.card_cycles_weighted_le` and of its strict form, for the blackboard cable of
a link diagram: the bound improves by `4` when some strand is drawn fewer than `N` times. -/
theorem numCycles_cable_le (D : PD) (N : ℕ) (m : D.Component → ℕ) (hm : ∀ i, m i ≤ N)
    (hpar : ∀ i, Even (N - m i)) :
    2 * numCycles ((D.cable m).smoothPerm (fun _ => false) * (D.cable m).edgePerm) +
        (∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d) * N +
        (if ∃ d, D.strandMult m d < N then 4 else 0) ≤
      2 * (numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) * N) +
        ∑ d, D.strandMult m d * (N - D.strandMult m (D.smooth (fun _ => false) d)) := by
  have h := D.isBase
  have hw := D.isWeight_strandMult m N hm hpar
  have hΦ : ∀ x, (D.cableCoord m x).2.1 < D.strandMult m (D.cableCoord m x).1 ∧
      (D.cableCoord m x).2.2 <
        D.strandMult m (D.smooth (fun _ => false) (D.cableCoord m x).1) :=
    fun x => (D.mem_range_cableCoord m _).1 ⟨x, rfl⟩
  have hΦsurj : ∀ d r s, r < D.strandMult m d →
      s < D.strandMult m (D.smooth (fun _ => false) d) → ∃ x, D.cableCoord m x = (d, r, s) :=
    fun d r s hr hs => (D.mem_range_cableCoord m (d, r, s)).2 ⟨hr, hs⟩
  have hp : ∀ x, D.cableCoord m ((D.cable m).smoothPerm (fun _ => false) x) =
      (D.smooth (fun _ => false) (D.cableCoord m x).1, (D.cableCoord m x).2.2,
        (D.cableCoord m x).2.1) := D.cableCoord_smooth_false m
  have he : ∀ x, (D.cableCoord m x).2.2 ≠ 0 → D.cableCoord m ((D.cable m).edgePerm x) =
      (D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.cableCoord m x).1),
        D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1,
        D.strandMult m (D.smooth (fun _ => false) (D.cableCoord m x).1) -
          (D.cableCoord m x).2.2) := by
    intro x hx
    rw [smooth_false_smooth_true]
    exact D.cableCoord_edge_of_ne_zero m x hx
  have he' : ∀ x, (D.cableCoord m x).2.2 = 0 → D.cableCoord m ((D.cable m).edgePerm x) =
      (D.nextInCable m (D.cableCoord m x).1,
        (if (!D.isOver (D.cableCoord m x).1) = !D.isOver (D.nextInCable m (D.cableCoord m x).1)
          then D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1
          else (D.cableCoord m x).2.1), 0) := by
    intro x hx
    have h1 := D.cableCoord_edge_of_eq_zero m x hx
    refine h1.trans ?_
    congr 2
    exact if_congr (by rw [Bool.not_inj_iff]) rfl rfl
  have hnext : ∀ d, 0 < D.strandMult m d →
      0 < D.strandMult m (D.smooth (fun _ => false) d) →
      ∃ j, (∀ i < j, D.strandMult m (D.smooth (fun _ => false) (D.edge
          ((fun e => D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.edge e)))^[i] d))) =
            0) ∧
        0 < D.strandMult m (D.smooth (fun _ => false) (D.edge
          ((fun e => D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.edge e)))^[j] d))) ∧
        D.nextInCable m d = D.edge
          ((fun e => D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.edge e)))^[j] d) := by
    intro d h1 h2
    rw [smooth_smooth_edge_eq_strandStep]
    obtain ⟨j, -, hj1, hj2, hj3⟩ := D.nextInCable_spec m d
      ((D.inCable_iff_strandMult m d).2 ⟨h1, h2⟩)
    refine ⟨j, fun i hi => ?_, ?_, hj3⟩
    · have h3 := hj1 i hi
      rw [inCable_iff_strandMult, strandMult_edge, strandMult_iterate_strandStep] at h3
      by_contra h4
      exact h3 ⟨h1, Nat.pos_of_ne_zero h4⟩
    · exact ((D.inCable_iff_strandMult m _).1 hj2).2
  have hPα : ∀ d, D.IsFreeDart m (D.edge d) ↔ D.IsFreeDart m d := D.isFreeDart_edge m
  have hPab : ∀ d, D.IsFreeDart m (D.smooth (fun _ => false) (D.smooth (fun _ => true) d)) ↔
      D.IsFreeDart m d := by
    intro d
    rw [smooth_false_smooth_true]
    exact D.isFreeDart_opp m d
  have hPw : ∀ d, D.IsFreeDart m d → D.strandMult m (D.smooth (fun _ => false) d) = 0 :=
    fun d hd => hd.strandMult_smooth_eq_zero
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  have hbase : Cable.baseStepPerm h = D.smoothPerm (fun _ => false) * D.edgePerm := rfl
  rw [← hbase]
  split_ifs with hlt
  · exact Cable.card_cycles_weighted_lt h hw (D.cable m).edgePerm
      ((D.cable m).smoothPerm fun _ => false) (D.cableCoord m) (D.nextInCable m)
      (D.cableCoord_injective m) hΦ hΦsurj hp he he' hnext (D.IsFreeDart m) hPα hPab hPw hlt
  · exact Cable.card_cycles_weighted_le h hw (D.cable m).edgePerm
      ((D.cable m).smoothPerm fun _ => false) (D.cableCoord m) (D.nextInCable m)
      (D.cableCoord_injective m) hΦ hΦsurj hp he he' hnext (D.IsFreeDart m) hPα hPab hPw


/-- The sum over the darts that bounds the curves of a cable with fewer copies, together with
twice the number of crossings of the cable, is at most twice the number of crossings of the cable
with `N` copies of every component. -/
theorem sum_strandMult_mul_add_le (D : PD) (N : ℕ) (m : D.Component → ℕ) (hm : ∀ i, m i ≤ N) :
    ∑ d, D.strandMult m d * (N - D.strandMult m (D.smooth (fun _ => false) d)) +
        2 * (D.cable m).numCrossings ≤ 2 * (N * N * D.numCrossings) := by
  have hE : (D.cable m).numCrossings =
      ∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0) := rfl
  have hN : 2 * (N * N * D.numCrossings) = ∑ _c : D.Crossing, 2 * (N * N) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hE, hN, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have h4 : ∀ g : ZMod 4 → ℕ, ∑ i : ZMod 4, g i = g 0 + g 1 + g 2 + g 3 :=
    fun g => Fin.sum_univ_four g
  rw [h4]
  simp only [strandMult_smooth]
  have h1 : D.rot (c, 0) = (c, 1) := rfl
  have h2 : D.rot (c, 1) = (c, 2) := rfl
  have h3 : D.rot (c, 2) = (c, 3) := rfl
  have h0 : D.rot (c, 3) = (c, 0) := rfl
  rw [h1, h2, h3, h0, D.strandMult_two m c, D.strandMult_three m c]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (hm (D.componentOf (c, 0)))
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (hm (D.componentOf (c, 1)))
  have hx : D.strandMult m (c, 0) = m (D.componentOf (c, 0)) := rfl
  have hy : D.strandMult m (c, 1) = m (D.componentOf (c, 1)) := rfl
  rw [hx, hy]
  have e1 : N - m (D.componentOf (c, 0)) = p := by omega
  have e2 : N - m (D.componentOf (c, 1)) = q := by omega
  rw [e1, e2]
  have e3 : N * N = (m (D.componentOf (c, 0)) + p) * (m (D.componentOf (c, 1)) + q) := by
    rw [← hp, ← hq]
  rw [e3]
  nlinarith [Nat.zero_le (p * q)]


open Classical in
/-- **The components without crossings of a cable with fewer copies.**  Four times their number
is at most `4 N` times the number of such components of the diagram plus `N` times the number of
copies at the free darts; the bound improves by four times the number of missing copies of the
components without crossings of the diagram. -/
theorem loops_cable_le (D : PD) (N : ℕ) (m : D.Component → ℕ) (hm : ∀ i, m i ≤ N)
    (hpar : ∀ i, Even (N - m i)) :
    4 * (D.cable m).loops + 4 * ∑ k : Fin D.loops, (N - m (D.loopComponent k)) ≤
      4 * (N * D.loops) +
        (∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d) * N := by
  let F : D.Component → ℕ := fun i =>
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 then m i else 0
  have hsplit : (D.cable m).loops =
      ∑ q : Quotient D.componentSetoid, F (Sum.inl q) + ∑ k : Fin D.loops, F (Sum.inr k) :=
    Fintype.sum_sum_type (α₁ := Quotient D.componentSetoid) (α₂ := Fin D.loops) F
  have h2 : ∀ k : Fin D.loops, F (Sum.inr k) = m (D.loopComponent k) :=
    fun k => if_pos fun d h => absurd h Sum.inl_ne_inr
  have e2 : ∑ k : Fin D.loops, F (Sum.inr k) + ∑ k : Fin D.loops, (N - m (D.loopComponent k)) =
      N * D.loops := by
    rw [← Finset.sum_add_distrib]
    have h3 : ∀ k ∈ (Finset.univ : Finset (Fin D.loops)),
        F (Sum.inr k) + (N - m (D.loopComponent k)) = N := fun k _ => by
      rw [h2]
      exact Nat.add_sub_cancel' (hm _)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have e1 : 2 * ∑ q : Quotient D.componentSetoid, F (Sum.inl q) ≤
      ∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (D.IsFreeDart m))
      (fun d => Quotient.mk D.componentSetoid d), Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep q
    by_cases hc : ∀ d : D.Dart, D.componentOf d = D.componentOf d₀ → ¬ D.InCable m d.1
    · have hF : F (Sum.inl (Quotient.mk D.componentSetoid d₀)) = D.strandMult m d₀ := if_pos hc
      rw [hF]
      rcases Nat.eq_zero_or_pos (D.strandMult m d₀) with h0 | h0
      · rw [h0]
        exact Nat.zero_le _
      · have hfree : D.IsFreeDart m d₀ := ⟨hc, h0⟩
        have hfree' : D.IsFreeDart m (D.edge d₀) := (D.isFreeDart_edge m d₀).2 hfree
        have hsub : ({d₀, D.edge d₀} : Finset D.Dart) ⊆
            (Finset.univ.filter (D.IsFreeDart m)).filter fun d =>
              Quotient.mk D.componentSetoid d = Quotient.mk D.componentSetoid d₀ := by
          intro d hd
          rw [Finset.mem_insert, Finset.mem_singleton] at hd
          rw [Finset.mem_filter, Finset.mem_filter]
          rcases hd with rfl | rfl
          · exact ⟨⟨Finset.mem_univ _, hfree⟩, rfl⟩
          · exact ⟨⟨Finset.mem_univ _, hfree'⟩, Sum.inl_injective (D.componentOf_edge d₀)⟩
        refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
        rw [Finset.sum_pair (D.edge_ne d₀).symm, strandMult_edge]
        omega
    · have hF : F (Sum.inl (Quotient.mk D.componentSetoid d₀)) = 0 := if_neg hc
      rw [hF]
      exact Nat.zero_le _
  have e3 : 4 * ∑ q : Quotient D.componentSetoid, F (Sum.inl q) ≤
      (∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d) * N := by
    by_cases hN : 2 ≤ N
    · calc 4 * ∑ q : Quotient D.componentSetoid, F (Sum.inl q)
          = 2 * (2 * ∑ q : Quotient D.componentSetoid, F (Sum.inl q)) := by ring
        _ ≤ 2 * ∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d :=
          Nat.mul_le_mul_left 2 e1
        _ ≤ (∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d) * N := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hN
    · have hS0 : ∑ d ∈ Finset.univ.filter (D.IsFreeDart m), D.strandMult m d = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd' : D.IsFreeDart m d := (Finset.mem_filter.1 hd).2
        exfalso
        have h3 : m (D.componentOf (D.smooth (fun _ => false) d)) = 0 :=
          hd'.strandMult_smooth_eq_zero
        have h4 := hpar (D.componentOf (D.smooth (fun _ => false) d))
        rw [h3, Nat.sub_zero] at h4
        have h5 : D.strandMult m d ≤ N := hm _
        have h6 := hd'.2
        obtain ⟨r, hr⟩ := h4
        omega
      rw [hS0] at e1 ⊢
      rw [Nat.zero_mul]
      omega
  rw [hsplit]
  linarith


open Classical in
/-- **Crossings and all-`A` circles of a cable with fewer copies, with the gains.**  Twice the
number of crossings plus four times the number of circles of the all-`A` state of the cable is
at most the same count for `N` copies of every component; the bound improves by `4` when some
strand is drawn fewer than `N` times, and by four times the number of missing copies of the
components without crossings. -/
theorem two_mul_numCrossings_cable_add_le (D : PD) (N : ℕ) (m : D.Component → ℕ)
    (hm : ∀ i, m i ≤ N) (hpar : ∀ i, Even (N - m i)) :
    2 * ((D.cable m).numCrossings + 2 * (D.cable m).numCircles (fun _ => false)) +
        (if ∃ d, D.strandMult m d < N then 4 else 0) +
        4 * ∑ k : Fin D.loops, (N - m (D.loopComponent k)) ≤
      2 * (N * N * D.numCrossings + 2 * (N * D.numCircles fun _ => false)) := by
  have hA := D.numCycles_cable_le N m hm hpar
  have hB := D.sum_strandMult_mul_add_le N m hm
  have hC := D.loops_cable_le N m hm hpar
  have n1 := D.numCycles_smoothPerm_mul fun _ => false
  have n2 := (D.cable m).numCycles_smoothPerm_mul fun _ => false
  have n1' : 2 * (N * D.numCircles fun _ => false) =
      numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) * N + 2 * (N * D.loops) :=
    calc 2 * (N * D.numCircles fun _ => false) = N * (2 * D.numCircles fun _ => false) := by ring
      _ = N * (numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) + 2 * D.loops) := by
        rw [n1]
      _ = numCycles (D.smoothPerm (fun _ => false) * D.edgePerm) * N + 2 * (N * D.loops) := by
        ring
  linarith

/-- **Crossings and all-`A` circles of a cable with fewer copies.**  If every component is drawn
at most `N` times, and a number of times of the parity of `N`, then the number of crossings of the
cable plus twice the number of circles of its all-`A` state is at most `N ^ 2` times the number
of crossings of the diagram plus `2 N` times the number of circles of its all-`A` state. -/
theorem numCrossings_cable_add_le (D : PD) (N : ℕ) (m : D.Component → ℕ)
    (hm : ∀ i, m i ≤ N) (hpar : ∀ i, Even (N - m i)) :
    (D.cable m).numCrossings + 2 * (D.cable m).numCircles (fun _ => false) ≤
      N * N * D.numCrossings + 2 * (N * D.numCircles fun _ => false) := by
  have h := D.two_mul_numCrossings_cable_add_le N m hm hpar
  omega

/-- **Crossings and all-`A` circles of a cable with fewer copies, strict form.**  In the
situation of `Diagram.PD.numCrossings_cable_add_le`, the inequality is strict unless every
component is drawn exactly `N` times. -/
theorem numCrossings_cable_add_lt (D : PD) (N : ℕ) (m : D.Component → ℕ)
    (hm : ∀ i, m i ≤ N) (hpar : ∀ i, Even (N - m i)) (hne : m ≠ fun _ => N) :
    (D.cable m).numCrossings + 2 * (D.cable m).numCircles (fun _ => false) <
      N * N * D.numCrossings + 2 * (N * D.numCircles fun _ => false) := by
  classical
  have h := D.two_mul_numCrossings_cable_add_le N m hm hpar
  by_cases hlt : ∃ d, D.strandMult m d < N
  · rw [if_pos hlt] at h
    omega
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : m i < N := lt_of_le_of_ne (hm i) hi
    rcases D.exists_eq_componentOf_or_loopComponent i with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · exact absurd ⟨d, hi'⟩ hlt
    · have h1 : N - m (D.loopComponent k) ≤ ∑ k : Fin D.loops, (N - m (D.loopComponent k)) :=
        Finset.single_le_sum (f := fun k : Fin D.loops => N - m (D.loopComponent k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega

end PD

end Diagram
