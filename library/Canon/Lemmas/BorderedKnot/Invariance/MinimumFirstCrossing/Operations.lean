/-
The operations of a crossing and a leftmost minimum away from it agree on letters.
-/
import Canon.Lemmas.BorderedKnot.BoxSteps
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.ShortProducts
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Legs
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Shifted

/-!
# The operations of a crossing and a leftmost minimum away from it

On letters with partners the minimum below a crossing at `d + 2` and the crossing at `d` below the
minimum have the same operations: letters with nothing at the legs go through the crossing and
then through the loop of the minimum, and letters at the legs pass the crossing one by one and
spell a path of the minimum.  Neither product reads more than three of them.

## Main results

* `BorderedKnot.minimumBelowCrossing_op`: the operations agree.
* `BorderedKnot.minimumBelowCrossing_op_length`, `BorderedKnot.crossingBelowMinimum_op_length`:
  their lengths on letters.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations CrossingLocal MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

variable {m k d : ℕ} {S : Finset ℕ}

open Classical in
/-- When only single steps contribute, a box product feeds single outputs. -/
theorem DAOperations.box_op_of_single_step {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    (h : ∀ steps : List Y.Step, (steps.map fun s => s.1).flatten = as →
      Y.pathCoeff p.1.2 steps q.1.2 ≠ 0 → X.op p.1.1 (Y.outputsOf steps) q.1.1 ≠ 0 →
        steps.length = 1) :
    (X.box Y).op p as q = extend (fun b => X.op p.1.1 [b] q.1.1) (Y.op p.1.2 as q.1.2) := by
  suffices hsub : Function.support (boxTerm X Y p.1 as q.1) ⊆
      ↑((toFinsupp (Y.op p.1.2 as q.1.2)).support.image fun b => [(as, b, q.1.2)]) by
    rw [box_op_eq_finsum X p as q ((Finset.finite_toSet _).subset hsub),
      finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_image fun b _ b' _ e => by simpa using e]
    simp only [boxTerm, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, if_true, pathCoeff, mul_one]
    rfl
  intro steps hs
  rw [Function.mem_support, boxTerm] at hs
  split_ifs at hs with hfl
  · obtain ⟨hc, hop⟩ := smul_ne_zero_iff.1 hs
    obtain ⟨⟨u, b, z⟩, rfl⟩ := List.length_eq_one_iff.1 (h steps hfl hc hop)
    simp only [pathCoeff, mul_ite, mul_one, mul_zero] at hc
    split_ifs at hc with hz
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hfl
      subst hfl hz
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, Finsupp.mem_support_iff.2 hc, rfl⟩)
    · exact absurd rfl hc
  · exact absurd rfl hs

/-- The element of zero weight between two states is an idempotent, or there is none. -/
theorem ofData_zero {n l : ℕ} {T : Finset ℕ} (x y : IdemState n l) :
    (PureElement.ofData x y (fun _ => 0) ∅ : Option (PureElement n l T)) =
      if x = y then some (PureElement.idem x) else none := by
  split_ifs with h
  · subst h
    exact PureElement.ofData_eq rfl rfl rfl rfl
  · refine Option.eq_none_iff_forall_not_mem.2 fun p hp => h ?_
    obtain ⟨e1, e2, e3, -⟩ := PureElement.data_of_ofData (Option.mem_def.1 hp)
    rw [← e1, ← e2]
    refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
    have := abs_le.1 (p.min_le t)
    rw [show p.weight t = 0 from congrFun e3 t] at this
    omega

/-- A leftmost minimum does nothing without input. -/
theorem minimumFirstOp_nil {T T₂ : Finset ℕ} (x y : MinGen m k) :
    minimumFirstOp (S := T) T₂ x [] y = 0 :=
  firstMinimum_op_nil x y

/-- Elements at the legs between two generators of the minimum keep the state below it. -/
theorem belowMinimum_eq_of_atLegs {as : List (PureElement m k S)} {x y : MinGen m k}
    (hc : Composable x.1 as y.1) (h : ∀ a ∈ as, AtLegs a) :
    belowMinimum x.1 x.2 = belowMinimum y.1 y.2 := by
  refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
  have := abs_le.1 ((out_data hc rfl).1 t)
  rw [show MinimumQuotient.outWeight as t = 0 by
    simp only [MinimumQuotient.outWeight]
    split_ifs
    · rfl
    · exact List.sum_eq_zero fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact ((h b hb).2.1 _ (by omega)).1] at this
  omega

section

variable (hd : 1 ≤ d) (h12 : 1 ∈ S ↔ 2 ∉ S)
include hd

/-- A crossing away from the legs keeps their upward points. -/
theorem mem_image_swap_legs {t : ℕ} (ht : t ≤ 2) :
    t ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔ t ∈ S := by
  conv_lhs => rw [← Equiv.swap_apply_of_ne_of_ne (a := d + 2) (b := d + 2 + 1) (x := t)
    (by omega) (by omega)]
  exact (Equiv.injective _).mem_finset_image

/-- The side of the upward leg is that above the crossing. -/
theorem decide_two_image_swap :
    decide (2 ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1))) = decide (2 ∈ S) :=
  Bool.decide_congr (mem_image_swap_legs hd le_rfl)

omit hd in
/-- The boundary vertices of two corresponding states of the minimum agree. -/
theorem MinPast.ofState_eq {Y : CrossingState (m - 2) (k - 1) d} {w : MinGen m k}
    {X : CrossingState m k (d + 2)} {z : MinGen m k} (h : MinPast Y w X z) (r : Bool) :
    ofState r z.1.1 = ofState r w.1.1 := by
  have : 0 ∈ z.1.1 ↔ 0 ∈ w.1.1 := by
    rw [← h.below, ← h.above]
    show 0 ∈ X.corner.lowerState (d + 2) X.upper.1 ↔ _
    cases X.corner <;> simp [Corner.lowerState]
  simp only [MinimumVertex.ofState, this]

/-- Below a crossing at `3` with a west corner a generator of the minimum has two intervals among
the first three. -/
theorem MinPast.countFrom_west {Y : CrossingState (m - 2) (k - 1) d} {w : MinGen m k}
    {X : CrossingState m k (d + 2)} {z : MinGen m k} (h : MinPast Y w X z) (hd1 : d = 1)
    (hw : X.corner = .west) : countFrom X.upper.1 3 + 2 = k := by
  subst hd1
  obtain ⟨-, h1, h02⟩ := z.2
  obtain ⟨-, w1, -⟩ := w.2
  rw [← h.below] at h02
  rw [← h.above] at w1
  have hX : X.corner.Fits 3 X.upper.1 := X.2.2
  change 1 - 1 ∈ X.corner.lowerState 3 X.upper.1 ∨ 1 + 1 ∈ X.corner.lowerState 3 X.upper.1 at h02
  rw [hw] at h02 hX
  simp only [Corner.lowerState, Corner.Fits, Finset.mem_insert, Finset.mem_erase] at h02 hX
  have e0 := countFrom_eq_succ_add_ind X.upper.1 0
  have e1 := countFrom_eq_succ_add_ind X.upper.1 1
  have e2 := countFrom_eq_succ_add_ind X.upper.1 2
  simp only [zero_add, Nat.reduceAdd, countFrom_zero, X.upper.card] at e0 e1 e2
  rw [show ind X.upper.1 2 = 1 from if_pos hX.2] at e2
  rw [show ind X.upper.1 1 = 0 from if_neg w1] at e1
  rw [show ind X.upper.1 0 = 1 from if_pos (by simpa using h02)] at e0
  omega

include h12

/-- One leg is upward below the crossing as well. -/
theorem legs_image_swap :
    1 ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔
      2 ∉ S.image (Equiv.swap (d + 2) (d + 2 + 1)) := by
  rw [mem_image_swap_legs hd (by omega), mem_image_swap_legs hd le_rfl]
  exact h12

/-- On letters the steps read by a minimum below a crossing are one step, or all their outputs are
at the legs. -/
theorem minimumBelowCrossing_steps {p p' : (minimumBelowCrossing m k S d).Gen}
    (steps : List (positiveCrossing m k S (d + 2)).Step)
    (hop : (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
      (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op p.1.1
        ((positiveCrossing m k S (d + 2)).outputsOf steps) p'.1.1 ≠ 0) :
    (steps.length = 1 ∧ ∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ClearLegs b) ∨
      ∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ¬ ClearLegs b := by
  obtain ⟨c, hc', hclear⟩ | ⟨w, hp⟩ := clearLegs_or_isPath_of_op (legs_image_swap hd h12) hop
  · exact .inl ⟨by simpa [outputsOf] using congrArg List.length hc',
      by rw [hc']; simpa using hclear⟩
  · exact .inr fun b hb => not_clearLegs_of_isPath hp b hb

/-- Inputs with nothing at the legs go through the crossing and then through the loop. -/
theorem minimumBelowCrossing_op_clear (p p' : (minimumBelowCrossing m k S d).Gen)
    {as : List (PureElement m k S)} (ha : ∀ a ∈ as, ClearLegs a) :
    (minimumBelowCrossing m k S d).op p as p' =
      extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op p.1.1 [b] p'.1.1)
        ((positiveCrossing m k S (d + 2)).op p.1.2 as p'.1.2) :=
  box_op_of_single_step fun steps hfl hc hop => by
    obtain ⟨h, -⟩ | h := minimumBelowCrossing_steps hd h12 steps hop
    · exact h
    exfalso
    obtain ⟨h1, -, -, h4, -⟩ := steps_atLegs hd steps p.1.2 p'.1.2 as hfl
      (fun a h' => .inl (ha a h')) hc h
    rcases as with _ | ⟨a, as⟩
    · cases hs : (positiveCrossing m k S (d + 2)).outputsOf steps with
      | nil => rw [hs] at hop; exact hop (firstMinimum_op_nil _ _)
      | cons b l => rw [hs] at h4; cases h4
    · exact (h1 a (List.mem_cons_self ..)).1 (ha a (List.mem_cons_self ..))

/-- Letters at the legs pass the crossing and spell a path of the minimum; others give nothing
with them. -/
theorem minimumBelowCrossing_op_legs {p p' : (minimumBelowCrossing m k S d).Gen}
    {Y Y' : CrossingState (m - 2) (k - 1) d} {w w' : MinGen m k}
    (h : MinPast Y w p.1.2 p.1.1) (h' : MinPast Y' w' p'.1.2 p'.1.1)
    {as : List (PureElement m k S)} (hl : ∀ a ∈ as, ClearLegs a ∨ AtLegs a)
    (hleg : ∃ a ∈ as, AtLegs a) :
    (minimumBelowCrossing m k S d).op p as p' =
      if (∀ a ∈ as, AtLegs a) ∧ p'.1.2.corner = p.1.2.corner ∧ Composable w.1 as w'.1 ∧
          Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) w.1.1) as then
        ofOption (PureElement.ofData Y.lower Y'.lower (fun _ => 0) ∅)
      else 0 := by
  obtain ⟨a₀, ha₀, hleg₀⟩ := hleg
  have hpath : ∀ steps : List (positiveCrossing m k S (d + 2)).Step,
      (steps.map fun s => s.1).flatten = as →
      (positiveCrossing m k S (d + 2)).pathCoeff p.1.2 steps p'.1.2 ≠ 0 →
      (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op p.1.1
          ((positiveCrossing m k S (d + 2)).outputsOf steps) p'.1.1 ≠ 0 →
      ∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ¬ ClearLegs b := by
    intro steps hfl hc hop
    obtain ⟨hlen, hclear⟩ | h := minimumBelowCrossing_steps hd h12 steps hop
    swap
    · exact h
    exfalso
    obtain ⟨⟨u, b, Z⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hfl
    subst hfl
    obtain ⟨a, -, ha, -, -, -, -, -, e1, e2⟩ :=
      step_atLegs hd ⟨a₀, ha₀, hleg₀⟩ (mul_ne_zero_iff.1 hc).1
    have := hclear b (by simp [outputsOf])
    exact ha.1 (by simpa [ClearLegs, e1, e2] using this)
  have hval : ∀ steps : List (positiveCrossing m k S (d + 2)).Step,
      (steps.map fun s => s.1).flatten = as →
      (positiveCrossing m k S (d + 2)).pathCoeff p.1.2 steps p'.1.2 ≠ 0 →
      (∀ b ∈ (positiveCrossing m k S (d + 2)).outputsOf steps, ¬ ClearLegs b) →
      (∀ a ∈ as, AtLegs a) ∧ p'.1.2.corner = p.1.2.corner ∧ Composable w.1 as w'.1 ∧
      (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op p.1.1
          ((positiveCrossing m k S (d + 2)).outputsOf steps) p'.1.1 =
        if Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) w.1.1) as then
          ofOption (PureElement.ofData Y.lower Y'.lower (fun _ => 0) ∅)
        else 0 := by
    intro steps hfl hc hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := steps_atLegs hd steps p.1.2 p'.1.2 as hfl hl hc hb
    refine ⟨h1, h2, h.above ▸ h'.above ▸ h3, ?_⟩
    rw [firstMinimum_op_atLegs _ _ (fun e => ?_) (far_of_passed h4 h1), h.lower hd, h'.lower hd]
    · refine if_congr ?_ rfl rfl
      rw [decide_two_image_swap hd, h.ofState_eq, spells_passed h4]
      rw [h.below, h'.below] at h5
      exact and_iff_right h5
    · rw [e] at h4
      cases h4
      exact absurd ha₀ (by simp)
  by_cases hC : (∀ a ∈ as, AtLegs a) ∧ p'.1.2.corner = p.1.2.corner ∧ Composable w.1 as w'.1 ∧
      Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) w.1.1) as
  · obtain ⟨hall, hcor, hcomp, hs⟩ := hC
    have hfree := LegWalk.free_of_spells w hs hcomp
    obtain ⟨s₀, hfl₀, hc₀, hb₀⟩ := exists_steps hd as p.1.2 p'.1.2
      (fun a ha => ⟨hall a ha, hfree a ha⟩) hcor (by rw [h.above, h'.above]; exact hcomp)
      (h.countFrom_west hd)
    obtain ⟨-, -, -, hv⟩ := hval s₀ hfl₀ (by rw [hc₀]; exact one_ne_zero) hb₀
    refine (box_op_eq_boxTerm _ s₀ fun steps hne => ?_).trans ?_
    rotate_left
    · rw [boxTerm, if_pos hfl₀, hc₀, one_smul, if_pos ⟨hall, hcor, hcomp, hs⟩]
      exact hv.trans (if_pos hs)
    · rw [boxTerm]
      split_ifs with hfl
      · by_contra hne0
        obtain ⟨hc, hop⟩ := smul_ne_zero_iff.1 hne0
        exact hne (steps_unique hd steps s₀ _ _ (hfl₀.trans hfl.symm) (by rw [hfl]; exact hl) hc
          (by rw [hc₀]; exact one_ne_zero) (hpath steps hfl hc hop) hb₀)
      · rfl
  · rw [if_neg hC]
    refine box_op_eq_zero_of_forall _ fun steps => ?_
    rw [boxTerm]
    split_ifs with hfl
    · by_contra hne0
      obtain ⟨hc, hop⟩ := smul_ne_zero_iff.1 hne0
      obtain ⟨h1, h2, h3, h4⟩ := hval steps hfl hc (hpath steps hfl hc hop)
      refine hop (h4.trans (if_neg fun hs => hC ⟨h1, h2, h3, hs⟩))
    · rfl

omit hd

/-- An operation of a minimum on letters at the legs is fed as an idempotent. -/
theorem extend_minimum_op_eq_zero {n l : ℕ} {T : Finset ℕ}
    {f : PureElement (m - 2) (k - 1) (minimumPoints 1 S) → SliceAlgebra n l T}
    (hf : ∀ s, f (PureElement.idem s) = 0) {x y : MinGen m k} {u : List (PureElement m k S)}
    (hl : ∀ a ∈ u, ∃ v, a.partner = some v) (hu : ∃ a ∈ u, ¬ ClearLegs a) :
    extend f ((firstMinimum m k (minimumPoints 1 S) S).op x u y) = 0 := by
  by_cases h0 : (firstMinimum m k (minimumPoints 1 S) S).op x u y = 0
  · rw [h0, map_zero]
  obtain ⟨a, ha, hna⟩ := hu
  obtain ⟨c, rfl, hc⟩ | ⟨-, hall⟩ := letters_of_op h12 hl h0
  · exact absurd (List.mem_singleton.1 ha ▸ hc) hna
  rw [firstMinimum_op_atLegs _ _ (List.ne_nil_of_mem ha) fun b hb => (hall b hb).2, ofData_zero]
  split_ifs
  · rw [ofOption, extend_basisElem, hf]
  all_goals exact map_zero _

/-- The crossing below the minimum reads letters at the legs as a path of the minimum. -/
theorem crossingBelowMinimum_op_legs {q q' : (crossingBelowMinimum m k S d).Gen}
    {as : List (PureElement m k S)} (hl : ∀ a ∈ as, ∃ v, a.partner = some v)
    (hleg : ∃ a ∈ as, AtLegs a) :
    (crossingBelowMinimum m k S d).op q as q' =
      if (∀ a ∈ as, AtLegs a) ∧ q'.1.1.corner = q.1.1.corner ∧
          Composable q.1.2.1 as q'.1.2.1 ∧
          Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) q.1.2.1.1) as then
        ofOption (PureElement.ofData q.1.1.lower q'.1.1.lower (fun _ => 0) ∅)
      else 0 := by
  obtain ⟨a₀, ha₀, hleg₀⟩ := hleg
  rw [box_op_of_length_two (fun g bs g' h => op_long g g' bs h),
    if_neg fun e => (List.ne_nil_of_mem ha₀) e.1, zero_add,
    Coefficients.splitSum_eq_sum,
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_, add_zero]
  · by_cases hm : (firstMinimum m k (minimumPoints 1 S) S).op q.1.2 as q'.1.2 = 0
    · rw [hm, map_zero]
      split_ifs with hC
      · rw [firstMinimum_op_atLegs _ _ (List.ne_nil_of_mem ha₀) fun b hb => (hC.1 b hb).2.1,
          if_pos ⟨hC.2.2.1, hC.2.2.2⟩, ofData_zero] at hm
        split_ifs at hm with he
        · exact absurd hm (Finsupp.single_ne_zero.2 one_ne_zero)
        · exact absurd (belowMinimum_eq_of_atLegs hC.2.2.1 hC.1) he
      · rfl
    obtain ⟨c, rfl, hc⟩ | ⟨-, hall⟩ := letters_of_op h12 hl hm
    · exact absurd (List.mem_singleton.1 ha₀ ▸ hc) hleg₀.1
    have hat : ∀ a ∈ as, AtLegs a := fun a ha =>
      (clearLegs_or_atLegs h12 (hl a ha)).resolve_left (hall a ha).1
    rw [firstMinimum_op_atLegs _ _ (List.ne_nil_of_mem ha₀) fun b hb => (hall b hb).2] at hm ⊢
    split_ifs at hm with hcs
    swap
    · exact absurd rfl hm
    rw [if_pos hcs, ofData_zero] at *
    split_ifs at hm with he
    swap
    · exact absurd rfl hm
    rw [if_pos he, ofOption, extend_basisElem,
      show belowMinimum q.1.2.1 q.1.2.2 = q.1.1.upper from q.2.symm]
    have hY := positiveCrossing_isDABimodule (m := m - 2) (k := k - 1) (S := minimumPoints 1 S)
      (i := d)
    by_cases hcor : q'.1.1.corner = q.1.1.corner
    · have e : q'.1.1 = q.1.1 := CrossingState.eq_of_corner hcor
        (q'.2.trans (he.symm.trans q.2.symm))
      rw [if_pos ⟨hat, hcor, hcs.1, hcs.2⟩, e, ofData_zero, if_pos rfl]
      exact hY.unit_self q.1.1
    · rw [if_neg fun hC => hcor hC.2.1]
      exact hY.unit_other q.1.1 q'.1.1 fun e => hcor (by rw [e])
  · have hsplit := List.take_append_drop j as
    have hu : (∃ a ∈ as.take j, ¬ ClearLegs a) ∨ ∃ a ∈ as.drop j, ¬ ClearLegs a := by
      rw [← hsplit] at ha₀
      exact (List.mem_append.1 ha₀).imp (fun h => ⟨a₀, h, hleg₀.1⟩) fun h => ⟨a₀, h, hleg₀.1⟩
    have hY := positiveCrossing_isDABimodule (m := m - 2) (k := k - 1) (S := minimumPoints 1 S)
      (i := d)
    rcases hu with hu | hu
    · refine extend_minimum_op_eq_zero h12 (fun s => ?_)
        (fun a ha => hl a (List.mem_of_mem_take ha)) hu
      refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
      rw [extend_basisElem, hY.unit_among _ _ _ (by simp) ⟨s, by simp⟩]
      rfl
    · refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
      rw [extend_basisElem, extend_minimum_op_eq_zero h12 (fun s => ?_)
        (fun a ha => hl a (List.mem_of_mem_drop ha)) hu]
      · rfl
      · exact hY.unit_among _ _ _ (by simp) ⟨s, by simp⟩

/-- A minimum reads letters with nothing at the legs one at a time. -/
theorem firstMinimum_op_clear_long {x y : MinGen m k} {as : List (PureElement m k S)}
    (hl : ∀ a ∈ as, ∃ v, a.partner = some v) (ha : ∀ a ∈ as, ClearLegs a)
    (hlen : as.length ≠ 1) : (firstMinimum m k (minimumPoints 1 S) S).op x as y = 0 := by
  by_contra h
  obtain ⟨c, rfl, -⟩ | ⟨-, hall⟩ := letters_of_op h12 hl h
  · simp at hlen
  · cases as with
    | nil => exact h (firstMinimum_op_nil _ _)
    | cons a l => exact (hall a (List.mem_cons_self ..)).1 (ha a (List.mem_cons_self ..))

include hd

omit h12 in
/-- The operations agree without input. -/
theorem minPast_op_nil {Y Y' : CrossingState (m - 2) (k - 1) d} {w w' : MinGen m k}
    {X X' : CrossingState m k (d + 2)} {z z' : MinGen m k} (h : MinPast Y w X z)
    (h' : MinPast Y' w' X' z') :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
        ((positiveCrossing m k S (d + 2)).op X [] X') =
      if w = w' then (positiveCrossing (m - 2) (k - 1) (minimumPoints 1 S) d).op Y [] Y'
      else 0 := by
  rw [CrossingLocal.op_nil, apply_ite (extend _), map_zero]
  by_cases hw : w = w'
  · rw [if_pos hw, CrossingLocal.op_nil]
    have hup : X.upper = X'.upper := by rw [h.above, h'.above, hw]
    have hup' : Y.upper = Y'.upper := by rw [h.upper, h'.upper, hw]
    by_cases hC : NoInput X.corner ∧ X'.corner = .south
    · rw [if_pos ⟨hC.1, hC.2, hup⟩, if_pos ⟨h.corner.symm ▸ hC.1, h'.corner.trans hC.2, hup'⟩,
        h.termOut_below hd h' (outOK_noInput hC.1 hC.2 hup) rfl rfl (Finset.empty_subset _)
          (by simp) (by simp)]
      congr 1
      funext t
      simp [weightBelow]
    · rw [if_neg fun e => hC ⟨e.1, e.2.1⟩,
        if_neg fun e => hC ⟨h.corner ▸ e.1, h'.corner ▸ e.2.1⟩]
  · rw [if_neg hw, if_neg fun e => hw (Subtype.ext (h.above.symm.trans (e.2.2.trans h'.above)))]

omit h12 in
/-- The operations agree on one letter with nothing at the legs. -/
theorem minPast_op_single {Y Y' : CrossingState (m - 2) (k - 1) d} {w w' : MinGen m k}
    {X X' : CrossingState m k (d + 2)} {z z' : MinGen m k} (h : MinPast Y w X z)
    (h' : MinPast Y' w' X' z') {a : PureElement m k S} (ha : ClearLegs a) :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
        ((positiveCrossing m k S (d + 2)).op X [a] X') =
      extend (fun b => (positiveCrossing (m - 2) (k - 1) (minimumPoints 1 S) d).op Y [b] Y')
        ((firstMinimum m k (minimumPoints 1 S) S).op w [a] w') := by
  obtain ⟨a1, a2, g1, g2⟩ := ha
  rw [op_single, firstMinimum_op_clear _ _ ⟨a1, a2, g1, g2⟩]
  by_cases hc : a.left = X.upper ∧ a.right = X'.upper
  swap
  · rw [if_neg hc, map_zero,
      if_neg fun e => hc ⟨e.1.trans h.above.symm, e.2.trans h'.above.symm⟩, map_zero]
  have hP : Possible m X.upper.1 X'.upper.1 a.weight := hc.1 ▸ hc.2 ▸ possible_weight a
  rw [if_pos hc, if_pos ⟨hc.1.trans h.above, hc.2.trans h'.above⟩,
    h.oneTerms_below hd h' hP a1 a2 a.gens_subset g1 g2,
    extend_op_single (possible_weightBelow _ _ (h.above ▸ h'.above ▸ hP))
      (gensBelow_subset a.gens_subset),
    if_pos ⟨h.upper.symm, h'.upper.symm⟩]

omit h12 in
/-- The operations agree on two letters with nothing at the legs. -/
theorem minPast_op_pair {Y Y' : CrossingState (m - 2) (k - 1) d} {w w' : MinGen m k}
    {X X' : CrossingState m k (d + 2)} {z z' : MinGen m k} (h : MinPast Y w X z)
    (h' : MinPast Y' w' X' z') {a c : PureElement m k S} (ha : ClearLegs a)
    (hc : ClearLegs c) (hla : ∃ v, a.partner = some v) (hlc : ∃ v, c.partner = some v) :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
        ((positiveCrossing m k S (d + 2)).op X [a, c] X') =
      ∑ v : MinGen m k, extend (fun b => extend
          (fun b' => (positiveCrossing (m - 2) (k - 1) (minimumPoints 1 S) d).op Y [b, b'] Y')
            ((firstMinimum m k (minimumPoints 1 S) S).op v [c] w'))
        ((firstMinimum m k (minimumPoints 1 S) S).op w [a] v) := by
  have hsum : ∀ f : PureElement (m - 2) (k - 1) (minimumPoints 1 S) → MinGen m k →
      SliceAlgebra (m - 2) (k - 1) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))),
      ∑ z : MinGen m k, extend (fun b => f b z)
        ((firstMinimum m k (minimumPoints 1 S) S).op w [a] z) =
      if e : a.left = w.1 ∧ IsPreferred m 1 a.right.1 then
        extend (fun b => f b ⟨a.right, e.2⟩) (ofOption (PureElement.ofData
          (belowMinimum w.1 w.2) (belowMinimum a.right e.2) (weightBelow a.weight)
          (gensBelow a.gens)))
      else 0 := fun f => by
    split_ifs with e
    · rw [Finset.sum_eq_single ⟨a.right, e.2⟩ (fun z _ hz => ?_) (by simp),
        firstMinimum_op_clear _ _ ha, if_pos ⟨e.1, rfl⟩]
      rw [firstMinimum_op_clear _ _ ha, if_neg fun e' => hz (Subtype.ext e'.2.symm), map_zero]
    · exact Finset.sum_eq_zero fun z _ => by
        rw [firstMinimum_op_clear _ _ ha, if_neg (show ¬ (a.left = w.1 ∧ a.right = z.1) from
          fun e' => e ⟨e'.1, by rw [e'.2]; exact z.2⟩), map_zero]
  rw [hsum (fun b z => extend _ ((firstMinimum m k (minimumPoints 1 S) S).op z [c] w')),
    op_pair]
  obtain ⟨a1, a2, ga1, ga2⟩ := ha
  obtain ⟨c1, c2, gc1, gc2⟩ := hc
  by_cases hcomp : a.left = X.upper ∧ c.left = a.right ∧ c.right = X'.upper
  swap
  · rw [if_neg hcomp, map_zero]
    split_ifs with e
    · rw [firstMinimum_op_clear _ _ ⟨c1, c2, gc1, gc2⟩,
        if_neg fun e' => hcomp ⟨e.1.trans h.above.symm, e'.1, e'.2.trans h'.above.symm⟩]
      simp only [map_zero]
      exact (LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by simp) _).symm
    · rfl
  obtain ⟨hl1, hl2, hl3⟩ := hcomp
  by_cases hpref : IsPreferred m 1 a.right.1
  · rw [dif_pos ⟨hl1.trans h.above, hpref⟩, if_pos ⟨hl1, hl2, hl3⟩]
    have hP : Possible m X.upper.1 a.right.1 a.weight := hl1 ▸ possible_weight a
    have hP' : Possible m a.right.1 X'.upper.1 c.weight := hl2 ▸ hl3 ▸ possible_weight c
    rw [h.twoTerms_below hd h' ⟨a.right, hpref⟩ hP hP' a1 a2 c1 c2 a.gens_subset ga1 ga2
      c.gens_subset gc1 gc2]
    have hPa := possible_weightBelow w ⟨a.right, hpref⟩ (h.above ▸ hP)
    have hPc := possible_weightBelow ⟨a.right, hpref⟩ w' (h'.above ▸ hP')
    have hJa := gensBelow_subset (S := S) a.gens_subset
    rcases ofData_cases hPa hJa with ⟨hv, e⟩ | ⟨u, e, u1, u2, u3, u4⟩
    · rw [e, ofOption, map_zero]
      refine twoTerms_eq_zero ?_ ?_ (.inl ?_)
      · rwa [h.upper]
      · rwa [h'.upper]
      · rwa [h.upper]
    · rw [e, ofOption, extend_basisElem, firstMinimum_op_clear _ _ ⟨c1, c2, gc1, gc2⟩,
        if_pos ⟨hl2, hl3.trans h'.above⟩,
        extend_op_second hPc (gensBelow_subset c.gens_subset),
        if_pos ⟨u1.trans h.upper.symm, u2.symm, h'.upper.symm⟩, u2, u3, u4]
  · rw [dif_neg fun e => hpref e.2, if_pos ⟨hl1, hl2, hl3⟩]
    have hz : (positiveCrossing m k S (d + 2)).op X [a, c] X' = 0 := by
      have key : ∀ {e : PureElement m k S}, (∃ v, e.partner = some v) →
          e.weight 3 ≠ 0 → (∀ t, t ≠ 3 → e.weight t = 0) := fun {e} ⟨v, hv⟩ h3 t ht => by
        obtain ⟨i, -, -, hs⟩ := (PureElement.data_of_partner hv).1.shape
        rcases hs with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ <;>
          simp [hw, Pi.single_apply] at h3 ⊢ <;> omega
      obtain ⟨-, w1, w02⟩ := w.2
      obtain ⟨-, -, w02'⟩ := w'.2
      rw [← h.above, ← hl1] at w1 w02
      rw [← h'.above, ← hl3] at w02'
      rw [hl2.symm] at hpref
      have e1 := abs_le.1 (a.min_le 1)
      have e2 := abs_le.1 (a.min_le 2)
      have f1 := abs_le.1 (c.min_le 1)
      have f2 := abs_le.1 (c.min_le 2)
      rw [a1] at e1
      rw [a2] at e2
      rw [c1] at f1
      rw [c2] at f2
      rw [hl2] at f1 f2 hpref
      have l0 := countFrom_eq_succ_add_ind a.left.1 0
      have l1 := countFrom_eq_succ_add_ind a.left.1 1
      have l2 := countFrom_eq_succ_add_ind a.left.1 2
      have v0 := countFrom_eq_succ_add_ind a.right.1 0
      have v1 := countFrom_eq_succ_add_ind a.right.1 1
      have v2 := countFrom_eq_succ_add_ind a.right.1 2
      have r0 := countFrom_eq_succ_add_ind c.right.1 0
      have r1 := countFrom_eq_succ_add_ind c.right.1 1
      have r2 := countFrom_eq_succ_add_ind c.right.1 2
      simp only [zero_add, Nat.reduceAdd, countFrom_zero, a.left.card, a.right.card,
        c.right.card] at l0 l1 l2 v0 v1 v2 r0 r1 r2 w02 w02'
      have hv1 : 1 ∉ a.right.1 := fun hm => by
        rw [show ind a.left.1 1 = 0 from if_neg w1] at l1
        rw [show ind a.right.1 1 = 1 from if_pos hm] at v1
        omega
      have hv : 0 ∉ a.right.1 ∧ 2 ∉ a.right.1 := by
        refine ⟨fun hm => hpref ⟨⟨le_rfl, ?_⟩, hv1, .inl hm⟩,
          fun hm => hpref ⟨⟨le_rfl, ?_⟩, hv1, .inr hm⟩⟩ <;>
          exact w.2.1.2
      have hw : a.weight 3 ≠ 0 ∧ c.weight 3 ≠ 0 := by
        rw [show ind a.right.1 0 = 0 from if_neg hv.1] at v0
        rw [show ind a.right.1 2 = 0 from if_neg hv.2] at v2
        have e3 := abs_le.1 (a.min_le 3)
        have f3 := abs_le.1 (c.min_le 3)
        rw [hl2] at f3
        constructor <;> intro hh
        · rw [hh] at e3
          rcases w02 with hm | hm
          · rw [show ind a.left.1 0 = 1 from if_pos hm] at l0; omega
          · rw [show ind a.left.1 2 = 1 from if_pos hm] at l2; omega
        · rw [hh] at f3
          rcases w02' with hm | hm
          · rw [show ind c.right.1 0 = 1 from if_pos hm] at r0; omega
          · rw [show ind c.right.1 2 = 1 from if_pos hm] at r2; omega
      have za := key hla hw.1
      have zc := key hlc hw.2
      refine op_pair_eq_zero ?_
      rcases Nat.eq_or_lt_of_le hd with rfl | hd2
      · refine .inr ?_
        rw [show 1 + 2 = 3 from rfl, za 4 (by omega), zc 4 (by omega),
          compare_gt_iff_gt.2 (by omega), compare_gt_iff_gt.2 (by omega)]
      · exact .inl (by rw [za _ (by omega), za _ (by omega)])
    rw [op_pair, if_pos ⟨hl1, hl2, hl3⟩] at hz
    rw [hz, map_zero]

/-- On letters with partners the minimum below the crossing and the crossing below the minimum
have the same operations. -/
theorem minimumBelowCrossing_op (hdm : d + 3 ≤ m) (p p' : (minimumBelowCrossing m k S d).Gen)
    (as : List (PureElement m k S)) (hw : Duality.wordMap as ≠ 0) :
    (minimumBelowCrossing m k S d).op p as p' =
      (crossingBelowMinimum m k S d).op (minPastEquiv hd hdm p) as
        (minPastEquiv hd hdm p') := by
  have hp := Duality.exists_partner_of_wordMap_ne_zero hw
  have hl : ∀ a ∈ as, ClearLegs a ∨ AtLegs a := fun a ha => clearLegs_or_atLegs h12 (hp a ha)
  have h := minPast_minPastEquiv hd hdm p
  have h' := minPast_minPastEquiv hd hdm p'
  by_cases hleg : ∃ a ∈ as, AtLegs a
  · rw [minimumBelowCrossing_op_legs hd h12 h h' hl hleg,
      crossingBelowMinimum_op_legs h12 hp hleg, h.corner, h'.corner]
  · have hclear : ∀ a ∈ as, ClearLegs a := fun a ha =>
      (hl a ha).resolve_right fun e => hleg ⟨a, ha, e⟩
    rcases as with _ | ⟨a, _ | ⟨c, _ | ⟨e, r⟩⟩⟩
    · rw [minimumBelowCrossing_op_clear hd h12 p p' hclear,
        box_op_of_length_two (fun g bs g' h => op_long g g' bs h)]
      refine (minPast_op_nil hd h h').trans ?_
      simp [Coefficients.splitSum, minimumFirstOp_nil]
    · rw [minimumBelowCrossing_op_clear hd h12 p p' hclear,
        box_op_of_length_two (fun g bs g' h => op_long g g' bs h)]
      refine (minPast_op_single hd h h' (hclear a (by simp))).trans ?_
      simp [Coefficients.splitSum, minimumFirstOp_nil]
    · rw [minimumBelowCrossing_op_clear hd h12 p p' hclear,
        box_op_of_length_two (fun g bs g' h => op_long g g' bs h),
        firstMinimum_op_clear_long h12 hp hclear (by simp), map_zero]
      refine (minPast_op_pair hd h h' (hclear a (by simp)) (hclear c (by simp))
        (hp a (by simp)) (hp c (by simp))).trans ?_
      simp [Coefficients.splitSum, minimumFirstOp_nil]
      rfl
    · rw [minimumBelowCrossing_op_clear hd h12 p p' hclear,
        show (positiveCrossing m k S (d + 2)).op p.1.2 (a :: c :: e :: r) p'.1.2 = 0 from
          op_long _ _ _ (by simp), map_zero,
        box_op_of_length_two (fun g bs g' h => op_long g g' bs h),
        if_neg (by simp), zero_add, firstMinimum_op_clear_long h12 hp hclear (by simp),
        map_zero, zero_add, Coefficients.splitSum_eq_sum]
      refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hj : ((a :: c :: e :: r).take j).length = 1
      · refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
        rw [extend_basisElem, firstMinimum_op_clear_long h12
          (fun x hx => hp x (List.mem_of_mem_drop hx))
          (fun x hx => hclear x (List.mem_of_mem_drop hx)) ?_, map_zero]
        · rfl
        · simp only [List.length_take, List.length_drop, List.length_cons] at hj ⊢
          omega
      · rw [firstMinimum_op_clear_long h12 (fun x hx => hp x (List.mem_of_mem_take hx))
          (fun x hx => hclear x (List.mem_of_mem_take hx)) hj, map_zero]

omit hd

/-- The crossing below the minimum reads at most three letters with partners. -/
theorem crossingBelowMinimum_op_length (q q' : (crossingBelowMinimum m k S d).Gen)
    (as : List (PureElement m k S)) (hop : (crossingBelowMinimum m k S d).op q as q' ≠ 0)
    (hw : Duality.wordMap as ≠ 0) : as.length ≤ 3 := by
  have hp := Duality.exists_partner_of_wordMap_ne_zero hw
  by_cases hleg : ∃ a ∈ as, AtLegs a
  · rw [crossingBelowMinimum_op_legs h12 hp hleg] at hop
    split_ifs at hop with hC
    · have hm : (firstMinimum m k (minimumPoints 1 S) S).op q.1.2 as q'.1.2 ≠ 0 := by
        rw [firstMinimum_op_atLegs _ _ (fun e => by subst e; simp at hleg)
          fun b hb => (hC.1 b hb).2.1, if_pos ⟨hC.2.2.1, hC.2.2.2⟩, ofData_zero,
          if_pos (belowMinimum_eq_of_atLegs hC.2.2.1 hC.1)]
        exact Finsupp.single_ne_zero.2 one_ne_zero
      obtain ⟨c, rfl, -⟩ | ⟨h3, -⟩ := letters_of_op h12 hp hm
      · simp
      · exact h3
    · exact absurd rfl hop
  · have hclear : ∀ a ∈ as, ClearLegs a := fun a ha =>
      (clearLegs_or_atLegs h12 (hp a ha)).resolve_right fun e => hleg ⟨a, ha, e⟩
    by_contra hlen
    refine hop ?_
    rw [box_op_of_length_two (fun g bs g' h => op_long g g' bs h),
      if_neg fun e => by simp [e.1] at hlen, zero_add,
      firstMinimum_op_clear_long h12 hp hclear (by omega), map_zero, zero_add,
      Coefficients.splitSum_eq_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hj : (as.take j).length = 1
    · refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) _
      rw [extend_basisElem, firstMinimum_op_clear_long h12
        (fun x hx => hp x (List.mem_of_mem_drop hx))
        (fun x hx => hclear x (List.mem_of_mem_drop hx)) ?_, map_zero]
      · rfl
      · simp only [List.length_take, List.length_drop] at hj ⊢
        omega
    · rw [firstMinimum_op_clear_long h12 (fun x hx => hp x (List.mem_of_mem_take hx))
        (fun x hx => hclear x (List.mem_of_mem_take hx)) hj, map_zero]

include hd

/-- The minimum below the crossing reads at most three letters with partners. -/
theorem minimumBelowCrossing_op_length (hdm : d + 3 ≤ m)
    (p p' : (minimumBelowCrossing m k S d).Gen) (as : List (PureElement m k S))
    (hop : (minimumBelowCrossing m k S d).op p as p' ≠ 0) (hw : Duality.wordMap as ≠ 0) :
    as.length ≤ 3 :=
  crossingBelowMinimum_op_length h12 _ _ as
    (minimumBelowCrossing_op hd h12 hdm p p' as hw ▸ hop) hw

end

end BorderedKnot
