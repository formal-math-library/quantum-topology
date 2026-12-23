/-
Inputs that pass both minima at the left end.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Clear
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Gradings
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Operations

/-!
# Inputs that pass two minima

A minimum at `1` or `3` moves each input with nothing up to its legs two places and reads no
longer list of them, and the leftmost minimum below it moves it two places more.  So in either
order two minima read the same single inputs there, with the same value.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimaFirst.box_op_clear`: the operations on inputs with nothing at the legs.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations CrossingLocal MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S T : Finset ℕ}

/-- The weights below a minimum at `c` of weights with nothing at its legs. -/
def shiftWeight (c : ℕ) (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0 else W (shiftUp c t)

/-- Without weight up to `4` the outputs of a loop are the weights below a minimum at `1` or
`3`. -/
theorem outData_eq_shiftWeight (hc : c = 1 ∨ c = 3) {a : PureElement m k S}
    (h : IsLowFree 4 a) :
    MinimumQuotient.outWeight [a] = shiftWeight c a.weight ∧ outGens [a] = minimumPoints c a.gens := by
  have low : ∀ t, 1 ≤ t → shiftUp c t = t + 2 ∨ shiftUp c t ≤ 4 ∧ t + 2 ≤ 4 := fun t ht => by
    unfold shiftUp
    split_ifs <;> omega
  refine ⟨funext fun t => ?_, Finset.ext fun t => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rfl
    simp only [MinimumQuotient.outWeight, shiftWeight, show t ≠ 0 by omega, if_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rcases low t ht with e | ⟨e, e'⟩
    · rw [e]
    · rw [h.weight_eq e, h.weight_eq e']
  · rw [mem_outGens, mem_minimumPoints]
    simp only [List.mem_singleton, exists_eq_left]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨fun h' => absurd h'.1 (by omega), fun h' => absurd h' (h.notMem ?_)⟩
      unfold shiftUp
      split_ifs <;> omega
    · rcases low t ht with e | ⟨e, e'⟩
      · rw [e]
        exact ⟨And.right, fun h' => ⟨ht, h'⟩⟩
      · exact ⟨fun h' => absurd h'.2 (h.notMem e'), fun h' => absurd h' (h.notMem e)⟩

/-- An element without weight at a point has none of either kind there. -/
theorem totalWeight_eq_zero {a : PureElement m k S} {t : ℕ} (h : a.totalWeight t = 0) :
    a.weight t = 0 ∧ t ∉ a.gens := by
  simp only [PureElement.totalWeight] at h
  split_ifs at h with hg
  exact ⟨by omega, hg⟩

/-- An element without weight at the first two points is clear of the legs there. -/
theorem clearLegs_of_totalWeight {a : PureElement m k S} (h1 : a.totalWeight 1 = 0)
    (h2 : a.totalWeight 2 = 0) : ClearLegs a :=
  ⟨(totalWeight_eq_zero h1).1, (totalWeight_eq_zero h2).1, (totalWeight_eq_zero h1).2,
    (totalWeight_eq_zero h2).2⟩

/-- The intervals below a minimum at `1` or `3` from the count above it. -/
theorem countFrom_belowMinimum (hc : c = 1 ∨ c = 3) {z : IdemState m k}
    (h : IsPreferred m c z.1) (t : ℕ) :
    countFrom (belowMinimum z h).1 t = countFrom z.1 (shiftUp c t) - if t < c then 1 else 0 := by
  have hk : 1 ≤ k := by
    rw [← z.card]
    rcases h.2.2 with h | h <;> exact Finset.card_pos.2 ⟨_, h⟩
  induction t with
  | zero =>
    rw [countFrom_zero, show shiftUp c 0 = 0 by unfold shiftUp; split_ifs <;> omega, countFrom_zero,
      (belowMinimum z h).card, z.card, if_pos (by omega)]
    omega
  | succ t ih =>
    have e := countFrom_eq_succ_add_ind (belowMinimum z h).1 t
    rcases hc with rfl | rfl
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · have := (isLowering_belowMinimum (⟨z, h⟩ : MinGen m k)).countFrom_eq (t := 1) le_rfl
        simpa [shiftUp] using this
      · rw [show shiftUp 1 (t + 1) = t + 1 + 2 by simp [shiftUp], if_neg (by omega), sub_zero]
        exact (isLowering_belowMinimum (⟨z, h⟩ : MinGen m k)).countFrom_eq (by omega)
    · have hmem := mem_belowMinimum_three h
      have h3 := h.2.1
      have h24 := h.2.2
      simp only [Nat.reduceAdd, Nat.reduceSub] at h24
      have e0 := countFrom_eq_succ_add_ind z.1
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | ht
      · have := e0 0
        simp only [shiftUp, zero_add, Nat.reduceLT, if_true, ind, hmem, Nat.reduceAdd] at ih e this ⊢
        omega
      · have := e0 1
        simp only [shiftUp, Nat.reduceLT, if_true, ind, hmem, Nat.reduceAdd] at ih e this ⊢
        omega
      · have a2 := e0 2
        have a3 := e0 3
        have a4 := e0 4
        simp only [shiftUp, Nat.reduceLT, if_true, ind, hmem, Nat.reduceAdd, if_neg h3,
          if_false] at ih e a2 a3 a4 h24 ⊢
        by_cases h2 : 2 ∈ z.1 <;> by_cases h4 : 4 ∈ z.1 <;>
          simp [h2, h4] at ih e a2 a3 a4 h24 ⊢ <;> omega
      · have := e0 (t + 2)
        simp only [shiftUp, show ¬ t < 3 by omega, show ¬ t + 1 < 3 by omega, if_false, ind, hmem,
          show ¬ t < 2 by omega, show t ≠ 2 by omega, show t + 2 + 1 = t + 1 + 2 by omega]
          at ih e this ⊢
        omega

/-- Differences of counts pass a minimum at `1` or `3`. -/
theorem countFrom_sub (hc : c = 1 ∨ c = 3) {x y : IdemState m k} (hx : IsPreferred m c x.1)
    (hy : IsPreferred m c y.1) (t : ℕ) :
    countFrom (belowMinimum x hx).1 t - countFrom (belowMinimum y hy).1 t =
      countFrom x.1 (shiftUp c t) - countFrom y.1 (shiftUp c t) := by
  rw [countFrom_belowMinimum hc hx, countFrom_belowMinimum hc hy]
  ring

/-- Possible weights stay possible below a minimum at `1` or `3`. -/
theorem possible_shiftWeight (hc : c = 1 ∨ c = 3) {x y : IdemState m k}
    (hx : IsPreferred m c x.1) (hy : IsPreferred m c y.1) {W : ℕ → ℕ}
    (hW : Possible m x.1 y.1 W) :
    Possible (m - 2) (belowMinimum x hx).1 (belowMinimum y hy).1 (shiftWeight c W) := by
  have hm := hx.1.2
  have h0 : shiftUp c 0 = 0 := by unfold shiftUp; split_ifs <;> omega
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [countFrom_sub hc hx hy]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [shiftWeight, h0, countFrom_zero, x.card, y.card]
    · rw [shiftWeight, if_neg (by omega)]
      exact hW.min_le _
  · rw [countFrom_sub hc hx hy]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [shiftWeight, h0, countFrom_zero, x.card, y.card]
    · rw [shiftWeight, if_neg (by omega)]
      exact hW.parity _
  · rcases ht with rfl | ht
    · rfl
    · rw [shiftWeight, if_neg (by omega)]
      refine hW.support _ (Or.inr ?_)
      unfold shiftUp
      split_ifs <;> omega

/-- Weights and exterior generators moved past both minima. -/
theorem moved_twice (hc : c = 1 ∨ c = 3) (W : ℕ → ℕ) (J : Finset ℕ) :
    weightBelow (shiftWeight c W) = (fun t => if t = 0 then 0 else W (t + 4)) ∧
      gensBelow (minimumPoints c J) = (J.filter (4 < ·)).image (· - 4) := by
  refine ⟨funext fun t => ?_, Finset.ext fun t => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rfl
    · rw [weightBelow, if_neg (by omega), shiftWeight, if_neg (by omega), if_neg (by omega)]
      congr 1
      unfold shiftUp
      split_ifs <;> omega
  · rw [mem_gensBelow, mem_minimumPoints]
    simp only [Finset.mem_image, Finset.mem_filter]
    have e : 1 ≤ t → shiftUp c (t + 2) = t + 4 := fun ht => by
      unfold shiftUp; split_ifs <;> omega
    refine ⟨fun ⟨ht, hm⟩ => ⟨t + 4, ⟨e ht ▸ hm, by omega⟩, by omega⟩, ?_⟩
    rintro ⟨a, ⟨ha, h4⟩, rfl⟩
    exact ⟨by omega, by rw [e (by omega), show a - 4 + 4 = a by omega]; exact ha⟩

/-- Inputs with nothing at the four legs pass both minima one at a time, four places to the
left. -/
theorem box_op_clear (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S) (hS : S ⊆ Finset.Icc 1 m)
    (hread : ReadsLow c (reducedMinimumOver m k (minimumPoints c S) c S))
    {p q : ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
      (reducedMinimumOver m k (minimumPoints c S) c S)).Gen} {as : List (PureElement m k S)}
    (hw : ∀ t, t ≤ 4 → inputWeight as t = 0) :
    ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)).op p as q =
      if ∃ a, as = [a] ∧
          a.left = (reducedMinimumOver m k (minimumPoints c S) c S).right p.1.2 ∧
          a.right = (reducedMinimumOver m k (minimumPoints c S) c S).right q.1.2 then
        ofOption (PureElement.ofData
          (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
            (reducedMinimumOver m k (minimumPoints c S) c S)).left p)
          (((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
            (reducedMinimumOver m k (minimumPoints c S) c S)).left q)
          (fun t => if t = 0 then 0 else (as.map fun a => a.weight (t + 4)).sum)
          ((((as.map fun a : PureElement m k S => a.gens).foldr (· ∪ ·) ∅).filter (4 < ·)).image
            (· - 4)))
      else 0 := by
  obtain ⟨hone, hleg⟩ := legs_twoMinima hc h12 h34
  have hflat := minimum_flat (k := k) (fun _ _ _ _ => positiveCrossing_isDABimodule)
    (c := c) (by omega) (by omega) hS hone
  have hzero : ∀ a ∈ as, ∀ t, t ≤ 4 → a.totalWeight t = 0 := fun a ha t ht =>
    List.sum_eq_zero_iff.1 (hw t ht) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  have hc' : ∀ a ∈ as, IsLowFree (c + 1) a := fun a ha t ht => hzero a ha t (by omega)
  rw [box_op_of_single_step fun steps hfl hp hop => ?_]
  swap
  · obtain ⟨-, hout⟩ := steps_weight hflat steps _ _ hp
    rw [hfl] at hout
    have hclear : ∀ b ∈ (reducedMinimumOver m k (minimumPoints c S) c S).outputsOf steps, ClearLegs b :=
      fun b hb => by
        have key : ∀ t ∈ Finset.Icc 1 (m - 2), t ≤ 2 → b.totalWeight t = 0 := fun t ht ht2 => by
          have e := hout t ht
          rw [hw (shiftUp c t) (by unfold shiftUp; split_ifs <;> omega)] at e
          exact List.sum_eq_zero_iff.1 e _ (List.mem_map.2 ⟨b, hb, rfl⟩)
        exact clearLegs_of_totalWeight (key 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) (by omega))
          (key 2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩) le_rfl)
    obtain ⟨b, hb, -⟩ | ⟨w, hp'⟩ := clearLegs_or_isPath_of_op hleg hop
    · simpa [outputsOf] using congrArg List.length hb
    · cases hs : (reducedMinimumOver m k (minimumPoints c S) c S).outputsOf steps with
      | nil => rw [hs] at hp'; exact hp'.elim
      | cons b l =>
        exact absurd (hclear b (hs ▸ List.mem_cons_self ..))
          (not_clearLegs_of_isPath hp' b (hs ▸ List.mem_cons_self ..))
  obtain ⟨hlong, hsingle⟩ := hread p.1.2 q.1.2 as hc'
  by_cases h1 : as.length = 1
  swap
  · rw [hlong h1, map_zero, if_neg]
    rintro ⟨a, rfl, -⟩
    exact h1 rfl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
  obtain ⟨eW, eJ⟩ := outData_eq_shiftWeight hc (a := a) fun t ht =>
    hzero a (List.mem_singleton_self a) t ht
  rw [hsingle a rfl, eW, eJ]
  by_cases hcomp : a.left = (reducedMinimumOver m k (minimumPoints c S) c S).right p.1.2 ∧
      a.right = (reducedMinimumOver m k (minimumPoints c S) c S).right q.1.2
  swap
  · rw [if_neg hcomp, map_zero, if_neg]
    rintro ⟨b, e, hb⟩
    exact hcomp (List.singleton_inj.1 e ▸ hb)
  rw [if_pos hcomp, if_pos ⟨a, rfl, hcomp⟩]
  have ha0 : ∀ t, t ≤ 4 → a.weight t = 0 ∧ t ∉ a.gens := fun t ht =>
    totalWeight_eq_zero (hzero a (List.mem_singleton_self a) t ht)
  obtain ⟨f, hf⟩ := MinimumStack.exists_eq_minimumOf m k (minimumPoints c S) c S
  revert p q
  rw [hf]
  intro p q _ _ hcomp
  have hP : Possible (m - 2) (belowMinimum p.1.2.1 p.1.2.2).1 (belowMinimum q.1.2.1 q.1.2.2).1
      (shiftWeight c a.weight) :=
    possible_shiftWeight hc p.1.2.2 q.1.2.2 (by
      have := possible_weight a
      rwa [hcomp.1, hcomp.2] at this)
  have hJ : minimumPoints c a.gens ⊆ minimumPoints c S ∩ Finset.Icc 1 (m - 2) := fun t ht =>
    Finset.mem_inter.2 ⟨mem_minimumPoints.2 (Finset.mem_inter.1
      (a.gens_subset (mem_minimumPoints.1 ht))).1,
      minimumPoints_subset_line (by omega) (by omega)
        (fun s hs => (Finset.mem_inter.1 (a.gens_subset hs)).2) ht⟩
  have hpu : belowMinimum p.1.2.1 p.1.2.2 = p.1.1.1 := p.2.symm
  have hqu : belowMinimum q.1.2.1 q.1.2.2 = q.1.1.1 := q.2.symm
  obtain ⟨e1, e2⟩ := moved_twice hc a.weight a.gens
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.foldr_cons, List.foldr_nil, Finset.union_empty, ← e1, ← e2]
  have hlow : shiftWeight c a.weight 1 = 0 ∧ shiftWeight c a.weight 2 = 0 ∧
      1 ∉ minimumPoints c a.gens ∧ 2 ∉ minimumPoints c a.gens := by
    have e : ∀ t, 1 ≤ t → t ≤ 2 → shiftUp c t ≤ 4 := fun t _ _ => by
      unfold shiftUp; split_ifs <;> omega
    simp only [shiftWeight, mem_minimumPoints]
    exact ⟨(ha0 _ (e 1 le_rfl (by omega))).1, (ha0 _ (e 2 (by omega) le_rfl)).1,
      (ha0 _ (e 1 le_rfl (by omega))).2, (ha0 _ (e 2 (by omega) le_rfl)).2⟩
  show extend (fun b => (firstMinimum (m - 2) (k - 1) T (minimumPoints c S)).op p.1.1 [b] q.1.1)
      (ofOption (PureElement.ofData (belowMinimum p.1.2.1 p.1.2.2) (belowMinimum q.1.2.1 q.1.2.2)
        (shiftWeight c a.weight) (minimumPoints c a.gens))) =
    ofOption (PureElement.ofData (belowMinimum p.1.1.1 p.1.1.2) (belowMinimum q.1.1.1 q.1.1.2)
      (weightBelow (shiftWeight c a.weight)) (gensBelow (minimumPoints c a.gens)))
  rcases ofData_cases hP hJ with ⟨hv, e⟩ | ⟨b, e, b1, b2, b3, b4⟩
  · rw [e, ofOption, map_zero]
    rw [hpu, hqu] at hP hv
    rw [PureElement.ofData, dif_neg]
    · rfl
    exact fun h => h.2.2.2.2 (vanishes_weightBelow p.1.1 q.1.1 hP hlow.1 hlow.2.1 hv)
  · rw [e, ofOption, extend_basisElem]
    refine (firstMinimum_op_clear (T₂ := T) p.1.1 q.1.1
      ⟨by rw [b3]; exact hlow.1, by rw [b3]; exact hlow.2.1, by rw [b4]; exact hlow.2.2.1,
        by rw [b4]; exact hlow.2.2.2⟩).trans ((if_pos ⟨b1.trans hpu, b2.trans hqu⟩).trans ?_)
    rw [b3, b4]

end BorderedKnot.MinimaFirst
