/-
The terms of a crossing away from a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.CrossingRule
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.States
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLetters

/-!
# The terms of a crossing away from a leftmost minimum

The rules of a crossing read only the differences of counts and weights at its two points, which
a minimum at the first two points moves two places to the left.  So on data with nothing at the
legs, what the crossing above puts out is turned by the minimum into what the crossing below puts
out on the data moved.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.weightBelow`, `BorderedKnot.gensBelow`: data moved two places to the left.

## Main results

* `BorderedKnot.MinimumQuotient.firstMinimum_op_clear`: the loop of the minimum.
* `BorderedKnot.MinPast.oneTerms_below`, `BorderedKnot.MinPast.twoTerms_below`: the terms.
-/

namespace BorderedKnot

open SliceState SliceAlgebra CrossingLocal MinimumQuotient

attribute [local instance] Classical.propDecidable

variable {m k d : ℕ} {S T T₂ : Finset ℕ}

/-- The weights below a leftmost minimum of weights with nothing at its legs. -/
def weightBelow (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0 else W (t + 2)

/-- The exterior generators below a leftmost minimum. -/
def gensBelow (J : Finset ℕ) : Finset ℕ :=
  (J.filter (2 < ·)).image (· - 2)

/-- A weight away from the first point is moved two places. -/
theorem weightBelow_of_pos (W : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) : weightBelow W t = W (t + 2) :=
  if_neg (by omega)

/-- The members of moved exterior generators. -/
theorem mem_gensBelow {J : Finset ℕ} {j : ℕ} : j ∈ gensBelow J ↔ 1 ≤ j ∧ j + 2 ∈ J := by
  simp only [gensBelow, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, h2⟩, rfl⟩
    exact ⟨by omega, by rwa [show a - 2 + 2 = a by omega]⟩
  · exact fun h => ⟨j + 2, ⟨h.2, by omega⟩, by omega⟩

/-- Moved exterior generators are upward. -/
theorem gensBelow_subset {J : Finset ℕ} (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    gensBelow J ⊆ minimumPoints 1 S ∩ Finset.Icc 1 (m - 2) := fun j hj => by
  obtain ⟨h1, h2⟩ := mem_gensBelow.1 hj
  obtain ⟨hS, hm⟩ := Finset.mem_inter.1 (hJ h2)
  rw [Finset.mem_Icc] at hm
  exact Finset.mem_inter.2 ⟨(mem_minimumPoints_one h1).2 hS, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩

/-- Possible weights are possible below the minimum. -/
theorem possible_weightBelow (x y : MinGen m k) {W : ℕ → ℕ} (h : Possible m x.1.1 y.1.1 W) :
    Possible (m - 2) (belowMinimum x.1 x.2).1 (belowMinimum y.1 y.2).1 (weightBelow W) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rcases t with _ | t
    · simp [countFrom_zero, (belowMinimum x.1 x.2).card, (belowMinimum y.1 y.2).card]
    · rw [(isLowering_belowMinimum x).countFrom_eq (by omega),
        (isLowering_belowMinimum y).countFrom_eq (by omega), weightBelow_of_pos _ (by omega)]
      exact h.min_le _
  · rcases t with _ | t
    · simp [weightBelow, countFrom_zero, (belowMinimum x.1 x.2).card,
        (belowMinimum y.1 y.2).card]
    · rw [(isLowering_belowMinimum x).countFrom_eq (by omega),
        (isLowering_belowMinimum y).countFrom_eq (by omega), weightBelow_of_pos _ (by omega)]
      exact h.parity _
  · rcases ht with rfl | ht
    · rfl
    · rw [weightBelow_of_pos _ (by omega)]
      exact h.support _ (Or.inr (by omega))

/-- Data with no weight at the legs that vanish above a leftmost minimum vanish below it. -/
theorem vanishes_weightBelow (x y : MinGen m k) {W : ℕ → ℕ} (hP : Possible m x.1.1 y.1.1 W)
    (h1 : W 1 = 0) (h2 : W 2 = 0) (hv : Vanishes m x.1.1 y.1.1 W) :
    Vanishes (m - 2) (belowMinimum x.1 x.2).1 (belowMinimum y.1 y.2).1 (weightBelow W) := by
  have hx := isLowering_belowMinimum x
  have hy := isLowering_belowMinimum y
  have e1 := abs_le.1 (hP.min_le 1)
  have e2 := abs_le.1 (hP.min_le 2)
  rw [h1] at e1
  rw [h2] at e2
  rcases hv with hc | ⟨a, b, hab, hbm, ha, hb, h⟩
  · refine Or.inl fun hh => hc fun a => ?_
    rcases lt_or_ge a 3 with ha | ha
    · have x0 := countFrom_eq_succ_add_ind x.1.1 a
      have y0 := countFrom_eq_succ_add_ind y.1.1 a
      have bx : 0 ≤ ind x.1.1 a ∧ 0 ≤ ind y.1.1 a := by
        simp only [ind]; split_ifs <;> omega
      interval_cases a <;>
        simp only [zero_add, Nat.reduceAdd, countFrom_zero, x.1.card, y.1.card] at * <;> omega
    · have := hh (a - 2)
      rwa [hx.countFrom_eq (by omega), hy.countFrom_eq (by omega),
        hx.countFrom_eq (by omega), hy.countFrom_eq (by omega),
        show a - 2 + 1 + 2 = a + 1 by omega, show a - 2 + 2 = a by omega] at this
  · have h2a : 2 ≤ a := by
      by_contra hlt
      have := (h (a + 1) (by omega) (by omega)).2
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
        simp only [zero_add, Nat.reduceAdd, h1, h2] at this <;> omega
    refine Or.inr ⟨a - 2, b - 2, by omega, by omega, fun hm => ha ?_, fun hm => hb ?_,
      fun t t1 t2 => ?_⟩
    · simp only [Finset.mem_inter] at hm ⊢
      rcases eq_or_lt_of_le h2a with rfl | h3
      · exact ⟨(hx.2.1.1 hm.1).2, (hy.2.1.1 hm.2).2⟩
      · rw [hx.1 _ (by omega), hy.1 _ (by omega), show a - 2 + 2 = a by omega] at hm
        exact hm
    · simp only [Finset.mem_inter] at hm ⊢
      rw [hx.1 _ (by omega), hy.1 _ (by omega), show b - 2 + 2 = b by omega] at hm
      exact hm
    · rw [hx.countFrom_eq (by omega), hy.countFrom_eq (by omega), weightBelow_of_pos _ (by omega)]
      exact h _ (by omega) (by omega)

namespace MinimumQuotient

/-- On one element with nothing at the legs a leftmost minimum moves the data. -/
theorem firstMinimum_op_clear (x y : MinGen m k) {a : PureElement m k T} (ha : ClearLegs a) :
    (firstMinimum m k T₂ T).op x [a] y =
      if a.left = x.1 ∧ a.right = y.1 then
        ofOption (PureElement.ofData (belowMinimum x.1 x.2) (belowMinimum y.1 y.2)
          (weightBelow a.weight) (gensBelow a.gens))
      else 0 := by
  obtain ⟨h1, h2, g1, g2⟩ := ha
  have eW : MinimumQuotient.outWeight [a] = weightBelow a.weight := by
    funext t; simp [MinimumQuotient.outWeight, weightBelow]
  have eJ : outGens [a] = gensBelow a.gens := by simp [outGens, gensBelow]
  rw [firstMinimum_op_cons, eW, eJ]
  refine if_congr ⟨fun h => ⟨h.1.1.1, h.2.1.symm⟩, fun h =>
    ⟨⟨⟨h.1, rfl⟩, List.pairwise_singleton _ _, by simp⟩, h.2.symm, ?_⟩⟩ rfl rfl
  refine ⟨_, Or.inl ⟨⟨a, rfl, rfl, h1, h2, ?_⟩, (values_ofState _ _).2⟩⟩
  split_ifs <;> assumption

end MinimumQuotient

namespace MinPast

variable {Y Y' : CrossingState (m - 2) (k - 1) d} {w w' : MinGen m k}
  {X X' : CrossingState m k (d + 2)} {z z' : MinGen m k}

/-- Differences of counts at the two crossings agree. -/
theorem gaps_eq (hd : 1 ≤ d) (u v : MinGen m k) :
    gapI (windowAt d (belowMinimum u.1 u.2).1) (windowAt d (belowMinimum v.1 v.2).1) =
        gapI (windowAt (d + 2) u.1.1) (windowAt (d + 2) v.1.1) ∧
      gapJ (windowAt d (belowMinimum u.1 u.2).1) (windowAt d (belowMinimum v.1 v.2).1) =
        gapJ (windowAt (d + 2) u.1.1) (windowAt (d + 2) v.1.1) := by
  simp only [gapI, gapJ, atMid_windowAt,
    show ∀ n x, (windowAt n x).above = countFrom x (n + 1) from fun _ _ => rfl]
  rw [(isLowering_belowMinimum u).countFrom_eq hd, (isLowering_belowMinimum v).countFrom_eq hd,
    (isLowering_belowMinimum u).countFrom_eq (show 1 ≤ d + 1 by omega),
    (isLowering_belowMinimum v).countFrom_eq (show 1 ≤ d + 1 by omega),
    show d + 1 + 2 = d + 2 + 1 by omega]
  exact ⟨rfl, rfl⟩

/-- The one-input rule reads the same below and above. -/
theorem hasOne_iff (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z') (W : ℕ → ℕ) :
    HasOne Y Y' (weightBelow W) ↔ HasOne X X' W := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hd w w'
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner, h'.upper] at f₁
  rw [h'.above] at f₂
  simp only [HasOne, OneInput, h.upper, h'.upper, h.above, h'.above, g₁, g₂, f₁, f₂, true_and,
    h.corner, h'.corner, weightBelow_of_pos _ hd, weightBelow_of_pos _ (show 1 ≤ d + 1 by omega),
    show d + 1 + 2 = d + 2 + 1 by omega]

/-- The rule that removes a generator reads the same below and above. -/
theorem hasRemoving_iff (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z') (b : Bool)
    (W : ℕ → ℕ) : HasRemoving b Y Y' (weightBelow W) ↔ HasRemoving b X X' W := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hd w w'
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner, h'.upper] at f₁
  rw [h'.above] at f₂
  simp only [HasRemoving, Removing, h.upper, h'.upper, h.above, h'.above, g₁, g₂, f₁, f₂,
    true_and, h.corner, h'.corner, weightBelow_of_pos _ hd,
    weightBelow_of_pos _ (show 1 ≤ d + 1 by omega), show d + 1 + 2 = d + 2 + 1 by omega]

/-- The two-input rule reads the same below and above. -/
theorem hasTwo_iff (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z') (v : MinGen m k)
    (W W' : ℕ → ℕ) :
    HasTwo Y (belowMinimum v.1 v.2) Y' (weightBelow W) (weightBelow W') ↔
      HasTwo X v.1 X' W W' := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hd w v
  obtain ⟨g₃, g₄⟩ := gaps_eq hd v w'
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner, h'.upper] at f₁
  rw [h'.above] at f₂
  simp only [HasTwo, TwoInput, h.upper, h'.upper, h.above, h'.above, g₁, g₂, g₃, g₄, f₁, f₂,
    true_and, h.corner, h'.corner, weightBelow_of_pos _ hd,
    weightBelow_of_pos _ (show 1 ≤ d + 1 by omega), show d + 1 + 2 = d + 2 + 1 by omega]

/-- A term below is the moved term above. -/
theorem termOut_below (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z')
    {W : ℕ → ℕ} (hW : OutOK X X' W) (h1 : W 1 = 0) (h2 : W 2 = 0) {E : Finset ℕ}
    (hE : E ⊆ S ∩ Finset.Icc 1 m) (g1 : 1 ∉ E) (g2 : 2 ∉ E) :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
      (termOut S (d + 2) X X' W E) =
      termOut (minimumPoints 1 S) d Y Y' (weightBelow W) (gensBelow E) := by
  have low : ∀ t, t ≤ 2 → CrossingLocal.outWeight (d + 2) X X' W t = W t := fun t ht => by
    rw [CrossingLocal.outWeight, if_neg (by omega), if_neg (by omega)]
  have lowE : ∀ t, t ≤ 2 → (t ∈ E.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔ t ∈ E) :=
    fun t ht => by
      conv_lhs => rw [← Equiv.swap_apply_of_ne_of_ne (a := d + 2) (b := d + 2 + 1) (x := t)
        (by omega) (by omega)]
      exact (Equiv.injective _).mem_finset_image
  have eW : weightBelow (CrossingLocal.outWeight (d + 2) X X' W) =
      CrossingLocal.outWeight d Y Y' (weightBelow W) := by
    funext t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [CrossingLocal.outWeight, if_neg (by omega), if_neg (by omega)]
      rfl
    · rw [weightBelow_of_pos _ ht, CrossingLocal.outWeight, CrossingLocal.outWeight, h.corner,
        h'.corner, weightBelow_of_pos _ ht, weightBelow_of_pos _ hd,
        weightBelow_of_pos _ (show 1 ≤ d + 1 by omega), show d + 1 + 2 = d + 2 + 1 by omega]
      simp only [show t + 2 = d + 2 ↔ t = d by omega,
        show t + 2 = d + 2 + 1 ↔ t = d + 1 by omega]
  have eE : gensBelow (E.image (Equiv.swap (d + 2) (d + 2 + 1))) =
      (gensBelow E).image (Equiv.swap d (d + 1)) := by
    ext j
    have hmem : ∀ (U : Finset ℕ) (i a : ℕ),
        a ∈ U.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) a ∈ U := fun U i a => by
      conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) a]
      exact (Equiv.injective _).mem_finset_image
    rw [mem_gensBelow, hmem, hmem, mem_gensBelow,
      show Equiv.swap (d + 2) (d + 2 + 1) (j + 2) =
          if j = 0 then 2 else Equiv.swap d (d + 1) j + 2 by
        simp only [Equiv.swap_apply_def]; split_ifs <;> omega]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp
    · rw [if_neg (by omega)]
      refine and_congr_left fun _ => iff_of_true hj ?_
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have hP := hW.possible
  rw [termOut, termOut, h.lower hd, h'.lower hd]
  rcases ofData_cases (S := S.image (Equiv.swap (d + 2) (d + 2 + 1))) hP
    (image_swap_subset X.2.1 hE) with ⟨hv, e⟩ | ⟨p, e, p1, p2, p3, p4⟩
  · rw [e, ofOption, map_zero, PureElement.ofData, dif_neg]
    · rfl
    · intro ha
      refine ha.2.2.2.2 ?_
      rw [h.below, h'.below] at hP hv
      rw [← eW]
      exact vanishes_weightBelow z z' hP ((low 1 (by omega)).trans h1)
        ((low 2 le_rfl).trans h2) hv
  · rw [e, ofOption, extend_basisElem, firstMinimum_op_clear _ _ ⟨by rw [p3, low 1 (by omega), h1],
      by rw [p3, low 2 le_rfl, h2], by rwa [p4, lowE 1 (by omega)],
      by rwa [p4, lowE 2 le_rfl]⟩, if_pos ⟨p1.trans h.below, p2.trans h'.below⟩, p3, p4, eW, eE]

/-- A rise is moved. -/
theorem raise_weightBelow {j : ℕ} (hj : 1 ≤ j) (W : ℕ → ℕ) :
    weightBelow (SlicePure.raise (j + 2) W) = SlicePure.raise j (weightBelow W) := by
  funext t
  simp only [weightBelow, SlicePure.raise]
  split_ifs <;> omega

/-- Terms with one input are moved. -/
theorem oneTerms_below (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z')
    {W : ℕ → ℕ} (hP : Possible m X.upper.1 X'.upper.1 W) (h1 : W 1 = 0) (h2 : W 2 = 0)
    {J : Finset ℕ} (hJ : J ⊆ S ∩ Finset.Icc 1 m) (g1 : 1 ∉ J) (g2 : 2 ∉ J) :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
      (oneTerms S X X' W J) =
      oneTerms (minimumPoints 1 S) Y Y' (weightBelow W) (gensBelow J) := by
  have hside : ∀ b, side (d + 2) b = side d b + 2 ∧ 1 ≤ side d b := fun b => by
    cases b <;> simp [side]; omega
  simp only [oneTerms, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · rw [apply_ite (extend _), map_zero]
    by_cases hh : HasOne X X' W
    · rw [if_pos hh, if_pos ((h.hasOne_iff hd h' W).2 hh),
        h.termOut_below hd h' (outOK_oneInput hP hh) h1 h2 hJ g1 g2]
    · rw [if_neg hh, if_neg fun e => hh ((h.hasOne_iff hd h' W).1 e)]
  · obtain ⟨es, hs⟩ := hside b
    have hcond : side d b ∈ gensBelow J ∧ HasRemoving b Y Y' (weightBelow W) ↔
        side (d + 2) b ∈ J ∧ HasRemoving b X X' W := by
      rw [mem_gensBelow, h.hasRemoving_iff hd h', es, and_iff_right hs]
    rw [apply_ite (extend _), map_zero]
    by_cases hh : side (d + 2) b ∈ J ∧ HasRemoving b X X' W
    · have hr : ∀ t, t ≤ 2 → SlicePure.raise (side (d + 2) b) W t = W t := fun t ht => by
        simp only [SlicePure.raise]; split_ifs <;> omega
      rw [if_pos hh, if_pos (hcond.2 hh),
        h.termOut_below hd h' (outOK_removing hh.2.1 hP hh.2.2) ((hr 1 (by omega)).trans h1)
          ((hr 2 le_rfl).trans h2) ((Finset.erase_subset _ _).trans hJ)
          (fun e => g1 (Finset.mem_of_mem_erase e)) (fun e => g2 (Finset.mem_of_mem_erase e)),
        es, raise_weightBelow hs]
      congr 1
      ext j
      simp only [mem_gensBelow, Finset.mem_erase, ne_eq, Nat.add_right_cancel_iff]
      tauto
    · rw [if_neg hh, if_neg fun e => hh (hcond.1 e)]

/-- Terms with two inputs are moved, through a state with a generator below. -/
theorem twoTerms_below (hd : 1 ≤ d) (h : MinPast Y w X z) (h' : MinPast Y' w' X' z')
    (v : MinGen m k) {W W' : ℕ → ℕ} (hP : Possible m X.upper.1 v.1.1 W)
    (hP' : Possible m v.1.1 X'.upper.1 W') (h1 : W 1 = 0) (h2 : W 2 = 0) (h1' : W' 1 = 0)
    (h2' : W' 2 = 0) {J J' : Finset ℕ} (hJ : J ⊆ S ∩ Finset.Icc 1 m) (g1 : 1 ∉ J) (g2 : 2 ∉ J)
    (hJ' : J' ⊆ S ∩ Finset.Icc 1 m) (g1' : 1 ∉ J') (g2' : 2 ∉ J') :
    extend (fun b => (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
        (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).op z [b] z')
      (twoTerms S X v.1 X' W W' J J') =
      twoTerms (minimumPoints 1 S) Y (belowMinimum v.1 v.2) Y' (weightBelow W) (weightBelow W')
        (gensBelow J) (gensBelow J') := by
  have hdisj : Disjoint (gensBelow J) (gensBelow J') ↔ Disjoint J J' := by
    simp only [Finset.disjoint_left, mem_gensBelow]
    refine ⟨fun hh a ha ha' => ?_, fun hh a ha ha' => hh ha.2 ha'.2⟩
    have hm := Finset.mem_Icc.1 (Finset.mem_inter.1 (hJ ha)).2
    have h3 : 3 ≤ a := by
      by_contra hlt
      rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
      exacts [g1 ha, g2 ha]
    refine hh (a := a - 2) ⟨by omega, ?_⟩ ⟨by omega, ?_⟩ <;> rwa [show a - 2 + 2 = a by omega]
  have hw : (fun t => weightBelow W t + weightBelow W' t) = weightBelow fun t => W t + W' t := by
    funext t; unfold weightBelow; split_ifs <;> rfl
  have hu : gensBelow J ∪ gensBelow J' = gensBelow (J ∪ J') := by
    ext j
    simp only [mem_gensBelow, Finset.mem_union]
    tauto
  simp only [twoTerms, h.hasTwo_iff hd h', hdisj, hw, hu]
  rw [apply_ite (extend _), map_zero]
  by_cases hh : HasTwo X v.1 X' W W' ∧ Disjoint J J'
  · rw [if_pos hh, if_pos hh, h.termOut_below hd h' (outOK_twoInput hP hP' hh.1) (by simp [h1, h1'])
      (by simp [h2, h2']) (Finset.union_subset hJ hJ') (by simp [g1, g1']) (by simp [g2, g2'])]
  · rw [if_neg hh, if_neg hh]

end MinPast

end BorderedKnot
