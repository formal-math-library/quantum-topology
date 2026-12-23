/-
Exchanging two neighbouring strands of a finger that are in different layers below it.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Shift
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Places
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# The exchange in layers

Below the finger `1` the strands come in layers and rise to their places, those of two
neighbouring columns each in a layer of its own.  Undoing the rise, pushing one of these layers one
way and the other the other and rising again is a motion of space that exchanges the two columns
and keeps everything far from the finger.

## Main definitions

* `Canon.CraneYetter.IsSplitPair`: two neighbouring columns in layers of their own;
* `Canon.CraneYetter.riseShare`, `columnReach`: the share of a rise done at a height and the share
  of a push at a point of the plane.

## Main results

* `Canon.CraneYetter.exists_layeredMove`: the motion, with what it does to a rising strand.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The columns `p` and the next are in layers of their own, all layers being small. -/
abbrev IsSplitPair (p : Fin 3) (lay : Fin 4 → ℤ) : Prop :=
  (∀ m, |lay m| ≤ 2) ∧ lay p.castSucc ≠ lay p.succ ∧
    ∀ m, m ≠ p.castSucc → m ≠ p.succ → lay m ≠ lay p.castSucc ∧ lay m ≠ lay p.succ

/-- How much of the rise from its layer to its place a strand has done at a height. -/
def riseShare (y : ℝ) : ℝ := smoothTransition (2 * y - 44)

/-- Nearly one near a column: the share of a column at a place across the finger. -/
def columnShare (m : Fin 4) (u : ℝ) : ℝ :=
  unitClamp (500 * (13 / 2000 - |u - (strandPlace m).1|))

/-- The lift that takes strands in their layers to their places. -/
def layerLift (lay : Fin 4 → ℤ) (w : E) : ℝ :=
  riseShare (w 1) * (∑ m, columnShare m (w 0 - 16) * ((strandPlace m).2 - lay m)) *
    unitClamp (1 / 6 * (9 - |w 2|))

/-- The share of the push of the column at `x` over a point of the plane: all of it left of the
column, as far as a unit low down and next to the column in the finger. -/
def columnReach (x u y : ℝ) : ℝ :=
  min (unitClamp ((u + 6 / 5 * (1 - unitClamp (y - 41 / 2)) +
        unitClamp (y - 41 / 2) * (1 / 40 - x)) /
      (3 / 5 * (1 - unitClamp (y - 41 / 2)) + unitClamp (y - 41 / 2) / 50)))
    (unitClamp ((x + 21 / 1000 - u) / (16 / 1000)))

/-- The push of one layer one way and of the other the other way. -/
def pairPush (p : Fin 3) (lay : Fin 4 → ℤ) (w : E) : ℝ :=
  ((strandPlace p.succ).1 - (strandPlace p.castSucc).1) *
    (unitClamp (4 * (1 / 2 - |w 2 - lay p.castSucc|)) *
        columnReach (strandPlace p.castSucc).1 (w 0 - 16) (w 1) -
      unitClamp (4 * (1 / 2 - |w 2 - lay p.succ|)) *
        columnReach (strandPlace p.succ).1 (w 0 - 16) (w 1))

theorem riseShare_mem (y : ℝ) : riseShare y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem riseShare_of_le {y : ℝ} (h : y ≤ 22) : riseShare y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem riseShare_of_ge {y : ℝ} (h : 45 / 2 ≤ y) : riseShare y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem columnShare_ne_zero {m : Fin 4} {u : ℝ} (h : columnShare m u ≠ 0) :
    |u - (strandPlace m).1| < 13 / 2000 := by
  contrapose! h
  exact unitClamp_of_nonpos (by linarith)

theorem column_unique {m m' : Fin 4} {u : ℝ} (h : |u - (strandPlace m).1| < 13 / 2000)
    (h' : |u - (strandPlace m').1| < 13 / 2000) : m = m' := by
  rw [abs_lt] at h h'
  fin_cases m <;> fin_cases m' <;> first | rfl | (simp [strandPlace] at h h'; linarith)

/-- Near a column only its share counts. -/
theorem sum_columnShare_of_near {m : Fin 4} {u : ℝ} (h : |u - (strandPlace m).1| ≤ 1 / 250)
    (f : Fin 4 → ℝ) : ∑ i, columnShare i u * f i = f m := by
  rw [Finset.sum_eq_single m (fun i _ hi => ?_) (by simp), columnShare,
    unitClamp_of_one_le (by linarith), one_mul]
  exact mul_eq_zero_of_left (by_contra fun hne =>
    hi (column_unique (columnShare_ne_zero hne) (h.trans_lt (by norm_num)))) _

theorem abs_sum_columnShare_le (u : ℝ) {f : Fin 4 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) : |∑ i, columnShare i u * f i| ≤ C := by
  by_cases h : ∃ m, columnShare m u ≠ 0
  · obtain ⟨m, hm⟩ := h
    rw [Finset.sum_eq_single m (fun i _ hi => mul_eq_zero_of_left (by_contra fun hne =>
      hi (column_unique (columnShare_ne_zero hne) (columnShare_ne_zero hm))) _) (by simp), abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le _)).trans (hf m)
  · push Not at h
    simp [h, hC]

theorem abs_layerTarget_le {lay : Fin 4 → ℤ} (hl : ∀ m, |lay m| ≤ 2) (m : Fin 4) :
    |(strandPlace m).2 - lay m| ≤ 81 / 40 := by
  have := (abs_strandPlace_le m).2
  have h : |(lay m : ℝ)| ≤ 2 := by exact_mod_cast hl m
  linarith [abs_sub (strandPlace m).2 (lay m : ℝ)]

theorem exists_layerLift {lay : Fin 4 → ℤ} (hl : ∀ m, |lay m| ≤ 2) :
    ∃ H : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => H q.1 q.2) ∧
      (Continuous fun q : ℝ × E => (H q.1).symm q.2) ∧
      ∀ t w, H t w = w + (unitClamp t * layerLift lay w) • !₂[0, 0, 1] := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  have hS := fun u => abs_sum_columnShare_le u (C := 81 / 40) (by norm_num) (abs_layerTarget_le hl)
  refine exists_homeomorph_family (f := layerLift lay) ?_ (L := 1 / 2) (C := 3) (by norm_num)
    (fun w a b => ?_) fun w => ?_
  · unfold layerLift riseShare columnShare
    fun_prop (disch := exact smoothTransition.continuous)
  · simp only [layerLift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one]
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (riseShare_mem _).1]
    have h1 : |unitClamp (1 / 6 * (9 - |w 2 + a|)) -
        unitClamp (1 / 6 * (9 - |w 2 + b|))| ≤ 1 / 6 * |a - b| := by
      refine (abs_unitClamp_sub_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), sub_sub_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans_eq ?_) (by norm_num)
      rw [add_sub_add_left_eq_sub, abs_sub_comm]
    have h2 := mul_le_mul (mul_le_mul (riseShare_mem (w 1)).2 (hS (w 0 - 16)) (abs_nonneg _)
      zero_le_one) h1 (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg (a - b)]
  · simp only [layerLift, abs_mul, abs_of_nonneg (riseShare_mem _).1]
    calc _ ≤ 1 * (81 / 40) * 1 := mul_le_mul (mul_le_mul (riseShare_mem _).2 (hS _) (abs_nonneg _)
          zero_le_one) (abs_unitClamp_le _) (abs_nonneg _) (by norm_num)
      _ ≤ (3 : ℝ) := by norm_num

theorem abs_columnReach_le (x u y : ℝ) : |columnReach x u y| ≤ 1 := by
  refine abs_le.2 ⟨?_, (min_le_right _ _).trans (unitClamp_mem _).2⟩
  exact le_min (by linarith [(unitClamp_mem ((u + 6 / 5 * (1 - unitClamp (y - 41 / 2)) +
    unitClamp (y - 41 / 2) * (1 / 40 - x)) / (3 / 5 * (1 - unitClamp (y - 41 / 2)) +
      unitClamp (y - 41 / 2) / 50))).1]) (by linarith [(unitClamp_mem ((x + 21 / 1000 - u) /
        (16 / 1000))).1])

theorem abs_columnReach_sub_le (x u v y : ℝ) :
    |columnReach x u y - columnReach x v y| ≤ 125 / 2 * |u - v| := by
  obtain ⟨μ0, μ1⟩ := unitClamp_mem (y - 41 / 2)
  have hden : 1 / 50 ≤ 3 / 5 * (1 - unitClamp (y - 41 / 2)) + unitClamp (y - 41 / 2) / 50 := by
    linarith
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
    refine (abs_unitClamp_sub_le _ _).trans ?_
  · rw [← sub_div, abs_div, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      abs_of_pos (a := _ + _) (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hden (abs_nonneg (u - v)), abs_nonneg (u - v)]
  · rw [← sub_div, abs_div, sub_sub_sub_cancel_left, abs_sub_comm, abs_of_pos (a := (16 / 1000 : ℝ))
      (by norm_num)]
    linarith

theorem columnReach_low {x u y : ℝ} (hy : y ≤ 41 / 2) (hu : u ≤ x + 1 / 200) :
    columnReach x u y = unitClamp ((u + 6 / 5) / (3 / 5)) := by
  rw [columnReach, unitClamp_of_nonpos (show y - 41 / 2 ≤ 0 by linarith),
    unitClamp_of_one_le (t := (x + 21 / 1000 - u) / (16 / 1000))
      (by rw [le_div_iff₀] <;> linarith), min_eq_left (by simpa using (unitClamp_mem _).2)]
  norm_num

theorem columnReach_near {x u : ℝ} (hx : |x| ≤ 1 / 40) (h : |u - x| ≤ 1 / 250) (y : ℝ) :
    columnReach x u y = 1 := by
  obtain ⟨μ0, μ1⟩ := unitClamp_mem (y - 41 / 2)
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [columnReach, unitClamp_of_one_le, unitClamp_of_one_le, min_self]
  · rw [le_div_iff₀] <;> linarith
  · rw [one_le_div (by nlinarith)]
    nlinarith

theorem columnReach_far {x u : ℝ} (hx : |x| ≤ 1 / 40) (h : 6 / 5 ≤ |u|) (y : ℝ) :
    columnReach x u y = 0 := by
  obtain ⟨μ0, μ1⟩ := unitClamp_mem (y - 41 / 2)
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  rcases le_abs.1 h with h | h
  · rw [columnReach, unitClamp_of_nonpos (t := (x + 21 / 1000 - u) / (16 / 1000))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
      min_eq_right (unitClamp_mem _).1]
  · rw [columnReach, unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (by nlinarith)), min_eq_left (unitClamp_mem _).1]

theorem levelShare_disjoint {i j : ℤ} (h : i ≠ j) (z : ℝ) :
    unitClamp (4 * (1 / 2 - |z - i|)) = 0 ∨ unitClamp (4 * (1 / 2 - |z - j|)) = 0 := by
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  have h2 := abs_sub_le (i : ℝ) z j
  rw [abs_sub_comm (i : ℝ) z] at h2
  rcases le_total (1 / 2) |z - i| with c | c
  · exact .inl (unitClamp_of_nonpos (by linarith))
  · exact .inr (unitClamp_of_nonpos (by linarith))

theorem abs_pairShift_le (p : Fin 3) :
    |(strandPlace p.succ).1 - (strandPlace p.castSucc).1| ≤ 14 / 1000 := by
  fin_cases p <;> simp [strandPlace] <;> norm_num

theorem exists_pairPush {p : Fin 3} {lay : Fin 4 → ℤ} (h : IsSplitPair p lay) :
    ∃ H : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => H q.1 q.2) ∧
      (Continuous fun q : ℝ × E => (H q.1).symm q.2) ∧
      ∀ t w, H t w = w + (unitClamp t * pairPush p lay w) • !₂[1, 0, 0] := by
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  refine exists_homeomorph_family (f := pairPush p lay) ?_ (L := 7 / 8) (C := 1) (by norm_num)
    (fun w a b => ?_) fun w => ?_
  · have hr : ∀ x, Continuous fun w : E => columnReach x (w 0 - 16) (w 1) := fun x => by
      unfold columnReach
      refine (continuous_unitClamp.comp (Continuous.div ?_ ?_ fun w => ?_)).min ?_
      · fun_prop
      · fun_prop
      · obtain ⟨μ0, μ1⟩ := unitClamp_mem (w 1 - 41 / 2)
        linarith
      · fun_prop
    unfold pairPush
    fun_prop
  · simp only [pairPush, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one]
    rw [← mul_sub, abs_mul]
    set k := unitClamp (4 * (1 / 2 - |w 2 - lay p.castSucc|))
    set k' := unitClamp (4 * (1 / 2 - |w 2 - lay p.succ|))
    have hk : ∀ (x : ℝ) t, |unitClamp t * columnReach x (w 0 + a - 16) (w 1) -
        unitClamp t * columnReach x (w 0 + b - 16) (w 1)| ≤ 125 / 2 * |a - b| := fun x t => by
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le t)).trans
        ((abs_columnReach_sub_le x _ _ _).trans_eq ?_)
      ring_nf
    refine (mul_le_mul (abs_pairShift_le p) (b := _) (d := 125 / 2 * |a - b|) ?_ (abs_nonneg _)
      (by norm_num)).trans (by linarith [abs_nonneg (a - b)])
    rcases levelShare_disjoint h.2.1 (w 2) with hk0 | hk0
    · rw [show k = 0 from hk0]
      simp only [zero_mul, zero_sub]
      rw [neg_sub_neg, abs_sub_comm]
      exact hk _ _
    · rw [show k' = 0 from hk0]
      simp only [zero_mul, sub_zero]
      exact hk _ _
  · simp only [pairPush, abs_mul]
    refine (mul_le_mul (abs_pairShift_le p) (d := 2) ?_ (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
    refine (abs_sub _ _).trans (le_trans (add_le_add (b := 1) (d := 1) ?_ ?_) (by norm_num)) <;>
      rw [abs_mul] <;> exact mul_le_one₀ (abs_unitClamp_le _) (abs_nonneg _)
        (abs_columnReach_le _ _ _)

/-- At the layer of a column the push is that of this column. -/
theorem pairPush_layer {p : Fin 3} {lay : Fin 4 → ℤ} (hp : IsSplitPair p lay) (m : Fin 4) {b : ℝ}
    (hb : |b| ≤ 1 / 4) (u y : ℝ) :
    pairPush p lay !₂[16 + u, y, (lay m : ℝ) + b] =
      ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 - (strandPlace m).1) *
        columnReach (strandPlace m).1 u y := by
  have one : unitClamp (4 * (1 / 2 - |b|)) = 1 := unitClamp_of_one_le (by linarith)
  have zero : ∀ i : ℤ, lay m ≠ i → unitClamp (4 * (1 / 2 - |(lay m : ℝ) + b - i|)) = 0 :=
    fun i hi => unitClamp_of_nonpos (by
      have h : (1 : ℝ) ≤ |(lay m : ℝ) - i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
      have h' := abs_sub ((lay m : ℝ) + b - i) b
      rw [show (lay m : ℝ) + b - i - b = lay m - i by ring] at h'
      linarith)
  simp only [pairPush, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_sub_cancel_left]
  rcases eq_or_ne m p.castSucc with rfl | h
  · rw [Equiv.swap_apply_left, add_sub_cancel_left, one, zero _ hp.2.1]
    ring
  rcases eq_or_ne m p.succ with rfl | h'
  · rw [Equiv.swap_apply_right, add_sub_cancel_left, one, zero _ hp.2.1.symm]
    ring
  · rw [Equiv.swap_apply_of_ne_of_ne h h', zero _ (hp.2.2 m h h').1, zero _ (hp.2.2 m h h').2,
      sub_self]
    ring

/-- At the layer of a column the lift takes a strand in it to its place. -/
theorem layerLift_layer {lay : Fin 4 → ℤ} (hl : ∀ i, |lay i| ≤ 2) (m : Fin 4) {a y b : ℝ}
    (hy : riseShare y = 0 ∨ |a| ≤ 1 / 250) (hb : |b| ≤ 1 / 4) :
    layerLift lay !₂[16 + ((strandPlace m).1 + a), y, (lay m : ℝ) + b] =
      ((strandPlace m).2 - lay m) * riseShare y := by
  simp only [layerLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_sub_cancel_left]
  rcases hy with h | h
  · simp [h]
  · have hm : |(lay m : ℝ)| ≤ 2 := by exact_mod_cast hl m
    rw [sum_columnShare_of_near (m := m) (by rwa [add_sub_cancel_left]),
      unitClamp_of_one_le (by linarith [abs_add_le (lay m : ℝ) b])]
    ring

theorem layeredMove_fixed {p : Fin 3} {lay : Fin 4 → ℤ} (hl : ∀ i, |lay i| ≤ 2) {w : E}
    (h : 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2|) : layerLift lay w = 0 ∧ pairPush p lay w = 0 := by
  rcases h with h | h
  · refine ⟨?_, ?_⟩
    · rw [layerLift, Finset.sum_eq_zero, mul_zero, zero_mul]
      intro m _
      refine mul_eq_zero_of_left (by_contra fun hne => ?_) _
      have := columnShare_ne_zero hne
      linarith [abs_sub_abs_le_abs_sub (w 0 - 16) (strandPlace m).1, (abs_strandPlace_le m).1]
    · simp only [pairPush, columnReach_far (abs_strandPlace_le _).1 h, mul_zero, sub_self]
  · refine ⟨?_, ?_⟩
    · rw [layerLift, unitClamp_of_nonpos (t := _ * _) (by linarith), mul_zero]
    · have h' : ∀ i, 1 / 2 ≤ |w 2 - lay i| := fun i => by
        have := abs_sub_abs_le_abs_sub (w 2) (lay i : ℝ)
        have hi : |(lay i : ℝ)| ≤ 2 := by exact_mod_cast hl i
        linarith
      rw [pairPush, unitClamp_of_nonpos (by linarith [h' p.castSucc]),
        unitClamp_of_nonpos (by linarith [h' p.succ])]
      simp

/-- The place of the strand of the column `m` at a stage of the exchange: to its layer, along
it to the exchanged column, and to the place there. -/
def exchangePlace (p : Fin 3) (lay : Fin 4 → ℤ) (m : Fin 4) (t : ℝ) : ℝ × ℝ :=
  ((strandPlace m).1 + unitClamp (3 * t - 1) *
      ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 - (strandPlace m).1),
    (strandPlace m).2 + unitClamp (3 * t) * ((lay m : ℝ) - (strandPlace m).2) +
      unitClamp (3 * t - 2) * ((strandPlace (Equiv.swap p.castSucc p.succ m)).2 - lay m))

/-- **The exchange in layers**, by stages. It keeps the heights and what is far from the finger
`1`, moves the strands where they are upright, and takes a strand that rises in a column to one
that rises in the exchanged column. -/
theorem exists_layeredMove {p : Fin 3} {lay : Fin 4 → ℤ} (hp : IsSplitPair p lay) :
    ∃ F : ℝ → E ≃ₜ E, (Continuous fun q : ℝ × E => F q.1 q.2) ∧ (∀ w, F 0 w = w) ∧
      (∀ t w, F t w 1 = w 1) ∧
      (∀ t, ∀ w : E, 6 / 5 ≤ |w 0 - 16| ∨ 9 ≤ |w 2| → F t w = w) ∧
      (∀ (m : Fin 4) (t a y b : ℝ), 45 / 2 ≤ y → |a| ≤ 1 / 250 → |b| ≤ 1 / 250 →
        F t !₂[16 + ((strandPlace m).1 + a), y, (strandPlace m).2 + b] =
          !₂[16 + ((exchangePlace p lay m t).1 + a), y, (exchangePlace p lay m t).2 + b]) ∧
      ∀ (m : Fin 4) (a y b : ℝ), riseShare y = 0 ∨ |a| ≤ 1 / 250 → |b| ≤ 1 / 4 →
        F 1 !₂[16 + ((strandPlace m).1 + a), y,
            (lay m : ℝ) + ((strandPlace m).2 - lay m) * riseShare y + b] =
          !₂[16 + ((strandPlace m).1 + a +
              ((strandPlace (Equiv.swap p.castSucc p.succ m)).1 - (strandPlace m).1) *
                columnReach (strandPlace m).1 ((strandPlace m).1 + a) y), y,
            (lay m : ℝ) + ((strandPlace (Equiv.swap p.castSucc p.succ m)).2 - lay m) *
              riseShare y + b] := by
  set lay' : Fin 4 → ℤ := lay ∘ Equiv.swap p.castSucc p.succ
  have hl' : ∀ i, |lay' i| ≤ 2 := fun i => hp.1 _
  obtain ⟨P, hPc, -, hP⟩ := exists_pairPush hp
  obtain ⟨U, -, hUc, hU⟩ := exists_layerLift hp.1
  obtain ⟨D, hDc, -, hD⟩ := exists_layerLift hl'
  have hy : ∀ t w, P t w 1 = w 1 ∧ U t w 1 = w 1 ∧ D t w 1 = w 1 := fun t w => by
    simp [hP, hU, hD]
  have c1 : ∀ {r : ℝ}, 1 ≤ r → unitClamp r = 1 := unitClamp_of_one_le
  refine ⟨fun t => ((U (3 * t)).symm.trans (P (3 * t - 1))).trans (D (3 * t - 2)), ?_,
    fun w => ?_, fun t w => ?_, fun t w hw => ?_, fun m t a y b hyy ha hb => ?_,
    fun m a y b hyr hb => ?_⟩
  · exact hDc.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
      (hPc.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        (hUc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)))))
  · have z : ∀ {r : ℝ}, r ≤ 0 → unitClamp r = 0 := unitClamp_of_nonpos
    have e : (U (3 * 0)).symm w = w := by
      rw [Homeomorph.symm_apply_eq, hU, z (by norm_num), zero_mul, zero_smul, add_zero]
    simp only [Homeomorph.trans_apply, e]
    rw [hP, z (by norm_num), zero_mul, zero_smul, add_zero, hD, z (by norm_num), zero_mul,
      zero_smul, add_zero]
  · simp only [Homeomorph.trans_apply]
    rw [(hy _ _).2.2, (hy _ _).1]
    conv_rhs => rw [← (U (3 * t)).apply_symm_apply w, (hy _ _).2.1]
  · have hf := layeredMove_fixed (p := p) hp.1 hw
    have e : (U (3 * t)).symm w = w := by
      rw [Homeomorph.symm_apply_eq, hU, hf.1, mul_zero, zero_smul, add_zero]
    simp only [Homeomorph.trans_apply, e]
    rw [hP, hf.2, mul_zero, zero_smul, add_zero, hD, (layeredMove_fixed (p := p) hl' hw).1,
      mul_zero, zero_smul, add_zero]
  · set x := (strandPlace m).1
    set z := (strandPlace m).2
    set m' := Equiv.swap p.castSucc p.succ m with hm'
    set l : ℝ := (lay m : ℝ)
    have hl : |l| ≤ 2 := by simp only [l]; exact_mod_cast hp.1 m
    have hr : riseShare y = 1 := riseShare_of_ge hyy
    have hb' : |b| ≤ 1 / 4 := hb.trans (by norm_num)
    have hlift : layerLift lay !₂[16 + (x + a), y,
        z + unitClamp (3 * t) * (l - z) + b] = z - l := by
      have hz : |z + unitClamp (3 * t) * (l - z) + b| ≤ 3 := by
        have := unitClamp_mem (3 * t)
        have hzb : |z| ≤ 1 / 40 := (abs_strandPlace_le m).2
        obtain ⟨l1, l2⟩ := abs_le.1 hl
        obtain ⟨z1, z2⟩ := abs_le.1 hzb
        obtain ⟨b1, b2⟩ := abs_le.1 hb'
        rw [abs_le]
        constructor <;> nlinarith [this.1, this.2]
      simp only [layerLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_sub_cancel_left]
      rw [hr, sum_columnShare_of_near (m := m) (by rwa [add_sub_cancel_left]),
        c1 (by linarith)]
      ring
    have eU : (U (3 * t)).symm !₂[16 + (x + a), y, z + b] =
        !₂[16 + (x + a), y, z + unitClamp (3 * t) * (l - z) + b] := by
      rw [Homeomorph.symm_apply_eq, hU, hlift]
      ext i; fin_cases i <;> simp <;> ring
    have e1 : P (3 * t - 1) !₂[16 + (x + a), y, z + unitClamp (3 * t) * (l - z) + b] =
        !₂[16 + ((exchangePlace p lay m t).1 + a), y, z + unitClamp (3 * t) * (l - z) + b] := by
      rw [hP]
      rcases le_or_gt (3 * t - 1) 0 with h | h
      · rw [unitClamp_of_nonpos h, zero_mul, zero_smul, add_zero, exchangePlace,
          unitClamp_of_nonpos h, zero_mul, add_zero]
      · rw [c1 (show (1 : ℝ) ≤ 3 * t by linarith), one_mul, add_sub_cancel,
          pairPush_layer hp m hb' (x + a) y, columnReach_near (abs_strandPlace_le m).1
            (by rwa [add_sub_cancel_left])]
        ext i; fin_cases i <;> simp [exchangePlace, x] <;> ring
    simp only [Homeomorph.trans_apply, eU, e1, hD]
    rcases le_or_gt (3 * t - 2) 0 with h | h
    · rw [unitClamp_of_nonpos h, zero_mul, zero_smul, add_zero]
      simp [exchangePlace, unitClamp_of_nonpos h, z, l]
    · have u1 := c1 (show (1 : ℝ) ≤ 3 * t by linarith)
      have u2 := c1 (show (1 : ℝ) ≤ 3 * t - 1 by linarith)
      have eD := layerLift_layer hl' m' (a := a) (y := y) (.inr ha) hb'
      rw [show lay' m' = lay m by simp [lay', hm'], hr, mul_one] at eD
      simp only [exchangePlace, u1, u2, one_mul, add_sub_cancel, z, l, ← hm']
      rw [eD]
      ext i; fin_cases i <;> simp <;> ring
  · set x := (strandPlace m).1
    set m' := Equiv.swap p.castSucc p.succ m with hm'
    set l : ℝ := (lay m : ℝ) with hldef
    set s : E := !₂[16 + (x + a), y, l + b] with hs
    have eU : U (3 * 1) s =
        !₂[16 + (x + a), y, l + ((strandPlace m).2 - l) * riseShare y + b] := by
      rw [hU, c1 (by norm_num), one_mul, layerLift_layer hp.1 m hyr hb]
      ext i; fin_cases i <;> simp [hs, hldef]; ring
    rw [← eU]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [hP, c1 (by norm_num), one_mul, pairPush_layer hp m hb (x + a) y]
    set r := ((strandPlace m').1 - x) * columnReach x (x + a) y
    have hr : riseShare y = 0 ∨ |x + a + r - (strandPlace m').1| ≤ 1 / 250 := hyr.imp id fun h => by
      have e : columnReach x (x + a) y = 1 :=
        columnReach_near (abs_strandPlace_le m).1 (by rwa [add_sub_cancel_left]) y
      simp only [r, e]; ring_nf; exact h
    have eD := layerLift_layer hl' m' (a := x + a + r - (strandPlace m').1) (y := y) hr hb
    rw [add_sub_cancel, show lay' m' = lay m by simp [lay', hm']] at eD
    have es : s + r • !₂[(1 : ℝ), 0, 0] = !₂[16 + (x + a + r), y, l + b] := by
      ext i; fin_cases i <;> simp [hs]; ring
    rw [es, hD, c1 (by norm_num), one_mul, eD]
    ext i; fin_cases i <;> simp [hldef]; ring

end Canon.CraneYetter

end
