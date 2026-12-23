/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.Lemmas.CWComplex.TorusSquare
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The boundary of the torus square, read clockwise

The boundary of the square of the torus is run through clockwise from its upper right corner, one
side for each edge of an edge path.  The speed is chosen so that the path of the edge path is the
characteristic map of the square along one periodic parametrisation of the boundary.
-/

open Set Metric Real Topology Topology.CWComplex TorusSquare

noncomputable section

namespace ComplementaryLemmas.TorusFlags

/-- A path that runs through an edge along a monotone coordinate traverses the edge. -/
lemma traversesEdge {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C] {x y : Y}
    (δ : Path x y) (e : cell C 1) (up : Bool) (w : ℝ → ℝ)
    (hδ : ∀ s : unitInterval, δ s = map 1 e fun _ => w s) (hw : w '' Ioo 0 1 = Ioo (-1) 1)
    (hmono : if up then StrictMonoOn w (Ioo 0 1) else StrictAntiOn w (Ioo 0 1)) :
    TraversesEdge δ e up := by
  have hsrc : ∀ s : unitInterval, s ∈ Ioo (0 : unitInterval) 1 →
      (map 1 e).symm (δ s) 0 = w s := fun s hs => by
    have hm : (fun _ : Fin 1 => w s) ∈ (map 1 e).source := by
      rw [source_eq, mem_ball_one]
      exact hw ▸ mem_image_of_mem w ⟨hs.1, hs.2⟩
    rw [hδ, (map 1 e).left_inv hm]
  refine ⟨?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun _ => w s, mem_ball_one.2 (hw ▸ mem_image_of_mem w ⟨hs.1, hs.2⟩), (hδ s).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨s, hs, hws⟩ : v 0 ∈ w '' Ioo 0 1 := hw ▸ mem_ball_one.1 hv
      refine ⟨⟨s, hs.1.le, hs.2.le⟩, ⟨hs.1, hs.2⟩, ?_⟩
      rw [hδ]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      exact hws
  · cases up
    · intro a ha b hb hab
      beta_reduce
      rw [hsrc a ha, hsrc b hb]
      exact (show StrictAntiOn w (Ioo 0 1) from hmono) ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩ hab
    · intro a ha b hb hab
      beta_reduce
      rw [hsrc a ha, hsrc b hb]
      exact (show StrictMonoOn w (Ioo 0 1) from hmono) ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩ hab

/-- The number of quarter turns made at the time `s` of the first turn: the four sides are run
through over `[0, 1/2]`, `[1/2, 3/4]`, `[3/4, 7/8]` and `[7/8, 1]`, as in an iterated composition of
paths. -/
def turns (s : ℝ) : ℝ := max (2 * s) (max (4 * s - 1) (8 * s - 4))

/-- The number of quarter turns increases with time. -/
lemma strictMono_turns : StrictMono turns := fun a b h =>
  max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith))

/-- The number of quarter turns depends continuously on time. -/
lemma continuous_turns : Continuous turns := by
  unfold turns
  fun_prop

/-- At the start no turn is made. -/
@[simp] lemma turns_zero : turns 0 = 0 := by norm_num [turns]

/-- At the end all four quarter turns are made. -/
@[simp] lemma turns_one : turns 1 = 4 := by norm_num [turns]

/-- The angle at the time `t`, decreasing by `2 * π` in every unit of time. -/
def angle (t : ℝ) : ℝ := π / 4 - π / 2 * (4 * ⌊t⌋ + turns (Int.fract t))

/-- The angle decreases with time. -/
lemma strictAnti_angle : StrictAnti angle := by
  intro s t hst
  have h : 4 * (⌊s⌋ : ℝ) + turns (Int.fract s) < 4 * (⌊t⌋ : ℝ) + turns (Int.fract t) := by
    rcases (Int.floor_le_floor hst.le).eq_or_lt with hf | hf
    · rw [hf]
      refine add_lt_add_right (strictMono_turns ?_) _
      rw [Int.fract, Int.fract, hf]
      exact sub_lt_sub_right hst _
    · have h1 : turns (Int.fract s) < 4 := turns_one ▸ strictMono_turns (Int.fract_lt_one s)
      have h2 : 0 ≤ turns (Int.fract t) :=
        turns_zero ▸ strictMono_turns.monotone (Int.fract_nonneg t)
      have h3 : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast hf
      linarith
  have := mul_lt_mul_of_pos_left h (half_pos pi_pos)
  simp only [angle]
  linarith

/-- The boundary of the square `[-1, 1]²`, run through clockwise from the upper right corner, once
in every unit of time. -/
def boundaryRun (t : ℝ) : Fin 2 → ℝ := squareLoop (angle t)

/-- The position on the boundary depends on the fractional part of the time. -/
lemma boundaryRun_eq (t : ℝ) :
    boundaryRun t = squareLoop (π / 4 - π / 2 * turns (Int.fract t)) := by
  rw [boundaryRun, angle, ← squareLoop_add_int_mul_two_pi _ ⌊t⌋]
  congr 1
  ring

/-- The boundary is run through periodically. -/
lemma periodic_boundaryRun : Function.Periodic boundaryRun 1 := fun t => by
  rw [boundaryRun_eq, boundaryRun_eq, Int.fract_add_one]

/-- The point of the unit circle in the direction `t` is not zero. -/
lemma direction_ne_zero (t : ℝ) : (![cos t, sin t] : Fin 2 → ℝ) ≠ 0 := fun h => by
  have h0 : cos t = 0 := congrFun h 0
  have h1 : sin t = 0 := congrFun h 1
  simpa [h0, h1] using sin_sq_add_cos_sq t

/-- The square loop is the radial projection of the unit circle to the boundary of the square. -/
lemma squareLoop_eq (t : ℝ) : squareLoop t = ‖![cos t, sin t]‖⁻¹ • ![cos t, sin t] := by
  simp only [squareLoop, Units.val_one, Int.cast_one, one_mul]

/-- The square loop lies on the boundary of the square. -/
lemma norm_squareLoop (t : ℝ) : ‖squareLoop t‖ = 1 := by
  rw [squareLoop_eq, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (direction_ne_zero t))]

/-- The square loop is continuous. -/
lemma continuous_squareLoop : Continuous squareLoop := by
  have hc : Continuous fun t => (![cos t, sin t] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_cos
    · exact continuous_sin
  rw [funext squareLoop_eq]
  exact (hc.norm.inv₀ fun t => norm_ne_zero_iff.2 (direction_ne_zero t)).smul hc

/-- The square loop is a positive multiple of the point of the unit circle in the same direction. -/
lemma exists_squareLoop_eq (t : ℝ) : ∃ r : ℝ, 0 < r ∧ squareLoop t = ![r * cos t, r * sin t] :=
  ⟨‖![cos t, sin t]‖⁻¹, inv_pos.2 (norm_pos_iff.2 (direction_ne_zero t)), by
    rw [squareLoop_eq, Matrix.smul_vec2, smul_eq_mul, smul_eq_mul]⟩

/-- Two directions with the same point on the square loop differ by a multiple of `2 * π`. -/
lemma exists_sub_eq_of_squareLoop_eq {s t : ℝ} (h : squareLoop s = squareLoop t) :
    ∃ k : ℤ, s - t = 2 * π * k := by
  obtain ⟨r, hr, hs⟩ := exists_squareLoop_eq s
  obtain ⟨q, hq, ht⟩ := exists_squareLoop_eq t
  rw [hs, ht] at h
  have h0 : r * cos s = q * cos t := congrFun h 0
  have h1 : r * sin s = q * sin t := congrFun h 1
  have h2 : r ^ 2 = q ^ 2 := by
    linear_combination (r * cos s + q * cos t) * h0 + (r * sin s + q * sin t) * h1 -
      r ^ 2 * sin_sq_add_cos_sq s + q ^ 2 * sin_sq_add_cos_sq t
  have h3 : r = q := (sq_eq_sq₀ hr.le hq.le).1 h2
  subst h3
  exact Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1))

/-- Every point of the boundary of the square lies on the square loop. -/
lemma exists_eq_squareLoop {u : Fin 2 → ℝ} (hu : ‖u‖ = 1) : ∃ t, squareLoop t = u := by
  have hz : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := fun h => by
    have h0 : u = 0 := by
      funext i
      fin_cases i
      · exact congrArg Complex.re h
      · exact congrArg Complex.im h
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  refine ⟨Complex.arg ⟨u 0, u 1⟩, squareLoop_one_eq (inv_pos.2 (norm_pos_iff.2 hz)) hu ?_⟩
  rw [Complex.cos_arg hz, Complex.sin_arg]
  funext i
  fin_cases i
  · simp [div_eq_inv_mul]
  · simp [div_eq_inv_mul]

/-- The boundary is run through continuously. -/
lemma continuous_boundaryRun : Continuous boundaryRun := by
  rw [funext boundaryRun_eq]
  refine ContinuousOn.comp_fract'' (f := fun s => squareLoop (π / 4 - π / 2 * turns s))
    (continuous_squareLoop.comp
      (continuous_const.sub (continuous_const.mul continuous_turns))).continuousOn ?_
  rw [turns_zero, turns_one, ← squareLoop_add_int_mul_two_pi (π / 4 - π / 2 * 4) 1]
  congr 1
  push_cast
  ring

/-- In one unit of time no point of the boundary is met twice. -/
lemma injOn_boundaryRun : InjOn boundaryRun (Ico 0 1) := by
  intro s hs t ht h
  rw [boundaryRun_eq, boundaryRun_eq, Int.fract_eq_self.2 hs, Int.fract_eq_self.2 ht] at h
  obtain ⟨k, hk⟩ := exists_sub_eq_of_squareLoop_eq h
  have h4 : ∀ a ∈ Ico (0 : ℝ) 1, turns a ∈ Ico (0 : ℝ) 4 := fun a ha =>
    ⟨turns_zero ▸ strictMono_turns.monotone ha.1, turns_one ▸ strictMono_turns ha.2⟩
  have hk' : turns t - turns s = 4 * k := mul_left_cancel₀ (half_pos pi_pos).ne'
    (show π / 2 * (turns t - turns s) = π / 2 * (4 * k) by linarith)
  have h1 : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < k := by linarith [(h4 s hs).2, (h4 t ht).1]
    exact_mod_cast this
  have h2 : k < 1 := by
    have : (k : ℝ) < 1 := by linarith [(h4 s hs).1, (h4 t ht).2]
    exact_mod_cast this
  obtain rfl : k = 0 := by omega
  exact strictMono_turns.injective (by push_cast at hk'; linarith)

/-- The whole boundary of the square is run through. -/
lemma range_boundaryRun : range boundaryRun = sphere 0 1 := by
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (norm_squareLoop _)
  · obtain ⟨α, rfl⟩ := exists_eq_squareLoop (mem_sphere_zero_iff_norm.1 hu)
    have h2π : 0 < 2 * π := by positivity
    have hs := toIcoMod_mem_Ico' h2π (π / 4 - α)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Ico zero_le_one continuous_turns.continuousOn
      (show toIcoMod h2π 0 (π / 4 - α) / (π / 2) ∈ Ico (turns 0) (turns 1) by
        rw [turns_zero, turns_one, mem_Ico, le_div_iff₀ (half_pos pi_pos),
          div_lt_iff₀ (half_pos pi_pos)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    refine ⟨t, ?_⟩
    rw [boundaryRun_eq, Int.fract_eq_self.2 ht, hts, mul_div_cancel₀ _ (half_pos pi_pos).ne',
      ← squareLoop_add_int_mul_two_pi α (toIcoDiv h2π 0 (π / 4 - α))]
    congr 1
    rw [toIcoMod, zsmul_eq_mul]
    ring

/-- The position along a side, counted against the direction of the run. -/
def position (s : ℝ) : ℝ := tan (π / 4 - s * (π / 2))

/-- The angle `π / 4 - s * (π / 2)` of a time `s` in `[0, 1]` lies in `[-π / 4, π / 4]`. -/
lemma sub_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    π / 4 - s * (π / 2) ∈ Icc (-(π / 4)) (π / 4) := by
  constructor <;> nlinarith [hs.1, hs.2, pi_pos]

/-- The position along a side decreases. -/
lemma strictAntiOn_position : StrictAntiOn position (Ioo 0 1) := by
  intro a ha b hb hab
  have ha' := sub_mem_Icc (Ioo_subset_Icc_self ha)
  have hb' := sub_mem_Icc (Ioo_subset_Icc_self hb)
  refine strictMonoOn_tan ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  all_goals nlinarith [ha'.1, ha'.2, hb'.1, hb'.2, pi_pos]

/-- The position along a side takes all values between `-1` and `1`. -/
lemma image_position : position '' Ioo 0 1 = Ioo (-1) 1 := by
  have h := image_tan_sub 0
  simp only [sub_zero, add_zero] at h
  rw [← h]
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨π / 4 - s * (π / 2), ⟨by nlinarith [hs.2, pi_pos], by nlinarith [hs.1, pi_pos]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have hp : 0 < π / 2 := half_pos pi_pos
    refine ⟨(π / 4 - t) / (π / 2), ⟨div_pos (by linarith [ht.2]) hp, ?_⟩, ?_⟩
    · rw [div_lt_one hp]
      linarith [ht.1]
    · rw [position, div_mul_cancel₀ _ hp.ne', sub_sub_cancel]

attribute [local instance] cwT

/-- The side that is run through in the quarter turn `i`, as a loop in the torus. -/
def sidePath (i : ℕ) : Path ((0, 0) : Tor) (0, 0) where
  toFun s := c2 0 (squareLoop (π / 4 - (i + s) * (π / 2)))
  continuous_toFun := (continuous_c2 0).comp (continuous_squareLoop.comp (by fun_prop))
  source' := (c2_squareLoop_eq_vertex_iff _).2 ⟨-i, by push_cast [Set.Icc.coe_zero]; ring⟩
  target' := (c2_squareLoop_eq_vertex_iff _).2 ⟨-(i + 1), by push_cast [Set.Icc.coe_one]; ring⟩

/-- The word that is read along the clockwise run: the vertical edge `false` and the horizontal edge
`true` backwards, then both forwards. -/
def clockwiseWord : List (OrientedEdge (univ : Set Tor)) :=
  [(false, false), (true, false), (false, true), (true, true)]

/-- The side run through in the quarter turn `i` is the edge of the letter `j` of the boundary word,
where `i + j` is divisible by `4`. -/
lemma sidePath_apply {i j : ℕ} (hj : j < 4) (h : (-(i : ℤ) % 4).toNat = j) (s : unitInterval) :
    sidePath i s = map 1 (show cell (univ : Set Tor) 1 from (torusWord.get ⟨j, hj⟩).1) fun _ =>
      if (torusWord.get ⟨j, hj⟩).2 then position s else -position s := by
  subst h
  have hs := squareLoop_side_int (-(i : ℤ)) (sub_mem_Icc s.2)
  rw [show π / 4 - (s : ℝ) * (π / 2) + ((-(i : ℤ) : ℤ) : ℝ) * (π / 2) =
    π / 4 - (i + s) * (π / 2) by push_cast; ring] at hs
  exact (congrArg (c2 0) hs).trans (c2_sideVec _ hj _)

/-- The side run through in the quarter turn `i` traverses the edge of the letter `i` of the
clockwise word. -/
lemma traversesEdge_sidePath (i : Fin 4) :
    TraversesEdge (sidePath i) (clockwiseWord.get i).1 (clockwiseWord.get i).2 := by
  have hn : (fun s => -position s) '' Ioo 0 1 = Ioo (-1) 1 := by
    rw [← image_image Neg.neg position, image_position]
    simp
  have hm : StrictMonoOn (fun s => -position s) (Ioo 0 1) := strictAntiOn_position.neg
  fin_cases i
  · exact traversesEdge _ _ _ position (sidePath_apply (j := 0) (by decide) rfl) image_position
      strictAntiOn_position
  · exact traversesEdge _ _ _ position (sidePath_apply (j := 3) (by decide) rfl) image_position
      strictAntiOn_position
  · exact traversesEdge _ _ _ _ (sidePath_apply (j := 2) (by decide) rfl) hn hm
  · exact traversesEdge _ _ _ _ (sidePath_apply (j := 1) (by decide) rfl) hn hm

/-- The boundary of the square of the torus, run through clockwise, as an edge path. -/
def boundaryPath : Edgepath (univ : Set Tor) (0, 0) (0, 0) :=
  .cons (sidePath 0) _ _ (traversesEdge_sidePath 0) <|
    .cons (sidePath 1) _ _ (traversesEdge_sidePath 1) <|
      .cons (sidePath 2) _ _ (traversesEdge_sidePath 2) <|
        .cons (sidePath 3) _ _ (traversesEdge_sidePath 3) <|
          .nil _ (mem_iUnion.2 ⟨(), ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩)

/-- The edge path reads the clockwise word. -/
lemma steps_boundaryPath : boundaryPath.steps = clockwiseWord := rfl

/-- The position at a time of the first turn, the last moment included. -/
lemma boundaryRun_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boundaryRun t = squareLoop (π / 4 - turns t * (π / 2)) := by
  rcases ht.2.eq_or_lt with rfl | h
  · rw [boundaryRun_eq, Int.fract_one, turns_zero, turns_one,
      ← squareLoop_add_int_mul_two_pi (π / 4 - 4 * (π / 2)) 1]
    congr 1
    push_cast
    ring
  · rw [boundaryRun_eq, Int.fract_eq_self.2 ⟨ht.1, h⟩, mul_comm]

/-- The edge path runs along the characteristic map of the square. -/
lemma boundaryPath_apply (t : unitInterval) : boundaryPath.toPath t = c2 0 (boundaryRun t) := by
  have key : ∀ (i : ℕ) (s : unitInterval), i + (s : ℝ) = turns t →
      sidePath i s = c2 0 (boundaryRun t) := fun i s h => by
    rw [boundaryRun_of_mem t.2, ← h]
    rfl
  rw [show boundaryPath.toPath = (sidePath 0).trans ((sidePath 1).trans
    ((sidePath 2).trans (sidePath 3))) from rfl, Path.trans_apply]
  split_ifs with h₀
  · refine key 0 _ ?_
    rw [turns, max_eq_left (max_le (by linarith) (by linarith))]
    simp
  rw [Path.trans_apply]
  split_ifs with h₁
  · refine key 1 _ ?_
    have h₁ : 2 * (t : ℝ) - 1 ≤ 1 / 2 := h₁
    rw [turns, max_eq_left (a := 4 * (t : ℝ) - 1) (by linarith), max_eq_right (by linarith)]
    push_cast
    ring
  have h₁ : ¬ 2 * (t : ℝ) - 1 ≤ 1 / 2 := h₁
  have ht : turns t = 8 * t - 4 := by
    rw [turns, max_eq_right (a := 4 * (t : ℝ) - 1) (by linarith), max_eq_right (by linarith)]
  rw [Path.trans_apply]
  split_ifs with h₂
  · refine key 2 _ ?_
    rw [ht]
    push_cast
    ring
  · refine key 3 _ ?_
    rw [ht]
    push_cast
    ring

end ComplementaryLemmas.TorusFlags
