import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ArmCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluingFieldsAlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TurnedCell
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# The arm pulled back to a valley

The arm opening to the right is pulled back along a new time, a function of the height above the
valley `t₁ = roundHeight t₀`.  The new time moves with a parameter from the time of a planar
profile of width `1/8` to a linear one, for which the pullback is the round circle.

## Main definitions

* `HigherFusion.Arm.valleyTurn`: the turns of the valley.
* `HigherFusion.Arm.valleyFamily`: the pulled back arm, with the first vector of its frame
  stretched from the unit tangent to that of the circle.

## Main results

* `HigherFusion.Arm.mem_valleyFamily_iff`, `HigherFusion.Arm.vec_valleyFamily`
-/

open CategoryTheory Bundle Simplicial Opposite Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arm

open HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart

/-- The new time at the height `d` above the valley, at the parameter `u`. -/
def valleyTime (u d : ℝ) : ℝ :=
  (1 - u) * (1 / 8 + 3 / 4 * smoothTransition (8 * d + 1 / 2)) +
    u * (1 / 2 + d / (64 * (1 + d ^ 2 * (1 - smoothTransition (2 - d ^ 2 / 8)))))

theorem linearDenom_pos (d : ℝ) :
    0 < 64 * (1 + d ^ 2 * (1 - smoothTransition (2 - d ^ 2 / 8))) := by
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 (smoothTransition.le_one (2 - d ^ 2 / 8)))]

/-- Up to `4` from the valley the linear time has denominator `64`. -/
theorem linearDenom_eq {d : ℝ} (hd : d ∈ Ioo (-2 : ℝ) 2) :
    64 * (1 + d ^ 2 * (1 - smoothTransition (2 - d ^ 2 / 8))) = 64 := by
  rw [smoothTransition.one_of_one_le (show 1 ≤ 2 - d ^ 2 / 8 by nlinarith [hd.1, hd.2])]
  ring

theorem contDiff_valleyTime : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ valleyTime z.2 z.1 := by
  have h := smoothTransition.contDiff (n := (⊤ : ℕ∞))
  exact ((contDiff_const.sub contDiff_snd).mul
    (contDiff_const.add (contDiff_const.mul (h.comp (by fun_prop))))).add
    (contDiff_snd.mul (contDiff_const.add (contDiff_fst.div
      (contDiff_const.mul (contDiff_const.add ((contDiff_fst.pow 2).mul
        (contDiff_const.sub (h.comp (by fun_prop)))))) fun z ↦ (linearDenom_pos z.1).ne')))

theorem valleyTime_mem_Ioo {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : ℝ) :
    valleyTime u d ∈ Ioo (0 : ℝ) 1 := by
  have hD := linearDenom_pos d
  have hb : abs (d / (64 * (1 + d ^ 2 * (1 - smoothTransition (2 - d ^ 2 / 8))))) ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have hsq := sq_abs d
    have h0 := mul_nonneg (sq_nonneg d) (sub_nonneg.2 (smoothTransition.le_one (2 - d ^ 2 / 8)))
    rcases le_or_gt (16 : ℝ) (d ^ 2) with h | h
    · rw [smoothTransition.zero_of_nonpos (show 2 - d ^ 2 / 8 ≤ 0 by linarith)]
      nlinarith [abs_nonneg d]
    · nlinarith [abs_nonneg d]
  obtain ⟨hb₀, hb₁⟩ := abs_le.1 hb
  obtain ⟨h₀, h₁⟩ := hu
  have hs₀ := smoothTransition.nonneg (8 * d + 1 / 2)
  have hs₁ := smoothTransition.le_one (8 * d + 1 / 2)
  unfold valleyTime
  constructor <;> nlinarith

theorem valleyTime_zero (u : ℝ) : valleyTime u 0 = 1 / 2 := by
  rw [valleyTime, mul_zero, zero_add, zero_div, Real.smoothTransition_half]
  ring

theorem valleyTime_lt_half {u d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hd : d < 0) :
    valleyTime u d < 1 / 2 := by
  have hs := Real.smoothTransition_lt_half (x := 8 * d + 1 / 2) (by linarith)
  have hl := div_neg_of_neg_of_pos hd (linearDenom_pos d)
  unfold valleyTime
  rcases hu.2.eq_or_lt with rfl | h₁
  · linarith
  · nlinarith [hu.1]

theorem half_lt_valleyTime {u d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hd : 0 < d) :
    1 / 2 < valleyTime u d := by
  have hs := Real.half_lt_smoothTransition (x := 8 * d + 1 / 2) (by linarith)
  have hl := div_pos hd (linearDenom_pos d)
  unfold valleyTime
  rcases hu.2.eq_or_lt with rfl | h₁
  · linarith
  · nlinarith [hu.1]

theorem valleyTime_one {d : ℝ} (hd : d ∈ Ioo (-2 : ℝ) 2) :
    valleyTime 1 d = 1 / 2 + d / 64 := by
  rw [valleyTime, linearDenom_eq hd]
  ring

/-- The rate of the new time. -/
def valleyRate (u d : ℝ) : ℝ :=
  (1 - u) * (6 * deriv smoothTransition (8 * d + 1 / 2)) + u / 64

theorem hasDerivAt_valleyTime (u : ℝ) {d : ℝ} (hd : d ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (valleyTime u) (valleyRate u d) d := by
  have hσ : HasDerivAt smoothTransition (deriv smoothTransition (8 * d + 1 / 2)) (8 * d + 1 / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hg : HasDerivAt (fun e ↦
      (1 - u) * (1 / 8 + 3 / 4 * smoothTransition (8 * e + 1 / 2)) + u * (1 / 2 + e / 64))
      (valleyRate u d) d := by
    refine ((((hσ.comp d (((hasDerivAt_id' d).const_mul 8).add_const (1 / 2))).const_mul
      (3 / 4)).const_add (1 / 8)).const_mul (1 - u)).add
      ((((hasDerivAt_id' d).div_const 64).const_add (1 / 2)).const_mul u) |>.congr_deriv ?_
    unfold valleyRate
    ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hd.1 hd.2] with e he
  rw [valleyTime, linearDenom_eq he]

/-- Where the new time is in the middle, it moves. -/
theorem valleyRate_pos {u d : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : middleWeight (valleyTime u d) ≠ 0) : 0 < valleyRate u d := by
  rcases hu.1.eq_or_lt with rfl | hu'
  · have h := mem_Ioo_of_middleWeight_ne_zero hw
    simp only [valleyTime, sub_zero, one_mul, zero_mul, add_zero, mem_Ioo] at h
    have h₀ : 0 < 8 * d + 1 / 2 := by
      by_contra hc
      rw [smoothTransition.zero_of_nonpos (not_lt.1 hc)] at h
      linarith
    have h₁ : 8 * d + 1 / 2 < 1 := by
      by_contra hc
      rw [smoothTransition.one_of_one_le (not_lt.1 hc)] at h
      linarith
    simp only [valleyRate, sub_zero, one_mul, zero_div, add_zero]
    exact mul_pos (by norm_num) (deriv_smoothTransition_pos h₀ h₁)
  · unfold valleyRate
    nlinarith [hu.2, Real.deriv_smoothTransition_nonneg (8 * d + 1 / 2)]

theorem valleyRate_zero_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < valleyRate u 0 :=
  valleyRate_pos hu (by
    rw [valleyTime_zero, middleWeight_eq_one (by norm_num) (by norm_num)]
    norm_num)

variable {a : SimplexCategory} (u : C(TopologicalSimplex a.len, unitInterval))

/-- The height of a point above the valley. -/
def valleyDepth (x : (Fin (1 + 2 + 0) → ℝ) × TopologicalSimplex a.len) : ℝ :=
  x.1 (planarSnd 0 1) - roundHeight (x.1 (planarFst 0 1))

/-- The turns of the valley. -/
def valleyTurn : PlanarTurn 0 1 a.len where
  time y := valleyTime (u y.2) (y.1.2 - roundHeight y.1.1)
  angle _ := π / 2
  weight x := middleWeight (valleyTime (u x.2) (valleyDepth x))
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : (ℝ × ℝ) × ℝ ↦ valleyTime z.2 (z.1.2 - roundHeight z.1.1))
    (contDiff_valleyTime.comp (g := fun z : ℝ × ℝ ↦ valleyTime z.2 z.1)
      (f := fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2 - roundHeight z.1.1, z.2))
      (by unfold roundHeight; fun_prop))
    (continuous_subtype_val.comp u.continuous) univ
  mem_Ioo y := valleyTime_mem_Ioo (u y.2).2 _
  continuous_angle := continuous_const
  continuous_weight := continuous_middleWeight.comp
    (contDiff_valleyTime.continuous.comp (g := fun z : ℝ × ℝ ↦ valleyTime z.2 z.1)
      (f := fun x : (Fin (1 + 2 + 0) → ℝ) × TopologicalSimplex a.len ↦
        (valleyDepth x, (u x.2 : ℝ)))
      (by unfold valleyDepth roundHeight; fun_prop))

variable {u} {x : (Fin (1 + 2 + 0) → ℝ) × TopologicalSimplex a.len}

theorem time_valleyTurn :
    (valleyTurn u).time (Canon.Bordism.planarPair x) = valleyTime (u x.2) (valleyDepth x) := rfl

/-- The slopes of the new time near the valley. -/
theorem slopes_valleyTurn (hd : valleyDepth x ∈ Ioo (-2 : ℝ) 2) :
    (valleyTurn u).slopeFst x =
        -(128 * (x.1 (planarFst 0 1) - 1 / 2) * valleyRate (u x.2) (valleyDepth x)) ∧
      (valleyTurn u).slopeSnd x = valleyRate (u x.2) (valleyDepth x) := by
  have hq : HasDerivAt roundHeight (128 * (x.1 (planarFst 0 1) - 1 / 2)) (x.1 (planarFst 0 1)) :=
    deriv_roundHeight (x.1 (planarFst 0 1)) ▸
      ((by unfold roundHeight; fun_prop : Differentiable ℝ roundHeight) _).hasDerivAt
  have hfst : HasFDerivAt (fun e : ℝ × ℝ ↦ roundHeight e.1)
      ((128 * (x.1 (planarFst 0 1) - 1 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (x.1 (planarFst 0 1), x.1 (planarSnd 0 1)) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst)
      (x.1 (planarFst 0 1), x.1 (planarSnd 0 1)) hq hasFDerivAt_fst
  have h : HasFDerivAt (fun e : ℝ × ℝ ↦ valleyTime (u x.2) (e.2 - roundHeight e.1)) _
      (x.1 (planarFst 0 1), x.1 (planarSnd 0 1)) :=
    HasDerivAt.comp_hasFDerivAt (f := fun e : ℝ × ℝ ↦ e.2 - roundHeight e.1)
      (x.1 (planarFst 0 1), x.1 (planarSnd 0 1)) (hasDerivAt_valleyTime (u x.2) hd)
      (hasFDerivAt_snd.sub hfst)
  have hf : fibreDeriv (valleyTurn u).time (Canon.Bordism.planarPair x) = _ := h.fderiv
  constructor
  · rw [PlanarTurn.slopeFst, hf]
    simp [valleyDepth]
    ring
  · rw [PlanarTurn.slopeSnd, hf]
    simp [valleyDepth]

theorem entries_valleyTurn :
    (valleyTurn u).entryFst x = (valleyTurn u).weight x * (valleyTurn u).slopeFst x ∧
      (valleyTurn u).entrySnd x = (valleyTurn u).det x := by
  simp [PlanarTurn.entryFst, PlanarTurn.entrySnd, PlanarTurn.det, valleyTurn]

/-- Near the valley the turn is invertible. -/
theorem det_valleyTurn_pos (hd : valleyDepth x ∈ Ioo (-2 : ℝ) 2) : 0 < (valleyTurn u).det x := by
  obtain ⟨-, hs⟩ := slopes_valleyTurn (u := u) hd
  rw [PlanarTurn.det_eq, hs]
  simp only [valleyTurn, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
  obtain ⟨hw₀, hw₁⟩ := middleWeight_mem_Icc (valleyTime (u x.2) (valleyDepth x))
  rcases hw₀.eq_or_lt with hw | hw
  · rw [← hw]
    norm_num
  · nlinarith [mul_pos hw (valleyRate_pos (u x.2).2 hw.ne')]

variable (a) in
/-- The arm opening to the right, constant in the parameters. -/
def arcConst : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) a :=
  arcFamily.reindex some (fun _ ↦ OrderHom.id) (a.const ⦋0⦌ 0)

theorem isNormalCell_arcConst : IsNormalCell 1 (arcConst a) :=
  isNormalCell_arcFamily.reindex _

/-- A point of the constant arm is one of the arm. -/
theorem mem_arcConst {q : Point 3 a.len} (hq : q ∈ (arcConst a).family.total) :
    ((q.1, TopologicalSimplex.map (a.const ⦋0⦌ 0) q.2) : Point 3 0) ∈ arcFamily.family.total :=
  (arcFamily.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) (a.const ⦋0⦌ 0) q hq).1

theorem mem_arcConst_iff (q : Point 3 a.len) :
    q ∈ (arcConst a).family.total ↔ (∀ i, q.1.2 i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ m, 1 ≤ m → q.1.1 m = 0) ∧
      q.1.1 0 ^ 2 * denom (q.1.2 0) = q.1.2 0 - 1 / 2 := by
  constructor
  · intro hq
    simpa using (mem_armFamily_iff (one_mul (1 : ℝ)) _).1 (mem_arcConst hq)
  · rintro ⟨hb, hx, he⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 ((mem_armFamily_iff (one_mul (1 : ℝ))
      (((q.1, TopologicalSimplex.map (a.const ⦋0⦌ 0) q.2) : Point 3 0))).2
      ⟨hb, hx, by simpa using he⟩)
    refine mem_iUnion.2 ⟨β, ?_, β, rfl, hβ⟩
    show timeParam q ∈ ((arcFamily.family.intervals).reindex (fun _ ↦ OrderHom.id)
      (a.const ⦋0⦌ 0)).box
    rw [isNormalCell_arcFamily.intervals_eq]
    exact (mem_box_bandGrid_iff (q := timeParam q)).2 hb

theorem vec_arcConst (q : (arcConst a).family.total) (i : Fin 3) :
    ((arcConst a).str : Framing _).vec q i =
      (arcFamily.str : Framing _).vec ⟨_, mem_arcConst q.2⟩ i := rfl

/-- Away from the vertex the arm surjects onto the first time. -/
theorem exists_mem_verticalTangent_arcConst {q : Point 3 a.len} (hq : q ∈ (arcConst a).family.total)
    (hne : q.1.2 0 ≠ 1 / 2) :
    ∃ b : ℕ → ℝ, ((b, Pi.single 0 1) : Ambient 3) ∈
      verticalTangent (arcConst a).family.total q := by
  obtain ⟨-, -, he⟩ := (mem_armFamily_iff (one_mul (1 : ℝ)) _).1 (mem_arcConst hq)
  have hv : ((arcConst a).str : Framing _).vec ⟨q, hq⟩ 0 = _ :=
    (vec_arcConst ⟨q, hq⟩ 0).trans (vec_armFamily (one_mul (1 : ℝ)) ⟨_, mem_arcConst hq⟩ 0)
  have hmem : ((arcConst a).str : Framing _).vec ⟨q, hq⟩ 0 ∈
      verticalTangent (arcConst a).family.total q :=
    (((arcConst a).str : Framing _).span_eq ⟨q, hq⟩).le (Submodule.subset_span ⟨0, rfl⟩)
  rw [hv] at hmem
  generalize hw : armParam 1 q.1 0 = w at hmem
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h : q.1.1 0 = 0 := by
      rcases mul_eq_zero.1 (show q.1.1 0 * Real.sqrt (denom (1 / 2 + 1 * (q.1.2 0 - 1 / 2))) = 0 by
        simpa [armParam] using hw) with h | h
      · exact h
      · exact absurd h (Real.sqrt_pos.2 (denom_pos _)).ne'
    simp [h] at he
    exact hne (by linarith)
  have hs := Submodule.smul_mem _ (speed w / (2 * w)) hmem
  have hspd := (speed_pos w).ne'
  refine ⟨_, (congrArg (fun v : Fin 3 → ℝ ↦ ((_, v) : Ambient 3) ∈ _)
    (funext fun i ↦ ?_)).mp hs⟩
  fin_cases i <;> simp [extendZeroProd, hw0, hspd]

/-- The height above the valley of a point which the new time carries into the arm. -/
theorem valleyDepth_mem {p : Point 3 a.len}
    (hp : p ∈ Bordism.timePullback (valleyTurn u).timeMap
      (bandGrid (fun i ↦ (arrowLevel i).len) a.len) (arcConst a).family.total) :
    valleyDepth (timeParam p) ∈ Ico (0 : ℝ) (3 / 2) := by
  have hb := mem_box_bandGrid_iff.1 hp.1
  have hhalf : 1 / 2 ≤ valleyTime (u p.2) (valleyDepth (timeParam p)) := by
    have h : (1 : ℝ) / 2 ≤ (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) :=
      half_le_of_mem_arcFamily (mem_arcConst hp.2)
    rwa [PlanarTurn.timeMap_planarFst, time_valleyTurn] at h
  have hlt : valleyDepth (timeParam p) < 3 / 2 := by
    have h₁ : p.1.2 (planarSnd 0 1) < 1 := (hb (planarSnd 0 1)).2
    show p.1.2 (planarSnd 0 1) - roundHeight (p.1.2 (planarFst 0 1)) < 3 / 2
    unfold roundHeight
    nlinarith [sq_nonneg (p.1.2 (planarFst 0 1) - 1 / 2)]
  refine ⟨?_, hlt⟩
  by_contra hneg
  linarith [valleyTime_lt_half (u p.2).2 (not_le.1 hneg)]

variable (a) in
/-- The grid of bands at the level of arrows. -/
abbrev valleyBands : IntervalGrid (fun i : Fin 3 ↦ (arrowLevel i).len) a.len :=
  bandGrid (fun i ↦ (arrowLevel i).len) a.len

section pullback

variable {p : Point 3 a.len}
  (hp : p ∈ Bordism.timePullback (valleyTurn u).timeMap (valleyBands a)
    (arcConst a).family.total)

include hp in
theorem valleyDepth_mem_Ioo : valleyDepth (timeParam p) ∈ Ioo (-2 : ℝ) 2 :=
  ⟨by linarith [(valleyDepth_mem hp).1], by linarith [(valleyDepth_mem hp).2]⟩

include hp in
theorem det_ne_zero_of_mem : (valleyTurn u).det (timeParam p) ≠ 0 :=
  (det_valleyTurn_pos (valleyDepth_mem_Ioo hp)).ne'

include hp in
/-- The turn of a vector differs from the derivative of the new time by a tangent of the arm. -/
theorem valleyTurn_sub_mem (v : Ambient 3) :
    (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem hp) v -
        (v.1, fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) ∈
      verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p) := by
  set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem hp)
  rw [show e v - (v.1, fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) =
      (0, (e v).2 - fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) from
    Prod.ext (sub_self _) rfl]
  refine isNormalCell_arcConst.time_mem_verticalTangent hp.2 fun m ↦ ?_
  rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
  · obtain rfl : m = planarFst 0 1 := Fin.ext h
    by_cases hM : valleyTime (u p.2) (valleyDepth (timeParam p)) ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply]
      simp [e, PlanarTurn.turnEquiv, PlanarTurn.entryFst, PlanarTurn.entrySnd, planarFst,
        show (valleyTurn u).weight (timeParam p) = 1 from
          middleWeight_eq_one hM.1.le hM.2.le]
    · refine Or.inr (Or.inr ⟨planarFst 0 1, le_rfl, Nat.zero_lt_one, ?_⟩)
      show (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) ≤ 1 / 3 ∨
        2 / 3 ≤ (valleyTurn u).timeMap (timeParam p) (planarFst 0 1)
      rw [PlanarTurn.timeMap_planarFst, time_valleyTurn]
      rwa [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
  · exact Or.inr (Or.inl h)

end pullback

/-- The new time of the valley is a change of time for the arm. -/
theorem isTimeChange_valleyTurn :
    IsTimeChange (valleyTurn u).timeMap (arcConst a).family.intervals (valleyBands a)
      (arcConst a).family.total where
  smooth := (valleyTurn u).isSmoothAlongFibres_timeMap
  mapsTo x _ := by
    rw [isNormalCell_arcConst.intervals_eq, mem_box_bandGrid_iff]
    exact fun i ↦ PlanarTurn.timeMap_mem_Ioo i
  transverse p hp w := by
    set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem hp)
    refine ⟨_, valleyTurn_sub_mem hp (e.symm (0, w)), (e.symm (0, w)).2, ?_⟩
    simp [e]
  submersive p hp i j hi w := by
    obtain ⟨hd₀, -⟩ := valleyDepth_mem hp
    obtain ⟨hF, hS⟩ := slopes_valleyTurn (u := u) (valleyDepth_mem_Ioo hp)
    have hb := mem_box_bandGrid_iff.1 hp.1
    have hD : ∀ v : Fin 3 → ℝ, fibreDeriv (valleyTurn u).timeMap (timeParam p) v =
        Pi.single 0 ((valleyTurn u).slopeFst (timeParam p) * v 0 +
          (valleyTurn u).slopeSnd (timeParam p) * v 1) := fun v ↦ funext fun m ↦ by
      rw [PlanarTurn.fibreDeriv_timeMap_apply]
      fin_cases m <;> simp [planarFst, planarSnd]
    have key : ∀ v : Fin 3 → ℝ, (valleyTurn u).slopeFst (timeParam p) * v 0 +
        (valleyTurn u).slopeSnd (timeParam p) * v 1 = 0 →
        ((0, v) : Ambient 3) ∈ pullTangent (valleyTurn u).timeMap (arcConst a).family.total p := by
      intro v hv
      show (((0 : ℕ → ℝ), fibreDeriv (valleyTurn u).timeMap (timeParam p) v) : Ambient 3) ∈
        verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p)
      rw [hD, hv, Pi.single_zero]
      exact zero_mem _
    fin_cases i
    · exfalso
      have ht : p.1.2 0 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1.2 0 := by
        fin_cases j
        · exact Or.inl hi.2
        · exact Or.inr hi.1
      have h₁ : p.1.2 1 < 1 := (hb 1).2
      have h₂ : 0 ≤ p.1.2 1 - roundHeight (p.1.2 0) := hd₀
      unfold roundHeight at h₂
      rcases ht with ht | ht <;> nlinarith
    · by_cases h0 : (valleyTurn u).slopeFst (timeParam p) = 0
      · have hne : valleyTime (u p.2) (valleyDepth (timeParam p)) ≠ 1 / 2 := by
          intro he
          have hd : valleyDepth (timeParam p) = 0 := by
            by_contra hne
            linarith [half_lt_valleyTime (u p.2).2 (lt_of_le_of_ne hd₀ (Ne.symm hne))]
          rw [hF, hd] at h0
          have ht : p.1.2 0 - 1 / 2 = 0 := by
            simpa [(valleyRate_zero_pos (u p.2).2).ne', timeParam, planarFst] using h0
          have h₁ : 0 < p.1.2 1 := (hb 1).1
          have h₂ : p.1.2 1 - roundHeight (p.1.2 0) = 0 := hd
          unfold roundHeight at h₂
          rw [ht] at h₂
          linarith
        obtain ⟨b, hb'⟩ := exists_mem_verticalTangent_arcConst hp.2 (by
          show (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) ≠ 1 / 2
          rwa [PlanarTurn.timeMap_planarFst, time_valleyTurn])
        refine ⟨(((valleyTurn u).slopeSnd (timeParam p) * w 1) • b, ![0, w 1, w 2]), ?_,
          fun m hm ↦ ?_⟩
        · show ((((valleyTurn u).slopeSnd (timeParam p) * w 1) • b,
              fibreDeriv (valleyTurn u).timeMap (timeParam p) ![0, w 1, w 2]) : Ambient 3) ∈
            verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p)
          rw [hD]
          convert Submodule.smul_mem _ ((valleyTurn u).slopeSnd (timeParam p) * w 1) hb' using 1
          simp [← Pi.single_smul]
        · fin_cases m <;> simp at hm ⊢
      · refine ⟨(0, ![-((valleyTurn u).slopeSnd (timeParam p) * w 1) /
          (valleyTurn u).slopeFst (timeParam p), w 1, w 2]), key _ ?_, fun m hm ↦ ?_⟩
        · simp
          field_simp
          ring
        · fin_cases m <;> simp at hm ⊢
    · refine ⟨(0, ![0, 0, w 2]), key _ (by simp), fun m hm ↦ ?_⟩
      fin_cases m <;> simp at hm ⊢

variable (u)

/-- The points over the valley. -/
theorem timePoint_mem_arcConst
    (p : ((arcConst a).family.timePullback (valleyTurn u).timeMap (valleyBands a)
      isTimeChange_valleyTurn).total) :
    p.1 ∈ Bordism.timePullback (valleyTurn u).timeMap (valleyBands a)
      (arcConst a).family.total :=
  ((arcConst a).family.total_timePullback isTimeChange_valleyTurn).le p.2

/-- The stretch of the first vector, from the unit tangent to that of the circle. -/
def valleyStretch (q : Point 3 a.len) : Fin 3 → ℝ :=
  ![1 - u q.2 + u q.2 * speed (armParam 1 q.1 0), 1, 1]

theorem valleyStretch_pos (q : Point 3 a.len) (i : Fin 3) : 0 < valleyStretch u q i := by
  obtain ⟨h₀, h₁⟩ := (u q.2).2
  fin_cases i <;> simp [valleyStretch]
  rcases h₁.eq_or_lt with h | h
  · rw [h]
    simpa using speed_pos _
  · nlinarith [mul_nonneg h₀ (speed_pos (armParam 1 q.1 0)).le]

theorem continuous_valleyStretch (i : Fin 3) :
    Continuous fun q : Point 3 a.len ↦ valleyStretch u q i := by
  have h : Continuous fun q : Point 3 a.len ↦ armParam 1 q.1 0 :=
    ((continuous_apply 0).comp continuous_fst.fst).mul (Real.continuous_sqrt.comp
      (contDiff_denom.continuous.comp (by fun_prop)))
  fin_cases i <;> simp [valleyStretch] <;>
    first
    | exact continuous_const
    | exact ((continuous_const.sub (by fun_prop)).add
        ((by fun_prop : Continuous fun q : Point 3 a.len ↦ (u q.2 : ℝ)).mul
          (continuous_speed.comp h)))

/-- The arm pulled back to the valley, with its frame stretched. -/
def valleyFamily : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) a :=
  ⟨(arcConst a).family.timePullback (valleyTurn u).timeMap (valleyBands a)
      isTimeChange_valleyTurn,
    ({ vec := fun p i ↦ valleyStretch u (timePoint (valleyTurn u).timeMap p.1) i •
         (valleyTurn u).unturn (timeParam p.1) (((arcConst a).str : Framing _).vec
           ⟨_, (timePoint_mem_arcConst u p).2⟩ i)
       continuous_vec := by
         set σ' := (arcConst a).family.timePullback (valleyTurn u).timeMap (valleyBands a)
           isTimeChange_valleyTurn
         set T := valleyTurn u
         have hx : Continuous fun p : σ'.total ↦ timeParam p.1 :=
           continuous_timeParam.comp continuous_subtype_val
         have hq : Continuous fun p : σ'.total ↦ timePoint T.timeMap p.1 :=
           (continuous_timePoint T.isSmoothAlongFibres_timeMap).comp continuous_subtype_val
         refine continuous_pi fun i ↦ ((continuous_valleyStretch u i).comp hq).smul ?_
         have hv : Continuous fun p : σ'.total ↦
             ((arcConst a).str : Framing _).vec ⟨_, (timePoint_mem_arcConst u p).2⟩ i :=
           (continuous_apply i).comp
             (((arcConst a).str : Framing _).continuous_vec.comp (hq.subtype_mk _))
         have hv' : ∀ m, Continuous fun p : σ'.total ↦
             (((arcConst a).str : Framing _).vec ⟨_, (timePoint_mem_arcConst u p).2⟩ i).2 m :=
           fun m ↦ (continuous_apply m).comp hv.snd
         refine hv.fst.prodMk (continuous_pi fun m ↦ ?_)
         show Continuous fun p : σ'.total ↦ ite _ _ _
         have hne : ∀ p : σ'.total, T.det (timeParam p.1) ≠ 0 := fun p ↦
           det_ne_zero_of_mem (timePoint_mem_arcConst u p)
         have hdet := T.continuous_det.comp hx
         split_ifs
         · exact ((((Real.continuous_cos.comp T.continuous_angle).comp hx).mul (hv' _)).sub
             ((T.continuous_entrySnd.comp hx).mul (hv' _))).div hdet hne
         · exact ((((Real.continuous_sin.comp T.continuous_angle).comp hx).mul (hv' _)).add
             ((T.continuous_entryFst.comp hx).mul (hv' _))).div hdet hne
         · exact hv' m
       linearIndependent := fun p ↦ by
         have hp := timePoint_mem_arcConst u p
         exact LinearIndependent.units_smul (((arcConst a).str : Framing _).linearIndependent
           ⟨_, hp.2⟩ |>.map' ((valleyTurn u).turnEquiv (timeParam p.1)
             (det_ne_zero_of_mem hp)).symm.toLinearMap (LinearEquiv.ker _))
           fun i ↦ Units.mk0 _ (valleyStretch_pos u (timePoint (valleyTurn u).timeMap p.1) i).ne'
       span_eq := fun p ↦ by
         have hp := timePoint_mem_arcConst u p
         obtain ⟨p, hp'⟩ := p
         refine Eq.trans ?_ ((congrArg (verticalTangent · p)
           ((arcConst a).family.total_timePullback (isTimeChange_valleyTurn (u := u)))).trans
           ((arcConst a).family.isBordismFamily_total.verticalTangent_timePullback
             (isTimeChange_valleyTurn (u := u)) hp)).symm
         set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem hp)
         set c := valleyStretch u (timePoint (valleyTurn u).timeMap p)
         refine Eq.trans (b := Submodule.span ℝ (range fun i ↦ e.symm (((arcConst a).str :
           Framing _).vec ⟨_, hp.2⟩ i))) ?_ ?_
         · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
           · rintro _ ⟨i, rfl⟩
             exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
           · rintro _ ⟨i, rfl⟩
             have := Submodule.smul_mem _ (c i)⁻¹ (Submodule.subset_span (R := ℝ)
               (mem_range_self (f := fun i ↦ c i • e.symm (((arcConst a).str :
                 Framing _).vec ⟨_, hp.2⟩ i)) i))
             rw [smul_smul, inv_mul_cancel₀ (valleyStretch_pos u _ i).ne', one_smul] at this
             exact this
         rw [range_comp' e.symm, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
           ((arcConst a).str : Framing _).span_eq]
         ext v
         rw [Submodule.mem_map_equiv, e.symm_symm]
         have h := valleyTurn_sub_mem hp v
         constructor
         · intro h'
           have h'' := Submodule.sub_mem _ h' h
           rw [sub_sub_cancel] at h''
           exact h''
         · intro h'
           have h'' := Submodule.add_mem _ h h'
           erw [sub_add_cancel] at h''
           exact h'' } :
      Framing ((arcConst a).family.timePullback (valleyTurn u).timeMap (valleyBands a)
        isTimeChange_valleyTurn).total)⟩

theorem intervals_valleyFamily : (valleyFamily u).family.intervals = valleyBands a :=
  rfl

/-- The points of the pulled back arm. -/
theorem mem_valleyFamily_iff (p : Point 3 a.len) :
    p ∈ (valleyFamily u).family.total ↔ (∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ m, 1 ≤ m → p.1.1 m = 0) ∧
      p.1.1 0 ^ 2 * denom (valleyTime (u p.2) (valleyDepth (timeParam p))) =
        valleyTime (u p.2) (valleyDepth (timeParam p)) - 1 / 2 := by
  have e : timePoint (valleyTurn u).timeMap p ∈ (arcConst a).family.total ↔
      (∀ m, 1 ≤ m → p.1.1 m = 0) ∧
      p.1.1 0 ^ 2 * denom (valleyTime (u p.2) (valleyDepth (timeParam p))) =
        valleyTime (u p.2) (valleyDepth (timeParam p)) - 1 / 2 :=
    (mem_arcConst_iff _).trans (and_iff_right fun i ↦
      (PlanarTurn.timeMap_mem_Ioo (T := valleyTurn u) (x := timeParam p) i))
  show p ∈ ((arcConst a).family.timePullback (valleyTurn u).timeMap (valleyBands a)
    isTimeChange_valleyTurn).total ↔ _
  rw [BordismFamily.total_timePullback]
  exact and_congr (mem_box_bandGrid_iff (q := timeParam p)) e

/-- The vectors of the pulled back arm. -/
theorem vec_valleyFamily (p : (valleyFamily u).family.total) (i : Fin 3) :
    ((valleyFamily u).str : Framing _).vec p i =
      valleyStretch u (timePoint (valleyTurn u).timeMap p.1) i •
        (valleyTurn u).unturn (timeParam p.1) (((arcConst a).str : Framing _).vec
          ⟨_, (timePoint_mem_arcConst u p).2⟩ i) :=
  rfl

end HigherFusion.Arm

end
