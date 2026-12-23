/-
The functions of one variable for the maps from star charts back to the box models of claspers.
-/
import Canon.Bridge.Proofs.Clasper.Model.Scalar
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# One variable in the maps back to the box models

The maps back invert the positions along the slots and bands of the maps into the star charts.
A coordinate of a box is recovered by `Clasper.ModelBridge.settle`, an odd increasing map of the
line into `(-2, 2)` which undoes the squeeze on `[-8/5, 8/5]`.  Along an arm a coordinate runs by
`Clasper.ModelBridge.armRun`, which passes `4` exactly where the box around the band begins.

## Main results

* `Clasper.ModelBridge.settle_squeeze`, `abs_settle_lt`, `settle_eq_self`
* `Clasper.ModelBridge.four_lt_armRun_iff`, `armRun_eq_edgeX`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.ClaspModel (clamp clamp_props clamp_neg contDiff_clamp exists_hasDerivAt_clamp)

variable {x : ℝ}

/-- A smooth increasing surjection of the line has an inverse with the same properties. -/
theorem invFun_props {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ x, ∃ d, 0 < d ∧ HasDerivAt F d x) (hs : Surjective F) :
    ContDiff ℝ ∞ (invFun F) ∧ (∀ x, invFun F (F x) = x) ∧ (∀ y, F (invFun F y) = y) ∧
      ∀ y, ∃ d, 0 < d ∧ HasDerivAt (invFun F) d y := by
  have hd' : ∀ x, 0 < deriv F x := fun x => by
    obtain ⟨d, h0, h⟩ := hd x
    rwa [h.deriv]
  have hC : ContDiff ℝ ∞ (invFun F) :=
    MonotoneInterpolation.homeomorph_symm_eq_invFun hd' hs ▸
      MonotoneInterpolation.contDiff_homeomorph_symm hF hd' hs
  exact ⟨hC, leftInverse_invFun (strictMono_of_deriv_pos hd').injective,
    fun y => invFun_eq (hs y), fun y => ⟨_, MonotoneInterpolation.deriv_invFun_pos hF hd' (hs y),
      (hC.differentiable (by simp) y).hasDerivAt⟩⟩

/-! ### Positions along slots and bands -/

theorem surjective_nodeU : Surjective nodeU := by
  refine contDiff_nodeU.continuous.surjective
    (Tendsto.congr' (f₁ := fun x => (417 / 200 + x / 400) / reach) ?_ ?_)
    (Tendsto.congr' (f₁ := id) ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop (29 / 20 : ℝ)] with x hx
    rw [← reach_mul_nodeU hx, mul_div_cancel_left₀ _ reach_pos.ne']
  · exact (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const (by norm_num))).atTop_div_const
      reach_pos
  · filter_upwards [eventually_le_atBot (213 / 200 : ℝ)] with x hx
    rw [nodeU_eq_self hx]
    rfl

theorem surjective_edgeU : Surjective edgeU := by
  refine contDiff_edgeU.continuous.surjective
    (Tendsto.congr' (f₁ := fun x => 13 / 5 + 4 * x / 15) ?_ ?_)
    (Tendsto.congr' (f₁ := fun x => 429 / 200 + x / 200) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (-8 / 5 : ℝ)] with x hx
    rw [edgeU_eq_middle hx]
  · exact tendsto_const_nhds.add_atTop
      ((tendsto_id.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num))
  · filter_upwards [eventually_le_atBot (-17 / 10 : ℝ)] with x hx
    rw [edgeU_eq_outer hx]
  · exact tendsto_const_nhds.add_atBot (tendsto_id.atBot_div_const (by norm_num))

/-- The extension of the squeeze from `[-8/5, 8/5]` to an odd bijection of the line. -/
def squeezeExt (x : ℝ) : ℝ :=
  squeeze x + (step (8 / 5) (19 / 10) x * (x - 8 / 5) - step (8 / 5) (19 / 10) (-x) * (-x - 8 / 5))

theorem squeezeExt_eq (h : |x| ≤ 8 / 5) : squeezeExt x = squeeze x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [squeezeExt, step_eq_zero (by norm_num : (8 / 5 : ℝ) < 19 / 10) h2,
    step_eq_zero (by norm_num : (8 / 5 : ℝ) < 19 / 10) (by linarith : -x ≤ 8 / 5)]

theorem squeezeExt_neg (x : ℝ) : squeezeExt (-x) = -squeezeExt x := by
  simp only [squeezeExt, neg_neg]
  rw [show squeeze (-x) = -squeeze x from clamp_neg x]
  ring

theorem contDiff_squeezeExt : ContDiff ℝ ∞ squeezeExt :=
  contDiff_squeeze.add ((contDiff_step.mul (contDiff_id.sub contDiff_const)).sub
    ((contDiff_step.comp contDiff_neg).mul (contDiff_id.neg.sub contDiff_const)))

theorem exists_hasDerivAt_squeezeExt (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt squeezeExt d x := by
  obtain ⟨q, hq, hqd⟩ := exists_hasDerivAt_squeeze x
  have key : ∀ y : ℝ, ∃ d, 0 ≤ d ∧
      HasDerivAt (fun z => step (8 / 5) (19 / 10) z * (z - 8 / 5)) d y := fun y => by
    obtain ⟨s, hs, hsd, hsupp⟩ := exists_hasDerivAt_step (x := y)
      (by norm_num : (8 / 5 : ℝ) < 19 / 10)
    refine ⟨_, ?_, hsd.mul ((hasDerivAt_id y).sub_const _)⟩
    have h0 : 0 ≤ step (8 / 5) (19 / 10) y := step_nonneg
    rcases eq_or_ne s 0 with h | h
    · simp [h, h0]
    · have := (hsupp h).1
      show 0 ≤ s * (y - 8 / 5) + step (8 / 5) (19 / 10) y * 1
      nlinarith
  obtain ⟨a, ha, had⟩ := key x
  obtain ⟨b, hb, hbd⟩ := key (-x)
  exact ⟨q + (a - b * -1), by linarith,
    hqd.add (had.sub (HasDerivAt.comp x hbd (hasDerivAt_neg x)))⟩

theorem surjective_squeezeExt : Surjective squeezeExt := by
  have key : Tendsto squeezeExt atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-3) tendsto_id)
    filter_upwards [eventually_ge_atTop (19 / 10 : ℝ)] with x hx
    simp [squeezeExt, step_eq_one (by norm_num : (8 / 5 : ℝ) < 19 / 10) hx,
      step_eq_zero (by norm_num : (8 / 5 : ℝ) < 19 / 10) (by linarith : -x ≤ 8 / 5)]
    linarith [(abs_lt.1 (abs_squeeze_lt x)).1]
  refine contDiff_squeezeExt.continuous.surjective key ?_
  have h := tendsto_neg_atTop_atBot.comp (key.comp tendsto_neg_atBot_atTop)
  refine h.congr fun x => ?_
  simp [squeezeExt_neg]

/-- The coordinate of a box read from a squeezed coordinate. -/
def settle (x : ℝ) : ℝ := clamp (8 / 5) 2 (invFun squeezeExt x)

theorem abs_settle_lt (x : ℝ) : |settle x| < 2 :=
  (clamp_props (by norm_num) (by norm_num) _).2

theorem contDiff_settle : ContDiff ℝ ∞ settle :=
  contDiff_clamp.comp (invFun_props contDiff_squeezeExt exists_hasDerivAt_squeezeExt
    surjective_squeezeExt).1

theorem exists_hasDerivAt_settle (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt settle d x := by
  obtain ⟨a, ha, had⟩ := (invFun_props contDiff_squeezeExt exists_hasDerivAt_squeezeExt
    surjective_squeezeExt).2.2.2 x
  obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_clamp (b := (8 : ℝ) / 5) (B := 2)
    (by norm_num) (by norm_num) (invFun squeezeExt x)
  exact ⟨b * a, mul_pos hb ha, HasDerivAt.comp x hbd had⟩

theorem strictMono_settle : StrictMono settle :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_settle

/-- The map undoes the squeeze. -/
theorem settle_squeeze (h : |x| ≤ 8 / 5) : settle (squeeze x) = x := by
  rw [settle, ← squeezeExt_eq h, (invFun_props contDiff_squeezeExt exists_hasDerivAt_squeezeExt
    surjective_squeezeExt).2.1]
  exact (clamp_props (by norm_num) (by norm_num) x).1 h

theorem settle_eq_self (h : |x| ≤ 1) : settle x = x := by
  conv_lhs => rw [← squeeze_eq_self h]
  exact settle_squeeze (by linarith)

theorem settle_neg (x : ℝ) : settle (-x) = -settle x := by
  have h := (invFun_props contDiff_squeezeExt exists_hasDerivAt_squeezeExt surjective_squeezeExt)
  have e : invFun squeezeExt (-x) = -invFun squeezeExt x :=
    (strictMono_of_exists_hasDerivAt exists_hasDerivAt_squeezeExt).injective
      (by rw [squeezeExt_neg, h.2.2.1, h.2.2.1])
  rw [settle, settle, e, clamp_neg]

theorem min_le_abs_settle (x : ℝ) : min |x| 1 ≤ |settle x| := by
  rcases le_or_gt |x| 1 with h | h
  · rw [settle_eq_self h]
    exact min_le_left _ _
  · rw [min_eq_right h.le]
    rcases le_abs'.1 h.le with h | h
    · have := strictMono_settle.monotone h
      rw [settle_eq_self (by norm_num : |(-1 : ℝ)| ≤ 1)] at this
      linarith [neg_le_abs (settle x)]
    · have := strictMono_settle.monotone h
      rw [settle_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)] at this
      exact this.trans (le_abs_self _)

/-- The coordinate along the first half of an edge over the position `u` along the band. -/
def edgeX : ℝ → ℝ := invFun edgeU

theorem edgeX_props : ContDiff ℝ ∞ edgeX ∧ (∀ x, edgeX (edgeU x) = x) ∧
    (∀ y, edgeU (edgeX y) = y) ∧ ∀ y, ∃ d, 0 < d ∧ HasDerivAt edgeX d y :=
  invFun_props contDiff_edgeU exists_hasDerivAt_edgeU surjective_edgeU

theorem strictMono_edgeX : StrictMono edgeX :=
  strictMono_of_exists_hasDerivAt edgeX_props.2.2.2

theorem edgeX_center : edgeX (13 / 5) = 0 := by
  have h : edgeU 0 = 13 / 5 := by rw [edgeU_eq_middle (by norm_num)]; norm_num
  rw [← h, edgeX_props.2.1]

/-- The coordinate along an arm over the position `u` along the band. -/
def armRun : ℝ → ℝ :=
  mix (213 / 100) (427 / 200) (fun u => 4 + 4 * (u - 17 / 10)) fun u => 10 + edgeX u

theorem contDiff_armRun : ContDiff ℝ ∞ armRun :=
  contDiff_mix (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    (contDiff_const.add edgeX_props.1)

theorem exists_hasDerivAt_armRun (u : ℝ) : ∃ d, 0 < d ∧ HasDerivAt armRun d u := by
  obtain ⟨a, ha, had⟩ := edgeX_props.2.2.2 u
  refine exists_hasDerivAt_mix (by norm_num)
    ((((hasDerivAt_id u).sub_const (17 / 10 : ℝ)).const_mul 4).const_add 4) (by norm_num)
    (had.const_add 10) ha fun h => ?_
  have e : edgeU (-3) = 213 / 100 := by rw [edgeU_eq_outer (by norm_num)]; norm_num
  have := strictMono_edgeX h.1
  rw [← e, edgeX_props.2.1] at this
  have := h.2
  show 4 + 4 * (u - 17 / 10) ≤ 10 + edgeX u
  linarith

theorem strictMono_armRun : StrictMono armRun :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_armRun

theorem armRun_eq_line (h : x ≤ 213 / 100) : armRun x = 4 + 4 * (x - 17 / 10) :=
  mix_eq_left (by norm_num) h

theorem armRun_eq_edgeX (h : 427 / 200 ≤ x) : armRun x = 10 + edgeX x :=
  mix_eq_right (by norm_num) h

theorem four_lt_armRun_iff : 4 < armRun x ↔ 17 / 10 < x := by
  have e : armRun (17 / 10) = 4 := by rw [armRun_eq_line (by norm_num)]; norm_num
  rw [← e, strictMono_armRun.lt_iff_lt]

theorem armRun_le_ten_iff : armRun x ≤ 10 ↔ x ≤ 13 / 5 := by
  have e : armRun (13 / 5) = 10 := by
    rw [armRun_eq_edgeX (by norm_num), edgeX_center, add_zero]
  rw [← e, strictMono_armRun.le_iff_le]

theorem two_lt_armRun (h : 79 / 50 ≤ x) : 2 < armRun x := by
  have e : armRun (79 / 50) = 4 + 4 * (79 / 50 - 17 / 10) := armRun_eq_line (by norm_num)
  have := strictMono_armRun.monotone h
  linarith

theorem armRun_lt_six (h : x < 103 / 50) : armRun x < 6 := by
  rw [armRun_eq_line (by linarith)]
  linarith

end Clasper.ModelBridge
