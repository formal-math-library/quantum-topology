/-
The zeros of the field between the edges in the slab of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Construction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.FootChart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Height
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Product
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.LinearZero

/-!
# The zeros in the slab

Where the field between the edges is a product, its zeros in the slab lie over the saddles of the
flow along the sheet, at the four slopes at which the speed vanishes.  There the first two
coordinates of the chart of the saddle at the foot and the slope make the field linear, with
rates one, minus one and, across the sheet, minus one at the slopes `-3` and `1` and one at `-1`
and `3`.  So the zeros at `-1` and `3` have index one and negative height, those at `-3` and `1`
index two and positive height.

## Main results

* `Canon.Sutured.BetweenData.IsProduct.isLinearZero_slab`
* `Canon.Sutured.BetweenData.IsProduct.mem_slabZeros_iff`
* `Canon.Sutured.BetweenData.IsProduct.slab_lists`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An angle of less than half a turn is the angle of its slope. -/
theorem slabAngle_slope {r : ℝ} (hr : r ≠ 0) {b : ℝ} (hb : |b| < Real.pi) :
    slabAngle r (SlabAngle.slope r (Complex.exp (b * Complex.I))) = b := by
  have hτ : slabAngle r (2 * Real.tan (b / 2) / r) = b := by
    rw [slabAngle, show r * (2 * Real.tan (b / 2) / r) / 2 = Real.tan (b / 2) by field_simp,
      Real.arctan_tan (by linarith [(abs_lt.1 hb).1]) (by linarith [(abs_lt.1 hb).2])]
    ring
  conv_rhs => rw [← hτ]
  congr 1
  conv_lhs => rw [← hτ]
  exact slope_exp _ hr

/-- Below a slope the angle is below that of the slope. -/
theorem abs_slabAngle_le {r τ c : ℝ} (hr : 0 < r) (hτ : |τ| ≤ c) :
    |slabAngle r τ| ≤ slabAngle r c :=
  abs_le.2 ⟨slabAngle_neg r c ▸ (strictMono_slabAngle hr).monotone (abs_le.1 hτ).1,
    (strictMono_slabAngle hr).monotone (abs_le.1 hτ).2⟩

/-- The cosine of the angle of a slope is above one half in a narrow slab. -/
theorem half_lt_cos_slabAngle {r τ : ℝ} (hsmall : |r * τ / 2| ≤ 1 / 2) :
    1 / 2 < Real.cos (slabAngle r τ) := by
  rw [slabAngle, Real.cos_two_mul, Real.cos_sq_arctan]
  have h1 : (r * τ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hsmall]
  have h2 : 4 / 5 ≤ 1 / (1 + (r * τ / 2) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ}

/-- The orbit of a point of the open sheet stays in the open side in the tube. -/
theorem SheetTube.pos_flow (T : SheetTube h φ) {x : N} (hx : 0 < h x) (h1 : φ x = 1) {t : ℝ}
    (ht : |t| ≤ T.width) : 0 < h (T.flow t x) := by
  obtain ⟨-, -, h2⟩ := T.segment x hx.le h1 t ht
  rcases lt_or_ge (h (T.flow t x)) T.depth with hlt | hge
  · rw [h2 hlt]; exact hx
  · exact T.depth_pos.trans_le hge

namespace BetweenData

variable {B : BetweenData h s φ}

include B in
/-- The rate of the slope is twice the turn rate over `r (1 + re φ)`. -/
theorem rateAlong_slope (X : N → EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≠ 0) {x : N}
    (hx : 0 ≤ h x) (hre : (φ x).re ≠ -1) :
    rateAlong X (fun y => SlabAngle.slope r (φ y)) x =
      2 * turnRate X φ x / (r * (1 + (φ x).re)) := by
  have hn : ‖φ x‖ = 1 := (B.norm_eq_one x hx).self_of_nhds
  set γ : ℝ → ℂ := fun t => φ x * Complex.exp (((t * turnRate X φ x : ℝ) : ℂ) * Complex.I)
    with hγdef
  have hγ0 : γ 0 = φ x := by simp [hγdef]
  have h1 : HasDerivAt γ (φ x * ((turnRate X φ x : ℂ) * Complex.I)) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const (turnRate X φ x)).ofReal_comp.mul_const
      Complex.I).cexp).const_mul (φ x)).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun t => (γ t).re) (-(turnRate X φ x * (γ 0).im)) 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
    simp [hγ0]; ring
  have h4 : HasDerivAt (fun t => (γ t).im) (turnRate X φ x * (γ 0).re) 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
    simp [hγ0]; ring
  refine B.rateAlong_comp_map X ((SlabAngle.contDiffAt_slope hr hre).differentiableAt (by simp)) hx
    ((SlabAngle.hasDerivAt_slope h3 h4 ?_ hr (by rw [hγ0]; exact hre)).congr_deriv ?_)
  · rw [hγ0, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  · rw [hγ0]

namespace IsProduct

variable [T2Space N] {T : SheetTube h φ} {G : SheetFlow o h s φ}
  (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
  (hw : slabAngle r 3 < T.width)

include hB hr hr3

/-- In the slab the slope has the slowed speed over twice the width as rate. -/
theorem rateAlong_slope_field {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width)
    (hre : 1 / 2 ≤ (φ y).re) (h4 : |SlabAngle.slope r (φ y)| ≤ 4) :
    rateAlong (B.field r) (fun z => SlabAngle.slope r (φ z)) y =
      SlabProfile.speed (SlabAngle.slope r (φ y)) *
        SlabProfile.slowing r (SlabAngle.slope r (φ y)) / (2 * r) := by
  obtain ⟨hx, hx1, hfl⟩ := T.foot_spec hy ha
  have hexp : Complex.exp ((φ y).arg * Complex.I) = φ y := by
    have := T.map_flow hx hx1 ha
    rw [hfl] at this
    exact this.symm
  have hturn : turnRate (B.field r) φ y = 1 / 2 + SlabAngle.speedShift r (φ y) := by
    rw [← rateAlong_arg_eq_turnRate ((T.contMDiff_map y).mdifferentiableAt (by simp))
      (T.mem_slitPlane y (T.cover y hy ha).1) (T.norm_eq_one y hy),
      (hB.rate_arg_foot hy ha).1, slabRate, hexp]
  rw [rateAlong_slope (B := B) _ hr.ne' hy (by linarith), hturn,
    SlabAngle.speedShift_inner hre h4]
  have h1 : 1 + (φ y).re ≠ 0 := by linarith
  field_simp
  ring

omit hB in
/-- At a root of the speed a narrow slab keeps half the slope at most one half. -/
theorem abs_mul_root_le {τ : ℝ} (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) :
    |r * τ / 2| ≤ 1 / 2 := by
  rcases hτ with rfl | rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩

include hw

omit hB hr3 [T2Space N] in
/-- The angle at a root of the speed is inside the tube. -/
theorem abs_slabAngle_root_lt {τ : ℝ} (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) :
    |slabAngle r τ| < T.width := by
  refine (abs_slabAngle_le hr ?_).trans_lt hw
  rcases hτ with rfl | rfl | rfl | rfl <;> norm_num

omit hB hr3 in
/-- The point over a saddle at a root of the speed is in the open side and in the tube, with its
slope the root and the saddle as foot. -/
theorem slab_point (z : Fin G.size) {τ : ℝ} (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) :
    0 < h (T.flow (slabAngle r τ) (G.saddle z)) ∧
      (φ (T.flow (slabAngle r τ) (G.saddle z))).arg = slabAngle r τ ∧
      φ (T.flow (slabAngle r τ) (G.saddle z)) = Complex.exp (slabAngle r τ * Complex.I) ∧
      SlabAngle.slope r (φ (T.flow (slabAngle r τ) (G.saddle z))) = τ ∧
      T.foot (T.flow (slabAngle r τ) (G.saddle z)) = G.saddle z := by
  obtain ⟨hx, hx1, -⟩ := G.saddle_mem z
  have ht := (abs_slabAngle_root_lt hr hw hτ).le
  have hm := T.map_flow hx.le hx1 ht
  exact ⟨T.pos_flow hx hx1 ht, T.arg_flow hx.le hx1 ht, hm, by rw [hm, slope_exp τ hr.ne'],
    T.foot_flow hx.le hx1 ht⟩

/-- The field vanishes over a saddle at a root of the speed. -/
theorem field_slab_point (z : Fin G.size) {τ : ℝ} (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) :
    B.field r (T.flow (slabAngle r τ) (G.saddle z)) = 0 := by
  obtain ⟨hp, ha, hm, -, hf⟩ := slab_point (G := G) hr hw z hτ
  have h0 : 1 / 2 + SlabAngle.speedShift r (φ (T.flow (slabAngle r τ) (G.saddle z))) = 0 := by
    rw [hm]
    exact slabRate_slabAngle hr.ne' (abs_mul_root_le hr hr3 hτ) hτ
  have hle := (abs_slabAngle_root_lt hr hw hτ).le
  rw [hB.field_eq hp.le (by rwa [ha]), h0, zero_smul, add_zero,
    SheetTube.spread, hf, (G.saddle_mem z).2.2]
  exact map_zero _

/-- Over a saddle the foot and the slope make a chart in which the field is linear. -/
theorem exists_slab_chart (z : Fin G.size) {τ σ : ℝ}
    (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3)
    (hσ : ∀ t, |t - τ| ≤ 1 / 100 →
      SlabProfile.speed t * SlabProfile.slowing r t / (2 * r) = σ * (t - τ)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N,
      T.flow (slabAngle r τ) (G.saddle z) ∈ e.source ∧
      e (T.flow (slabAngle r τ) (G.saddle z)) = 0 ∧
      ∀ y ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e y (B.field r y) =
        WithLp.toLp 2 ![e y 0, -(e y 1), σ * e y 2] := by
  obtain ⟨hp, hpa, hpm, hps, hpf⟩ := slab_point (G := G) hr hw z hτ
  set p := T.flow (slabAngle r τ) (G.saddle z)
  have hlt : |(φ p).arg| < T.width := hpa ▸ abs_slabAngle_root_lt hr hw hτ
  have hpD : p ∈ T.domain := (T.cover p hp.le hlt.le).1
  have hpre : 1 / 2 < (φ p).re := by
    rw [hpm, Complex.exp_ofReal_mul_I_re]
    exact half_lt_cos_slabAngle (abs_mul_root_le hr hr3 hτ)
  obtain ⟨hc, hzc, hc0⟩ := G.chart_mem z
  have hne : ∀ {y : N}, 1 / 2 < (φ y).re → (φ y).re ≠ -1 := fun h e => by linarith
  -- where the slope is a coordinate
  set V := {y | 1 / 2 < (φ y).re}
  have hV : IsOpen V :=
    isOpen_lt continuous_const (Complex.continuous_re.comp T.contMDiff_map.continuous)
  have hslope : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => SlabAngle.slope r (φ y)) V := fun y hy =>
    ((SlabAngle.contDiffAt_slope hr.ne' (hne hy)).contMDiffAt.comp y
      (T.contMDiff_map y)).contMDiffWithinAt
  set U := V ∩ {y | |SlabAngle.slope r (φ y) - τ| < 1 / 100}
  have hU : IsOpen U := ((hslope.continuousOn.sub continuousOn_const).abs).isOpen_inter_preimage hV
    (isOpen_Iio (a := (1 / 100 : ℝ)))
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => SlabAngle.slope r (φ y) - τ) U :=
    (hslope.mono inter_subset_left).sub contMDiffOn_const
  have hrate : ∀ y ∈ U, ∀ X : N → E3, rateAlong X (fun w => SlabAngle.slope r (φ w) - τ) y =
      rateAlong X (fun w => SlabAngle.slope r (φ w)) y := fun y hy X => by
    have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun w => SlabAngle.slope r (φ w)) y :=
      (hslope.contMDiffAt (hV.mem_nhds hy.1)).mdifferentiableAt (by simp)
    simp_rw [sub_eq_add_neg]
    rw [rateAlong_add X (v := fun _ => -τ) hs mdifferentiableAt_const, rateAlong_const, add_zero]
  have hpU : p ∈ U := ⟨hpre, by simp [hps]⟩
  obtain ⟨e, he, hpe, he0, hsrc⟩ := T.exists_foot_chart hc
    (fun q hq _ h1 => (G.chart_sheet z q hq).2.1.1 h1) hp hlt (by rwa [hpf]) (by rw [hpf, hc0])
    hU hpU hg (by simp [hps]) fun v hv => by
      rw [hrate p hpU, rateAlong_slope (B := B) _ hr.ne' hp.le (hne hpre), div_eq_zero_iff,
        or_iff_left (mul_ne_zero hr.ne' (by linarith)), mul_eq_zero,
        or_iff_right two_ne_zero] at hv
      rwa [rateAlong_arg_eq_turnRate ((T.contMDiff_map p).mdifferentiableAt (by simp))
        (T.mem_slitPlane p hpD) (T.norm_eq_one p hp.le)]
  refine ⟨e, he, hpe, he0, fun y hy => ?_⟩
  obtain ⟨hyU, hy0, hya, hyc, hy1, -, -, he2⟩ := hsrc y hy
  have hed : MDifferentiableAt (𝓡 3) (𝓡 3) e y :=
    (MorseDynamics.mdifferentiable_chart he).mdifferentiableAt hy
  have hev : ∀ {k : Fin 3} {u : N → ℝ}, (∀ w ∈ e.source, e w k = u w) →
      rateAlong (fun _ => B.field r y) (fun w => e w k) y = rateAlong (B.field r) u y :=
    fun {k u} hu => by
      have he' : (fun w => e w k) =ᶠ[𝓝 y] u := eventually_of_mem (e.open_source.mem_nhds hy) hu
      rw [rateAlong, rateAlong, he'.mfderiv_eq]
      rfl
  have hyD := (T.cover y hy0.le hya.le).1
  have hcd := (MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hyc
  have hfd := (T.contMDiffOn_foot.contMDiffAt (T.isOpen_domain.mem_nhds hyD)).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hd : mfderiv (𝓡 3) (𝓡 3) (fun w => G.chart z (T.foot w)) y (B.field r y) =
      WithLp.toLp 2 ![G.chart z (T.foot y) 0, -(G.chart z (T.foot y) 1), 0] :=
    (mfderiv_comp_apply y hcd hfd (B.field r y)).trans (by
      rw [(hB.rate_arg_foot hy0.le hya.le).2]
      exact G.chart_field z _ hyc hy1)
  refine PiLp.ext fun k => (mfderiv_apply_coordinate hed (B.field r y) k).trans ?_
  fin_cases k
  · exact ((hev fun w hw' => (hsrc w hw').2.2.2.2.2.1).trans
      ((mfderiv_apply_coordinate (hcd.comp y hfd) (B.field r y) 0).symm.trans
        (congrArg (fun u : E3 => u 0) hd))).trans (by simp [(hsrc y hy).2.2.2.2.2.1])
  · exact ((hev fun w hw' => (hsrc w hw').2.2.2.2.2.2.1).trans
      ((mfderiv_apply_coordinate (hcd.comp y hfd) (B.field r y) 1).symm.trans
        (congrArg (fun u : E3 => u 1) hd))).trans (by simp [(hsrc y hy).2.2.2.2.2.2.1])
  · have hτ4 : |SlabAngle.slope r (φ y)| ≤ 4 := by
      have h3 := abs_lt.1 (show |SlabAngle.slope r (φ y) - τ| < 1 / 100 from hyU.2)
      rcases hτ with rfl | rfl | rfl | rfl <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (((hev fun w hw' => (hsrc w hw').2.2.2.2.2.2.2).trans
      (hrate y hyU (B.field r))).trans ?_).trans (by simp [he2] :
        σ * (SlabAngle.slope r (φ y) - τ) = _)
    rw [hB.rateAlong_slope_field hr hr3 hy0.le hya.le hyU.1.le hτ4]
    exact hσ _ (le_of_lt hyU.2)

/-- The zero over a saddle has index one at the slopes `-1` and `3` and two at `1` and `-3`. -/
theorem isLinearZero_slab (z : Fin G.size) :
    IsLinearZero (B.field r) (T.flow (slabAngle r (-1)) (G.saddle z)) 1 ∧
      IsLinearZero (B.field r) (T.flow (slabAngle r 3) (G.saddle z)) 1 ∧
      IsLinearZero (B.field r) (T.flow (slabAngle r 1) (G.saddle z)) 2 ∧
      IsLinearZero (B.field r) (T.flow (slabAngle r (-3)) (G.saddle z)) 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, hp, h0, hX⟩ := hB.exists_slab_chart hr hr3 hw z (τ := -1) (σ := 1) (by norm_num)
      fun t ht => by
        rw [(SlabProfile.slowed_linear hr.ne').2.1 (by simpa using ht)]; ring
    exact isLinearZero_one_of_chart he hp h0 fun y hy => (hX y hy).trans (by rw [one_mul])
  · obtain ⟨e, he, hp, h0, hX⟩ := hB.exists_slab_chart hr hr3 hw z (τ := 3) (σ := 1) (by norm_num)
      fun t ht => by
        rw [(SlabProfile.slowed_linear hr.ne').2.2.2 ht]; ring
    exact isLinearZero_one_of_chart he hp h0 fun y hy => (hX y hy).trans (by rw [one_mul])
  · obtain ⟨e, he, hp, h0, hX⟩ := hB.exists_slab_chart hr hr3 hw z (τ := 1) (σ := -1) (by norm_num)
      fun t ht => by
        rw [(SlabProfile.slowed_linear hr.ne').2.2.1 ht]; ring
    exact isLinearZero_two_of_chart he hp h0 fun y hy => (hX y hy).trans (by rw [neg_one_mul])
  · obtain ⟨e, he, hp, h0, hX⟩ :=
      hB.exists_slab_chart hr hr3 hw z (τ := -3) (σ := -1) (by norm_num) fun t ht => by
        rw [(SlabProfile.slowed_linear hr.ne').1 (by simpa using ht)]; ring
    exact isLinearZero_two_of_chart he hp h0 fun y hy => (hX y hy).trans (by rw [neg_one_mul])

omit hB hr3 in
/-- Different roots of the speed or different saddles give different points. -/
theorem slab_point_injective {z z' : Fin G.size} {τ τ' : ℝ}
    (hτ : τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) (hτ' : τ' = -3 ∨ τ' = -1 ∨ τ' = 1 ∨ τ' = 3)
    (he : T.flow (slabAngle r τ) (G.saddle z) = T.flow (slabAngle r τ') (G.saddle z')) :
    τ = τ' ∧ z = z' := by
  obtain ⟨-, ha, -, -, hf⟩ := slab_point (G := G) hr hw z hτ
  obtain ⟨-, ha', -, -, hf'⟩ := slab_point (G := G) hr hw z' hτ'
  exact ⟨(strictMono_slabAngle hr).injective (ha.symm.trans ((congrArg (fun x => (φ x).arg)
    he).trans ha')), G.injective (hf.symm.trans ((congrArg T.foot he).trans hf'))⟩

/-- **The zeros of the slab lie over the saddles at the roots of the speed.** -/
theorem mem_slabZeros_iff (hzone : B.zone = Real.cos T.width)
    (hS : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ T.width → B.sheetHeight y = G.height (T.foot y)) {x : N} :
    x ∈ B.slabZeros r ↔ ∃ z : Fin G.size, ∃ τ : ℝ, (τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) ∧
      x = T.flow (slabAngle r τ) (G.saddle z) := by
  have hwI : T.width ∈ Icc 0 Real.pi :=
    ⟨T.width_pos.le, by linarith [T.width_lt_one, Real.two_le_pi]⟩
  -- the rate of the height of the sheet
  have key : ∀ y, 0 < h y → |(φ y).arg| < T.width →
      rateAlong B.base B.sheetHeight y = rateAlong G.field G.height (T.foot y) := fun y hy ha => by
    have hyD := (T.cover y hy.le ha.le).1
    have hev : B.sheetHeight =ᶠ[𝓝 y] fun w => G.height (T.foot w) := by
      filter_upwards [(isOpen_lt continuous_const T.contMDiff_height.continuous).mem_nhds hy,
        ((T.contMDiffOn_arg.contMDiffAt
          (T.isOpen_domain.mem_nhds hyD)).continuousAt.abs).eventually_lt_const ha]
        with w w1 w2 using hS w (le_of_lt w1) w2.le
    have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G.height (T.foot y) :=
      (G.contMDiff_height _).mdifferentiableAt (by simp)
    rw [rateAlong, hev.mfderiv_eq, hB.base_eq y hy.le ha.le]
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun w => G.height (T.foot w)) y
    show L (T.spread G.field y + (1 / 2 : ℝ) • T.field y) = _
    rw [map_add, map_smul, show L (T.spread G.field y) = _ from
      T.rateAlong_comp_foot_spread hy.le ha.le hu hB.tangent,
      show L (T.field y) = 0 from T.rateAlong_comp_foot_field hyD hu, smul_zero, add_zero]
  constructor
  · rintro ⟨hx, hz, h0, hs⟩
    have ha : |(φ x).arg| ≤ T.width :=
      (abs_arg_le_iff (T.norm_eq_one x hx.le) hwI).2 (hzone ▸ hz)
    obtain ⟨hfx, hf1, hfl⟩ := T.foot_spec hx.le ha
    have hexp : φ x = Complex.exp ((φ x).arg * Complex.I) := by
      have := T.map_flow hfx hf1 ha
      rwa [hfl] at this
    set τ := SlabAngle.slope r (φ x) with hτdef
    have hτ := SlabProfile.speed_eq_zero.1 hs
    have hb : slabAngle r τ = (φ x).arg := by
      rw [hτdef, hexp, slabAngle_slope hr.ne' (by linarith [T.width_lt_one, Real.two_le_pi]),
        ← hexp]
    rw [key x hx (hb ▸ abs_slabAngle_root_lt hr hw hτ)] at h0
    obtain ⟨z, hz'⟩ : T.foot x ∈ range G.saddle := by
      by_contra hn
      exact (G.increases _ hfx hf1 hn).ne' h0
    exact ⟨z, τ, hτ, by rw [hb, hz', hfl]⟩
  · rintro ⟨z, τ, hτ, rfl⟩
    obtain ⟨hp, ha, -, hs, hf⟩ := slab_point (G := G) hr hw z hτ
    have hlt := ha ▸ abs_slabAngle_root_lt hr hw hτ
    refine ⟨hp, hzone ▸ (abs_arg_le_iff (T.norm_eq_one _ hp.le) hwI).1 hlt.le, ?_,
      by rw [hs]; exact SlabProfile.speed_eq_zero.2 hτ⟩
    rw [key _ hp hlt, hf]
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height (G.saddle z)
    show L (G.field (G.saddle z)) = 0
    rw [(G.saddle_mem z).2.2, map_zero]

/-- **The zeros between the edges.**  When the band of the slab lies outside the cut, the zeros
at the slopes `-1` and `3` are of index one with negative height, those at `1` and `-3` of index
two with positive height, and they are all the zeros and all the zeros of the slab. -/
theorem slab_lists {ε : ℝ} {f : N → ℝ} (hb : B.IsBetweenHeight ε r f)
    (hzone : B.zone = Real.cos T.width)
    (hS : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ T.width → B.sheetHeight y = G.height (T.foot y))
    (hband : ∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re →
      Complex.normSq (φ x - 1) * h x - ε < 0)
    {pl ph : Fin G.size ⊕ Fin G.size → N}
    (hpl : pl = Sum.elim (fun z => T.flow (slabAngle r (-1)) (G.saddle z))
      fun z => T.flow (slabAngle r 3) (G.saddle z))
    (hph : ph = Sum.elim (fun z => T.flow (slabAngle r 1) (G.saddle z))
      fun z => T.flow (slabAngle r (-3)) (G.saddle z)) :
    (∀ k, Complex.normSq (φ (pl k) - 1) * h (pl k) - ε < 0 ∧ 0 < h (pl k) ∧
      IsLinearZero (B.field r) (pl k) 1 ∧ f (pl k) < 0) ∧
    (∀ k, Complex.normSq (φ (ph k) - 1) * h (ph k) - ε < 0 ∧ 0 < h (ph k) ∧
      IsLinearZero (B.field r) (ph k) 2 ∧ 0 < f (ph k)) ∧
    Injective (Sum.elim pl ph) ∧
    (∀ x ∈ B.between ε, B.field r x = 0 → x ∈ range pl ∪ range ph) ∧
    ∀ x ∈ B.between ε, x ∈ B.slabZeros r → B.field r x = 0 := by
  subst hpl hph
  have hpt : ∀ (z : Fin G.size) τ, (τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3) →
      Complex.normSq (φ (T.flow (slabAngle r τ) (G.saddle z)) - 1) *
          h (T.flow (slabAngle r τ) (G.saddle z)) - ε < 0 ∧
        0 < h (T.flow (slabAngle r τ) (G.saddle z)) ∧
        f (T.flow (slabAngle r τ) (G.saddle z)) ≠ 0 ∧
        (0 < f (T.flow (slabAngle r τ) (G.saddle z)) ↔ 0 < SlabProfile.barrier τ) :=
    fun z τ hτ => by
    obtain ⟨hp, -, hm, hs, -⟩ := slab_point (G := G) hr hw z hτ
    have h4 : |slabAngle r τ| ≤ slabAngle r 4 :=
      abs_slabAngle_le hr (by rcases hτ with rfl | rfl | rfl | rfl <;> norm_num)
    have hpi : slabAngle r 4 ≤ Real.pi := by
      rw [slabAngle]; linarith [Real.arctan_lt_pi_div_two (r * 4 / 2)]
    have hg := hband _ hp.le (by
      rw [hm, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (slabAngle r τ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi h4)
    have hsl := hb.slab_sign _ ⟨hp.le, sub_nonpos.1 hg.le⟩
      ((hB.mem_slabZeros_iff hr hr3 hw hzone hS).2 ⟨z, τ, hτ, rfl⟩)
    rw [hs] at hsl
    exact ⟨hg, hp, hsl.1, hsl.2⟩
  obtain ⟨b3n, b1n, b1, b3⟩ := SlabProfile.barrier_signs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (z | z)
    · obtain ⟨hg, hp, hne, hiff⟩ := hpt z (-1) (by norm_num)
      exact ⟨hg, hp, (hB.isLinearZero_slab hr hr3 hw z).1,
        (not_lt.1 fun h0 => b1n.not_gt (hiff.1 h0)).lt_of_ne hne⟩
    · obtain ⟨hg, hp, hne, hiff⟩ := hpt z 3 (by norm_num)
      exact ⟨hg, hp, (hB.isLinearZero_slab hr hr3 hw z).2.1,
        (not_lt.1 fun h0 => b3.not_gt (hiff.1 h0)).lt_of_ne hne⟩
  · rintro (z | z)
    · obtain ⟨hg, hp, -, hiff⟩ := hpt z 1 (by norm_num)
      exact ⟨hg, hp, (hB.isLinearZero_slab hr hr3 hw z).2.2.1, hiff.2 b1⟩
    · obtain ⟨hg, hp, -, hiff⟩ := hpt z (-3) (by norm_num)
      exact ⟨hg, hp, (hB.isLinearZero_slab hr hr3 hw z).2.2.2, hiff.2 b3n⟩
  · rintro ((z | z) | (z | z)) ((z' | z') | (z' | z')) he <;>
      obtain ⟨hτ, rfl⟩ := slab_point_injective (G := G) hr hw (by norm_num) (by norm_num) he <;>
      first
        | rfl
        | norm_num at hτ
  · intro x hx h0
    have hxs : x ∈ B.slabZeros r := by
      by_contra hn
      have hpos := hb.increases x hx hn
      let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
      rw [show rateAlong (B.field r) f x = L (B.field r x) from rfl, h0, map_zero] at hpos
      exact hpos.false
    obtain ⟨z, τ, hτ, rfl⟩ := (hB.mem_slabZeros_iff hr hr3 hw hzone hS).1 hxs
    rcases hτ with rfl | rfl | rfl | rfl
    exacts [Or.inr ⟨Sum.inr z, rfl⟩, Or.inl ⟨Sum.inl z, rfl⟩, Or.inr ⟨Sum.inl z, rfl⟩,
      Or.inl ⟨Sum.inr z, rfl⟩]
  · intro x _ hxs
    obtain ⟨z, τ, hτ, rfl⟩ := (hB.mem_slabZeros_iff hr hr3 hw hzone hS).1 hxs
    exact hB.field_slab_point hr hr3 hw z hτ

end IsProduct

end BetweenData

end Canon.Sutured

end
