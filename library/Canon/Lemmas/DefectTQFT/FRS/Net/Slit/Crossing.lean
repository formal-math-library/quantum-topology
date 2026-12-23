/-
Curves across the boundary of a slit ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Chart

/-!
# Curves across the boundary of a slit ring

Near a point where it crosses a circle of the ring or the slit transversally, a curve runs in each
direction either outside of the ring and of its boundary, or inside with the coordinates going to
infinity monotonically.

## Main definitions

* `DefectTQFT.Net.IsSlitCrossing`: the set is a transversal curve at a point of the boundary.

## Main results

* `DefectTQFT.Net.IsSlitCrossing.exists_stub`: its behaviour in the ring.
-/

open Set Metric Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

variable {c : Plane} {α r R : ℝ}

/-- The squared norm of the coordinates of the slit ring. -/
def slitNorm (c : Plane) (α r R : ℝ) (z : Plane) : ℝ := ‖slitCoord c α r R z‖ ^ 2

/-- The set is near the point `p` a curve crossing the boundary of the slit ring there: a circle
off the slit, or the slit between the circles. -/
def IsSlitCrossing (G : Set Plane) (c : Plane) (α r R : ℝ) (p : Plane) : Prop :=
  ∃ γ : ℝ → Plane, γ 0 = p ∧ (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧
    (∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z) ∧
    (((dist p c = r ∨ dist p c = R) ∧ 0 < dist p c + slitFrame c α p 0 ∧
        deriv (fun s => dist (γ s) c) 0 ≠ 0) ∨
      (dist p c ∈ Ioo r R ∧ dist p c + slitFrame c α p 0 = 0 ∧
        deriv (fun s => slitFrame c α (γ s) 1) 0 ≠ 0))

/-- The squared norm, on the ring. -/
theorem slitNorm_eq {z : Plane} (hz : z ∈ slitSet c α r R) :
    slitNorm c α r R z = (1 - slitLevel r R (dist z c) ^ 2)⁻¹ - 1 +
      (slitFrame c α z 1 / (dist z c + slitFrame c α z 0)) ^ 2 := by
  have h : 0 < 1 - slitLevel r R (dist z c) ^ 2 := sub_pos.2 (slitLevel_sq_lt_one hz.1)
  rw [slitNorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [slitCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  congr 1
  rw [div_pow, sq_sqrt h.le]
  field_simp
  ring

/-- Off the line of the slit, the tangent of the half angle in its other form. -/
theorem slit_half_eq {z : Plane} (hz : slitFrame c α z 1 ≠ 0) :
    0 < dist z c + slitFrame c α z 0 ∧
      slitFrame c α z 1 / (dist z c + slitFrame c α z 0) =
        (dist z c - slitFrame c α z 0) / slitFrame c α z 1 := by
  have hsq := sq_slitFrame (c := c) (α := α) z
  have hpos : 0 < dist z c + slitFrame c α z 0 := by
    nlinarith [dist_nonneg (x := z) (y := c), mul_self_pos.2 hz]
  refine ⟨hpos, ?_⟩
  rw [div_eq_div_iff hpos.ne' hz]
  linear_combination hsq

/-- Near a point where the derivative is not zero, the increment has the sign of the argument times
that derivative. -/
theorem eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (hd : d ≠ 0) :
    ∀ᶠ s in 𝓝[≠] 0, 0 < s * d * (f s - f 0) := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 h).mul (tendsto_const_nhds (x := d))
  filter_upwards [ht.eventually (eventually_gt_nhds (mul_self_pos.2 hd)), self_mem_nhdsWithin]
    with s hs (hs0 : s ≠ 0)
  rw [slope_def_field, sub_zero] at hs
  rw [show s * d * (f s - f 0) = s ^ 2 * ((f s - f 0) / s * d) by field_simp]
  positivity

/-- The derivative of a smooth function is continuous. -/
theorem continuousAt_deriv_of_smooth {f : ℝ → ℝ} {a : ℝ} (h : ContDiffAt ℝ ∞ f a) :
    ContinuousAt (deriv f) a := by
  rw [show deriv f = fun s => fderiv ℝ f s 1 from funext fun s => (fderiv_apply_one_eq_deriv).symm]
  exact ((h.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)

/-- A function whose derivative is not zero near a point is injective there. -/
theorem eventually_injOn_of_deriv_ne {f : ℝ → ℝ} (hf : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f s)
    (hd : deriv f 0 ≠ 0) : ∀ᶠ η in 𝓝[>] (0 : ℝ), InjOn f (Icc (-η) η) := by
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 (hf.and
    ((continuousAt_deriv_of_smooth hf.self_of_nhds).eventually_ne hd))
  filter_upwards [Ioo_mem_nhdsGT he] with η hη
  have hmem : ∀ s ∈ Icc (-η) η, ContDiffAt ℝ ∞ f s ∧ deriv f s ≠ 0 := fun s hs => hesub (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hη.2])
  intro a ha b hb hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt
    (fun s hs => (hmem s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).1.continuousAt.continuousWithinAt) hab
  exact (hmem x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩).2 hx0

/-- The derivative of the squared norm at a circle, near it, points away from the ring. -/
theorem eventually_stub_sphere (hr : 0 < r) (hrR : r < R) {γ : ℝ → Plane}
    (hγ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) (hp : dist (γ 0) c = r ∨ dist (γ 0) c = R)
    (hpos : 0 < dist (γ 0) c + slitFrame c α (γ 0) 0)
    (hne : deriv (fun s => dist (γ s) c) 0 ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ᶠ s in 𝓝[≠] 0,
      (d * s < 0 → γ s ∈ slitSet c α r R ∧ s * deriv (fun s => slitNorm c α r R (γ s)) s < 0) ∧
      (0 < d * s → γ s ∉ slitSet c α r R ∪ slitBoundary c α r R) := by
  have hdR : (0 : ℝ) < R - r := sub_pos.2 hrR
  have hne0 : γ 0 ≠ c := fun e => by
    rcases hp with h | h <;> rw [e, dist_self] at h <;> linarith
  set n := fun s => dist (γ s) c
  set L := fun s => slitLevel r R (n s)
  set P := fun s => slitFrame c α (γ s) 1 / (n s + slitFrame c α (γ s) 0)
  have hγc : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  have hn : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ n s := by
    filter_upwards [hγ, hγc.eventually_ne hne0] with s hs hsc
    exact hs.dist ℝ contDiffAt_const hsc
  have hpos' : ∀ᶠ s in 𝓝 0, 0 < n s + slitFrame c α (γ s) 0 :=
    ((hn.self_of_nhds.continuousAt.add
      ((contDiff_slitFrame 0).continuous.continuousAt.comp hγc)).eventually
      (eventually_gt_nhds hpos))
  have hL : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ L s := by
    filter_upwards [hn] with s hs
    exact (((contDiffAt_const.mul hs).sub contDiffAt_const).sub contDiffAt_const).div_const _
  have hP : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ P s := by
    filter_upwards [hγ, hn, hpos'] with s hs hs' hs''
    exact ((contDiff_slitFrame 1).contDiffAt.comp s hs).div
      (hs'.add ((contDiff_slitFrame 0).contDiffAt.comp s hs)) hs''.ne'
  have hL0 : L 0 ^ 2 = 1 := by
    rcases hp with h | h <;> simp only [L, n, slitLevel, h]
    · rw [show 2 * r - r - R = -(R - r) by ring, neg_div, div_self hdR.ne']; norm_num
    · rw [show 2 * R - r - R = R - r by ring, div_self hdR.ne']; norm_num
  have hdL : deriv L 0 = 2 * deriv n 0 / (R - r) := by
    have h : HasDerivAt (fun s => (2 * n s - r - R) / (R - r)) (2 * deriv n 0 / (R - r)) 0 :=
      ((((hn.self_of_nhds.differentiableAt (by simp)).hasDerivAt.const_mul 2).sub_const r).sub_const
        R).div_const _
    exact h.deriv
  have hd0 : L 0 * deriv L 0 ≠ 0 := mul_ne_zero (fun e => by simp [e] at hL0)
    (hdL ▸ div_ne_zero (mul_ne_zero two_ne_zero hne) hdR.ne')
  refine ⟨L 0 * deriv L 0, hd0, ?_⟩
  set D := fun s => 2 * L s * deriv L s + 2 * P s * deriv P s * (1 - L s ^ 2) ^ 2
  have hDc : ContinuousAt D 0 :=
    (((continuousAt_const.mul hL.self_of_nhds.continuousAt).mul
      (continuousAt_deriv_of_smooth hL.self_of_nhds))).add
      (((continuousAt_const.mul hP.self_of_nhds.continuousAt).mul
        (continuousAt_deriv_of_smooth hP.self_of_nhds)).mul
        ((continuousAt_const.sub (hL.self_of_nhds.continuousAt.pow 2)).pow 2))
  have hD : ∀ᶠ s in 𝓝 0, 0 < D s * (L 0 * deriv L 0) := by
    refine (hDc.mul continuousAt_const).eventually (eventually_gt_nhds ?_)
    show 0 < (2 * L 0 * deriv L 0 + 2 * P 0 * deriv P 0 * (1 - L 0 ^ 2) ^ 2) * (L 0 * deriv L 0)
    rw [hL0]
    nlinarith [mul_self_pos.2 hd0]
  have hsign := eventually_sign_of_hasDerivAt
    ((hL.self_of_nhds.differentiableAt (by simp)).hasDerivAt.const_mul (L 0)) hd0
  have hLpos : ∀ᶠ s in 𝓝 0, 0 < L 0 * L s :=
    (continuousAt_const.mul hL.self_of_nhds.continuousAt).eventually
      (eventually_gt_nhds (show 0 < L 0 * L 0 by rw [← sq, hL0]; norm_num))
  filter_upwards [hsign, hD.filter_mono nhdsWithin_le_nhds, hpos'.filter_mono nhdsWithin_le_nhds,
    hLpos.filter_mono nhdsWithin_le_nhds, nhdsWithin_le_nhds hL.eventually_nhds,
    nhdsWithin_le_nhds hP.eventually_nhds, nhdsWithin_le_nhds hpos'.eventually_nhds,
    nhdsWithin_le_nhds hn.eventually_nhds] with s hs hDs hps hLs hLev hPev hpev hnev
  have hsq : L s ^ 2 = (L 0 * L s) ^ 2 := by rw [mul_pow, hL0, one_mul]
  rw [show s * (L 0 * deriv L 0) * (L 0 * L s - L 0 * L 0) =
    L 0 * deriv L 0 * s * (L 0 * L s - 1) by rw [← sq (L 0), hL0]; ring] at hs
  have hmemIoo : ∀ u, L u ^ 2 < 1 → n u ∈ Ioo r R := fun u hu => by
    have h1 : |(2 * n u - r - R) / (R - r)| < 1 := (sq_lt_one_iff_abs_lt_one _).1 hu
    rw [abs_div, abs_of_pos hdR, div_lt_one hdR, abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun hneg => ?_, fun hpos2 => ?_⟩
  · have hlt : L 0 * L s < 1 := by nlinarith
    have hL1 : L s ^ 2 < 1 := by rw [hsq]; nlinarith
    refine ⟨⟨hmemIoo s hL1, hps⟩, ?_⟩
    have hev : (fun u => slitNorm c α r R (γ u)) =ᶠ[𝓝 s]
        fun u => (1 - L u ^ 2)⁻¹ - 1 + P u ^ 2 := by
      filter_upwards [(hLev.self_of_nhds.continuousAt.pow 2).eventually
        (eventually_lt_nhds hL1), hpev] with u hu hu'
      exact slitNorm_eq ⟨hmemIoo u hu, hu'⟩
    have h1 : 0 < 1 - L s ^ 2 := sub_pos.2 hL1
    have hder : HasDerivAt (fun u => (1 - L u ^ 2)⁻¹ - 1 + P u ^ 2)
        (D s / (1 - L s ^ 2) ^ 2) s := by
      have hLd := (hLev.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      have hPd := (hPev.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      refine (((((hLd.fun_pow 2).const_sub 1).fun_inv h1.ne').sub_const 1).fun_add
        (hPd.fun_pow 2)).congr_deriv ?_
      simp only [D, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
      field_simp
    rw [hev.deriv_eq, hder.deriv, mul_div_assoc']
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    by_contra hcon
    nlinarith [mul_nonneg (not_lt.1 hcon) hDs.le, mul_neg_of_neg_of_pos hneg
      (mul_self_pos.2 (show D s ≠ 0 from fun e => by simp [e] at hDs))]
  · have hgt : 1 < L 0 * L s := by nlinarith
    have hL1 : ¬n s ∈ Icc r R := fun h => by
      have h1 : |(2 * n s - r - R) / (R - r)| ≤ 1 := by
        rw [abs_div, abs_of_pos hdR, div_le_one hdR, abs_le]
        constructor <;> linarith [h.1, h.2]
      have h2 : L s ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 h1
      nlinarith
    rintro (h | h)
    exacts [hL1 (Ioo_subset_Icc_self h.1), hL1 h.1]

/-- The derivative of the squared norm at the slit, near it, points away from the ring. -/
theorem eventually_stub_slit (hr : 0 < r) {γ : ℝ → Plane}
    (hγ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) (hp : dist (γ 0) c ∈ Ioo r R)
    (hzero : dist (γ 0) c + slitFrame c α (γ 0) 0 = 0)
    (hne : deriv (fun s => slitFrame c α (γ s) 1) 0 ≠ 0) :
    ∀ᶠ s in 𝓝[≠] 0,
      γ s ∈ slitSet c α r R ∧ s * deriv (fun s => slitNorm c α r R (γ s)) s < 0 := by
  have hne0 : γ 0 ≠ c := fun e => by
    rw [e, dist_self] at hp
    linarith [hp.1]
  set n := fun s => dist (γ s) c
  set L := fun s => slitLevel r R (n s)
  set a := fun s => slitFrame c α (γ s) 0
  set b := fun s => slitFrame c α (γ s) 1
  set m := fun s => n s - a s
  have hγc : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  have hn : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ n s := by
    filter_upwards [hγ, hγc.eventually_ne hne0] with s hs hsc
    exact hs.dist ℝ contDiffAt_const hsc
  have hin : ∀ᶠ s in 𝓝 0, n s ∈ Ioo r R :=
    hn.self_of_nhds.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  have hL : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ L s := by
    filter_upwards [hn] with s hs
    exact (((contDiffAt_const.mul hs).sub contDiffAt_const).sub contDiffAt_const).div_const _
  have hb : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ b s := by
    filter_upwards [hγ] with s hs
    exact (contDiff_slitFrame 1).contDiffAt.comp s hs
  have hm : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s := by
    filter_upwards [hγ, hn] with s hs hs'
    exact hs'.sub ((contDiff_slitFrame 0).contDiffAt.comp s hs)
  have hb0 : b 0 = 0 := by
    have h1 := sq_slitFrame (c := c) (α := α) (γ 0)
    rw [show slitFrame c α (γ 0) 0 = -dist (γ 0) c by linarith] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : b 0 ^ 2 = 0)
  have hm0 : 0 < m 0 := by
    show 0 < dist (γ 0) c - slitFrame c α (γ 0) 0
    linarith [hp.1]
  set E := fun s => 2 * L s * deriv L s / (1 - L s ^ 2) ^ 2 * b s ^ 3 +
    2 * m s * (deriv m s * b s - m s * deriv b s)
  have hEc : ContinuousAt E 0 := by
    have hLc := hL.self_of_nhds.continuousAt
    refine (((continuousAt_const.mul hLc).mul (continuousAt_deriv_of_smooth hL.self_of_nhds)).div
      ((continuousAt_const.sub (hLc.pow 2)).pow 2) ?_).mul (hb.self_of_nhds.continuousAt.pow 3)
      |>.add ((continuousAt_const.mul hm.self_of_nhds.continuousAt).mul
        (((continuousAt_deriv_of_smooth hm.self_of_nhds).mul hb.self_of_nhds.continuousAt).sub
          (hm.self_of_nhds.continuousAt.mul (continuousAt_deriv_of_smooth hb.self_of_nhds))))
    exact pow_ne_zero _ (sub_pos.2 (slitLevel_sq_lt_one hp)).ne'
  have hE : ∀ᶠ s in 𝓝 0, E s * deriv b 0 < 0 := by
    refine (hEc.mul continuousAt_const).eventually (eventually_lt_nhds ?_)
    show (2 * L 0 * deriv L 0 / (1 - L 0 ^ 2) ^ 2 * b 0 ^ 3 +
      2 * m 0 * (deriv m 0 * b 0 - m 0 * deriv b 0)) * deriv b 0 < 0
    rw [hb0]
    nlinarith [mul_pos (mul_pos hm0 hm0) (mul_self_pos.2 hne)]
  have hsign := eventually_sign_of_hasDerivAt
    (hb.self_of_nhds.differentiableAt (by simp)).hasDerivAt hne
  filter_upwards [hsign, hE.filter_mono nhdsWithin_le_nhds, hin.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds hin.eventually_nhds, nhdsWithin_le_nhds hL.eventually_nhds,
    nhdsWithin_le_nhds hb.eventually_nhds, nhdsWithin_le_nhds hm.eventually_nhds]
    with s hs hEs hns hinev hLev hbev hmev
  rw [hb0, sub_zero] at hs
  have hbs : b s ≠ 0 := fun e => by simp [e] at hs
  refine ⟨⟨hns, (slit_half_eq hbs).1⟩, ?_⟩
  have hev : (fun u => slitNorm c α r R (γ u)) =ᶠ[𝓝 s]
      fun u => (1 - L u ^ 2)⁻¹ - 1 + (m u / b u) ^ 2 := by
    filter_upwards [hinev, hbev.self_of_nhds.continuousAt.eventually_ne hbs] with u hu hu'
    obtain ⟨h1, h2⟩ := slit_half_eq hu'
    rw [slitNorm_eq ⟨hu, h1⟩, h2]
  have h1 : 0 < 1 - L s ^ 2 := sub_pos.2 (slitLevel_sq_lt_one hns)
  have hder : HasDerivAt (fun u => (1 - L u ^ 2)⁻¹ - 1 + (m u / b u) ^ 2) (E s / b s ^ 3) s := by
    have hLd := (hLev.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hbd := (hbev.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hmd := (hmev.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    refine (((((hLd.fun_pow 2).const_sub 1).fun_inv h1.ne').sub_const 1).fun_add
      ((hmd.fun_div hbd hbs).fun_pow 2)).congr_deriv ?_
    simp only [E, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    field_simp
  rw [hev.deriv_eq, hder.deriv, show s * (E s / b s ^ 3) =
    E s * deriv b 0 * (s * deriv b 0 * b s) / (deriv b 0 ^ 2 * b s ^ 4) by field_simp]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hEs hs)
    (mul_pos (by positivity) (by positivity))

/-- **A crossing in the ring.**  On a short interval the curve is injective and on each side of
its point it stays outside, or inside with the squared norm growing towards the point; at a circle
one side is inside. -/
theorem IsSlitCrossing.exists_stub (hr : 0 < r) (hrR : r < R) {G : Set Plane} {p : Plane}
    (h : IsSlitCrossing G c α r R p) :
    ∃ (γ : ℝ → Plane) (η₀ : ℝ), 0 < η₀ ∧ γ 0 = p ∧
      (∀ s ∈ Icc (-η₀) η₀, ContDiffAt ℝ ∞ γ s) ∧ InjOn γ (Icc (-η₀) η₀) ∧
      (∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p, z ∈ G ↔ ∃ s, |s| < η ∧ γ s = z) ∧
      (∀ σ ∈ ({1, -1} : Set ℝ),
        (∀ t ∈ Ioc 0 η₀, γ (σ * t) ∉ slitSet c α r R ∪ slitBoundary c α r R) ∨
        ∀ t ∈ Ioc 0 η₀, γ (σ * t) ∈ slitSet c α r R ∧
          deriv (fun u => slitNorm c α r R (γ (σ * u))) t < 0) ∧
      ∃ σ ∈ ({1, -1} : Set ℝ), ∀ t ∈ Ioc 0 η₀, γ (σ * t) ∈ slitSet c α r R := by
  obtain ⟨γ, rfl, hγ, ⟨η₁, hη₁, hloc⟩, hcase⟩ := h
  -- a sign, and the sides
  obtain ⟨d, hside, hinj⟩ : ∃ d : ℝ, (∀ᶠ s in 𝓝[≠] 0,
      (d * s ≤ 0 → γ s ∈ slitSet c α r R ∧ s * deriv (fun s => slitNorm c α r R (γ s)) s < 0) ∧
      (0 < d * s → γ s ∉ slitSet c α r R ∪ slitBoundary c α r R)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), InjOn γ (Icc (-η) η) := by
    rcases hcase with ⟨hp, hpos, hne⟩ | ⟨hp, hzero, hne⟩
    · obtain ⟨d, hd, hev⟩ := eventually_stub_sphere hr hrR hγ hp hpos hne
      refine ⟨d, ?_, ?_⟩
      · filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
        exact ⟨fun h => hs.1 (lt_of_le_of_ne h (mul_ne_zero hd hs0)), hs.2⟩
      · have hne0 : γ 0 ≠ c := fun e => by
          rcases hp with h | h <;> rw [e, dist_self] at h <;> linarith
        have hn : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (fun s => dist (γ s) c) s := by
          filter_upwards [hγ, hγ.self_of_nhds.continuousAt.eventually_ne hne0] with s hs hsc
          exact hs.dist ℝ contDiffAt_const hsc
        filter_upwards [eventually_injOn_of_deriv_ne hn hne] with η hη
        exact fun a ha b hb hab => hη ha hb (by simp only [hab])
    · refine ⟨0, ?_, ?_⟩
      · filter_upwards [eventually_stub_slit hr hγ hp hzero hne] with s hs
        exact ⟨fun _ => hs, fun h => absurd h (by simp)⟩
      · have hb : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (fun s => slitFrame c α (γ s) 1) s := by
          filter_upwards [hγ] with s hs
          exact (contDiff_slitFrame 1).contDiffAt.comp s hs
        filter_upwards [eventually_injOn_of_deriv_ne hb hne] with η hη
        exact fun a ha b hb' hab => hη ha hb' (by simp only [hab])
  rw [eventually_nhdsWithin_iff] at hside
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 (hγ.and hside)
  obtain ⟨u, hu, husub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hinj
  set η₀ := min (min η₁ e) u / 2
  have hu' : (0 : ℝ) < u := hu
  have hη₀ : 0 < η₀ := by positivity
  have hlt : η₀ < η₁ ∧ η₀ < e ∧ η₀ < u := by
    have := min_le_left (min η₁ e) u
    have := min_le_right (min η₁ e) u
    have := min_le_left η₁ e
    have := min_le_right η₁ e
    refine ⟨?_, ?_, ?_⟩ <;> simp only [η₀] <;> linarith
  have hdist : ∀ s ∈ Icc (-η₀) η₀, dist s 0 < e := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hlt.2.1]
  have hσ : ∀ σ ∈ ({1, -1} : Set ℝ), σ * σ = 1 ∧
      ∀ t ∈ Ioc 0 η₀, σ * t ∈ Icc (-η₀) η₀ ∧ σ * t ≠ 0 := by
    rintro σ (rfl | rfl) <;> refine ⟨by norm_num, fun t ht => ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
      linarith [ht.1, ht.2]
  have hinside : ∀ σ ∈ ({1, -1} : Set ℝ), d * σ ≤ 0 → ∀ t ∈ Ioc 0 η₀,
      γ (σ * t) ∈ slitSet c α r R ∧
        deriv (fun u => slitNorm c α r R (γ (σ * u))) t < 0 := by
    intro σ hσm hdσ t ht
    obtain ⟨hst, hst0⟩ := (hσ σ hσm).2 t ht
    obtain ⟨h1, h2⟩ := ((hesub (hdist _ hst)).2 hst0).1 (by
      rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hdσ ht.1.le)
    refine ⟨h1, ?_⟩
    rw [deriv_comp_mul_left σ (fun u => slitNorm c α r R (γ u)) t, smul_eq_mul]
    nlinarith [ht.1]
  refine ⟨γ, η₀, hη₀, rfl, fun s hs => (hesub (hdist s hs)).1, husub ⟨hη₀, hlt.2.2⟩,
    fun η hη => hloc η ⟨hη.1, hη.2.trans hlt.1⟩, fun σ hσm => ?_, ?_⟩
  · rcases le_or_gt (d * σ) 0 with hdσ | hdσ
    · exact Or.inr (hinside σ hσm hdσ)
    · refine Or.inl fun t ht => ?_
      obtain ⟨hst, hst0⟩ := (hσ σ hσm).2 t ht
      exact ((hesub (hdist _ hst)).2 hst0).2 (by rw [← mul_assoc]; exact mul_pos hdσ ht.1)
  · rcases le_total d 0 with hd | hd
    · exact ⟨1, Or.inl rfl, fun t ht => (hinside 1 (Or.inl rfl) (by linarith) t ht).1⟩
    · exact ⟨-1, Or.inr rfl, fun t ht => (hinside (-1) (Or.inr rfl) (by linarith) t ht).1⟩

end DefectTQFT.Net

end
