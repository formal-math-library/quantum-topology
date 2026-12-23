/-
The three Lagrangians of the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.ModelTangents

/-!
# The three Lagrangians of the model

The model around the standard tube contains three closed Lagrangian submanifolds.

## Main definition

* `BareCurves.modelInverse`: the inverse of the embedding.

## Main results

* `BareCurves.mem_range_modelBrane`: the equations of the three Lagrangians.
* `BareCurves.isLagrangianEmbedding_modelBrane`: they are closed and Lagrangian.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The inverse of the embedding `modelBrane` of the three Lagrangians. -/
def modelInverse (z : Fin 3 → ℂ) : R3 :=
  let u (t : ℝ) : ℝ := univUnitBall t
  if 1 < (z 1).re * (z 2).im - (z 2).re * (z 1).im then
    let r := 3 + u (-((z 1).re * (z 1).im + (z 2).re * (z 2).im) / 2)
    !₂[r * (z 1).re, r * (z 2).re, Real.log (z 0).re]
  else if ‖z 0‖ < 3 / 2 then
    !₂[(3 + u (z 2).re) / 8 * (z 0).re, -((3 + u (z 2).re) / 8 * (z 0).im), (z 1).re]
  else
    !₂[(3 + u (-(z 2).im)) / 4 * (z 0).re, (3 + u (-(z 2).im)) / 4 * (z 0).im, -(z 1).im]

theorem div_sqrt_sub_eq (x : ℝ) : x / √(1 - x ^ 2) = univUnitBall.symm x := by
  simp [univUnitBall_symm_apply, div_eq_inv_mul]

/-- The three formulas for the embedding. -/
theorem modelBrane_eq (m : thickening modelRegion) :
    let w := shadow m.1
    let r (t : ℝ) : ℝ := univUnitBall.symm t
    (‖w‖ ∈ Ioo (1 / 4) (1 / 2) ∧
      (modelBrane m).1 = ![conj w / ‖w‖, m.1 2, r (8 * ‖w‖ - 3)]) ∨
    (‖w‖ ∈ Ioo 1 2 ∧ (modelBrane m).1 =
      ![2 * w / ‖w‖, -Complex.I * m.1 2, -Complex.I * r (2 * ‖w‖ - 3)]) ∨
    (‖w‖ ∈ Ioo 4 8 ∧ (modelBrane m).1 = ![(Real.exp (m.1 2) : ℂ),
      ⟨2 * w.re / ‖w‖, -(r (‖w‖ / 2 - 3) * w.re + w.im) / ‖w‖⟩,
      ⟨2 * w.im / ‖w‖, (w.re - r (‖w‖ / 2 - 3) * w.im) / ‖w‖⟩]) := by
  have h : shadow m.1 ∈ modelRegion := interior_subset m.2
  simp only [← div_sqrt_sub_eq]
  rcases h with (h | h) | h
  · refine .inl ⟨h, (if_pos (h.2.trans (by norm_num))).trans ?_⟩
    simp
  · refine .inr (.inl ⟨h, (if_neg (by linarith [h.1])).trans
      ((if_pos (h.2.trans (by norm_num))).trans ?_)⟩)
    simp [mul_div_assoc]
  · refine .inr (.inr ⟨h, (if_neg (by linarith [h.1])).trans
      ((if_neg (by linarith [h.1])).trans ?_)⟩)
    ext k
    fin_cases k
    · rfl
    · apply Complex.ext <;> simp <;> ring
    · apply Complex.ext <;> simp <;> ring

theorem modelInverse_modelBrane (m : thickening modelRegion) : modelInverse (modelBrane m) = m := by
  have hb {x : ℝ} (hx : -1 < x) (hx' : x < 1) : univUnitBall (univUnitBall.symm x) = x :=
    univUnitBall.right_inv (mem_ball_zero_iff.2 (abs_lt.2 ⟨hx, hx'⟩))
  have hr : (shadow m.1).re = m.1 0 := rfl
  have hi : (shadow m.1).im = m.1 1 := rfl
  rcases modelBrane_eq m with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1⟩ <;>
    have h0 : 0 < ‖shadow m.1‖ := by linarith [h.1]
  · rw [modelInverse, if_neg (by rw [h1]; simp), if_pos (by rw [h1]; simp [h0.ne']; norm_num), h1]
    ext k
    fin_cases k
    · simpa [hr, hb (x := 8 * ‖shadow m.1‖ - 3) (by linarith [h.1]) (by linarith [h.2])] using
        mul_div_cancel₀ _ h0.ne'
    · simpa [hi, neg_div, hb (x := 8 * ‖shadow m.1‖ - 3) (by linarith [h.1]) (by linarith [h.2])]
        using mul_div_cancel₀ _ h0.ne'
    · simp
  · rw [modelInverse, if_neg (by rw [h1]; simp), if_neg (by rw [h1]; simp [h0.ne']; norm_num), h1]
    have h2 (x : ℝ) : 2 * ‖shadow m.1‖ / 4 * (2 * x / ‖shadow m.1‖) = x := by
      field_simp
      norm_num
    ext k
    fin_cases k
    · simpa [hr, hb (x := 2 * ‖shadow m.1‖ - 3) (by linarith [h.1]) (by linarith [h.2])] using h2 _
    · simpa [hi, hb (x := 2 * ‖shadow m.1‖ - 3) (by linarith [h.1]) (by linarith [h.2])] using h2 _
    · simp
  · obtain ⟨-, -, -, h2⟩ := (modelBrane_apply m).2.2 (by linarith [h.1])
    have h3 : -(((modelBrane m).1 1).re * ((modelBrane m).1 1).im +
        ((modelBrane m).1 2).re * ((modelBrane m).1 2).im) / 2 =
          univUnitBall.symm (‖shadow m.1‖ / 2 - 3) := by
      have h4 := Complex.sq_norm (shadow m.1)
      rw [Complex.normSq_apply] at h4
      rw [h1]
      dsimp only
      generalize univUnitBall.symm (‖shadow m.1‖ / 2 - 3) = s
      simp
      field_simp
      linear_combination -s * h4
    have h4 (x : ℝ) : ‖shadow m.1‖ / 2 * (2 * x / ‖shadow m.1‖) = x := by
      field_simp
    rw [modelInverse]
    refine (if_pos (lt_of_lt_of_eq (by norm_num) h2.symm)).trans ?_
    simp only [h3, hb (x := ‖shadow m.1‖ / 2 - 3) (by linarith [h.1]) (by linarith [h.2]),
      add_sub_cancel]
    rw [h1]
    ext k
    fin_cases k
    exacts [h4 _, h4 _, Real.log_exp _]

theorem isOpen_modelRegion : IsOpen modelRegion :=
  ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo).preimage continuous_norm

/-- **The three Lagrangians.** -/
theorem mem_range_modelBrane {z : modelSpace} : z ∈ range modelBrane ↔
    (‖z.1 0‖ = 1 ∧ (z.1 1).im = 0 ∧ (z.1 2).im = 0) ∨
      (‖z.1 0‖ = 2 ∧ (z.1 1).re = 0 ∧ (z.1 2).re = 0) ∨
        ((z.1 0).im = 0 ∧ 0 < (z.1 0).re ∧ IsOnMeridian 2 1 ![z.1 1, z.1 2]) := by
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨h1, h2, h3⟩ := modelBrane_apply m
    rcases (interior_subset m.2 : shadow m.1 ∈ modelRegion) with (h | h) | h
    exacts [.inl (h1 (by linarith [h.2])), .inr (.inl (h2 ⟨by linarith [h.1], by linarith [h.2]⟩)),
      .inr (.inr (h3 (by linarith [h.1])))]
  · have hu (x : ℝ) : -1 < univUnitBall x ∧ univUnitBall x < 1 :=
      abs_lt.1 (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ x)))
    have hb (x : ℝ) : univUnitBall.symm (univUnitBall x) = x := univUnitBall.left_inv (mem_univ x)
    have h (p : R3) (hp : shadow p ∈ modelRegion) : ∃ m : thickening modelRegion, m.1 = p :=
      ⟨⟨p, isOpen_modelRegion.interior_eq.symm.subset hp⟩, rfl⟩
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · obtain ⟨h4, h5⟩ := hu (z.1 2).re
      set q := (3 + univUnitBall (z.1 2).re) / 8 with hq
      have h6 : shadow !₂[q * (z.1 0).re, -(q * (z.1 0).im), (z.1 1).re] = q * conj (z.1 0) := by
        apply Complex.ext <;> simp [shadow]
      have h7 : ‖shadow !₂[q * (z.1 0).re, -(q * (z.1 0).im), (z.1 1).re]‖ = q := by
        rw [h6, norm_mul, RCLike.norm_conj, h1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      obtain ⟨m, hm⟩ := h _ (.inl (.inl (by rw [h7]; constructor <;> linarith)))
      refine ⟨m, Subtype.ext ?_⟩
      rcases modelBrane_eq m with ⟨h8, h9⟩ | ⟨h8, h9⟩ | ⟨h8, h9⟩
      · rw [h9, hm, h7, h6]
        have h10 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        ext k
        fin_cases k
        · simp [h10]
        · exact Complex.ext rfl h2.symm
        · refine Complex.ext ?_ h3.symm
          simp
          rw [hq, mul_div_cancel₀ _ (by norm_num), add_sub_cancel_left, hb]
      · rw [hm, h7] at h8
        linarith [h8.1]
      · rw [hm, h7] at h8
        linarith [h8.1]
    · obtain ⟨h4, h5⟩ := hu (-(z.1 2).im)
      set q := (3 + univUnitBall (-(z.1 2).im)) / 4 with hq
      have h6 : shadow !₂[q * (z.1 0).re, q * (z.1 0).im, -(z.1 1).im] = q * z.1 0 := by
        apply Complex.ext <;> simp [shadow]
      have h7 : ‖shadow !₂[q * (z.1 0).re, q * (z.1 0).im, -(z.1 1).im]‖ = 2 * q := by
        rw [h6, norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_comm]
      obtain ⟨m, hm⟩ := h _ (.inl (.inr (by rw [h7]; constructor <;> linarith)))
      refine ⟨m, Subtype.ext ?_⟩
      rcases modelBrane_eq m with ⟨h8, h9⟩ | ⟨h8, h9⟩ | ⟨h8, h9⟩
      · rw [hm, h7] at h8
        linarith [h8.2]
      · rw [h9, hm, h7, h6]
        have h10 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        ext k
        fin_cases k
        · simp
          field_simp
        · apply Complex.ext <;> simp [h2]
        · have h11 : 2 * (2 * q) - 3 = univUnitBall (-(z.1 2).im) := by
            rw [hq]
            ring
          apply Complex.ext <;> simp [h3, h11, hb]
      · rw [hm, h7] at h8
        linarith [h8.1]
    · obtain ⟨h5, h6⟩ := hu (-((z.1 1).re * (z.1 1).im + (z.1 2).re * (z.1 2).im) / 2)
      set s := -((z.1 1).re * (z.1 1).im + (z.1 2).re * (z.1 2).im) / 2 with hs
      set q := 3 + univUnitBall s with hq
      replace h3 : (z.1 1).re ^ 2 + (z.1 2).re ^ 2 = 2 ^ 2 := h3
      replace h4 : (z.1 1).re * (z.1 2).im - (z.1 2).re * (z.1 1).im = 2 * 1 := h4
      have h7 : ‖shadow !₂[q * (z.1 1).re, q * (z.1 2).re, Real.log (z.1 0).re]‖ = 2 * q := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm, Complex.normSq_apply]
        simp [shadow]
        linear_combination q ^ 2 * h3
      obtain ⟨m, hm⟩ := h _ (.inr (by rw [h7]; constructor <;> linarith))
      refine ⟨m, Subtype.ext ?_⟩
      rcases modelBrane_eq m with ⟨h8, h9⟩ | ⟨h8, h9⟩ | ⟨h8, h9⟩
      · rw [hm, h7] at h8
        linarith [h8.2]
      · rw [hm, h7] at h8
        linarith [h8.2]
      · have h10 : q ≠ 0 := by linarith
        have h11 : 2 * q / 2 - 3 = univUnitBall s := by
          rw [hq]
          ring
        rw [h9, hm, h7, h11]
        simp only [hb]
        ext k
        fin_cases k
        · exact Complex.ext (Real.exp_log h2) h1.symm
        · apply Complex.ext <;> simp [shadow] <;> field_simp
          linear_combination -(z.1 1).re * hs + (z.1 1).im / 2 * h3 + (z.1 2).re / 2 * h4
        · apply Complex.ext <;> simp [shadow] <;> field_simp
          linear_combination -(z.1 2).re * hs + (z.1 2).im / 2 * h3 - (z.1 1).re / 2 * h4

theorem contDiffAt_modelInverse {z : modelSpace} (hz : z ∈ range modelBrane) :
    ContDiffAt ℝ ∞ modelInverse z := by
  have hr (k) : ContDiff ℝ ∞ fun z : Fin 3 → ℂ => (z k).re :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have hi (k) : ContDiff ℝ ∞ fun z : Fin 3 → ℂ => (z k).im :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have hu {f : (Fin 3 → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun z => 3 + univUnitBall (f z) :=
    contDiff_const.add (contDiff_univUnitBall.comp hf)
  have hn : Continuous fun z : Fin 3 → ℂ => ‖z 0‖ := (continuous_apply 0).norm
  have hc : Continuous fun z : Fin 3 → ℂ => (z 1).re * (z 2).im - (z 2).re * (z 1).im :=
    (((hr 1).mul (hi 2)).sub ((hr 2).mul (hi 1))).continuous
  rcases mem_range_modelBrane.1 hz with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨-, h0, -, h1⟩
  · have h3 := (hc.continuousAt (x := z.1)).eventually_lt continuousAt_const
      (by rw [h1, h2]; norm_num : _ < (1 : ℝ))
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun k => ?_)
      ((h3.and (hn.continuousAt.eventually_lt continuousAt_const (h0.trans_lt (by norm_num)))).mono
        fun y hy => (if_neg hy.1.not_gt).trans (if_pos hy.2))
    fin_cases k
    · exact (((hu (hr 2)).div_const 8).mul (hr 0)).contDiffAt
    · exact (((hu (hr 2)).div_const 8).mul (hi 0)).neg.contDiffAt
    · exact (hr 1).contDiffAt
  · have h3 := (hc.continuousAt (x := z.1)).eventually_lt continuousAt_const
      (by rw [h1, h2]; norm_num : _ < (1 : ℝ))
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun k => ?_)
      ((h3.and (continuousAt_const.eventually_lt hn.continuousAt
        (by rw [h0]; norm_num : (3 / 2 : ℝ) < ‖z.1 0‖))).mono
        fun y hy => (if_neg hy.1.not_gt).trans (if_neg hy.2.not_gt))
    fin_cases k
    · exact (((hu (hi 2).neg).div_const 4).mul (hr 0)).contDiffAt
    · exact (((hu (hi 2).neg).div_const 4).mul (hi 0)).contDiffAt
    · exact (hi 1).neg.contDiffAt
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun k => ?_)
      ((continuousAt_const.eventually_lt (hc.continuousAt (x := z.1))
        (lt_of_lt_of_eq (by norm_num) h1.symm : (1 : ℝ) < _)).mono fun y hy => if_pos hy)
    have h2 := hu ((((hr 1).mul (hi 1)).add ((hr 2).mul (hi 2))).neg.div_const 2)
    fin_cases k
    · exact (h2.mul (hr 1)).contDiffAt
    · exact (h2.mul (hr 2)).contDiffAt
    · exact (hr 0).contDiffAt.log h0.ne'

theorem contMDiff_modelBrane : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ modelBrane := by
  refine contMDiff_opens_iff.2 fun m => ?_
  have hs : ContDiff ℝ ∞ shadow := Complex.equivRealProdCLM.symm.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun p : R3 => (p 0, p 1))
  have hc : Continuous fun m : thickening modelRegion => ‖shadow m.1‖ :=
    (hs.continuous.comp continuous_subtype_val).norm
  have hr {g : R3 → ℝ} (hg : ContDiffAt ℝ ∞ g m.1) :
      ContDiffAt ℝ ∞ (fun p => (g p : ℂ)) m.1 := Complex.ofRealCLM.contDiff.contDiffAt.comp m.1 hg
  have hb {g : R3 → ℝ} (hg : ContDiffAt ℝ ∞ g m.1) (h : -1 < g m.1) (h' : g m.1 < 1) :
      ContDiffAt ℝ ∞ (fun p => univUnitBall.symm (g p)) m.1 :=
    (contDiffOn_univUnitBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (abs_lt.2 ⟨h, h'⟩)))).comp m.1 hg
  have h (g : R3 → Fin 3 → ℂ) {a b : ℝ} (hm : ‖shadow m.1‖ ∈ Ioo a b)
      (h : ∀ m : thickening modelRegion, ‖shadow m.1‖ ∈ Ioo a b → (modelBrane m).1 = g m)
      (hg : ∀ k, ContDiffAt ℝ ∞ (fun p => g p k) m.1) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun m => (modelBrane m).1) m :=
    (ContMDiffAt.comp m (contDiffAt_pi.2 hg).contMDiffAt
      (contMDiff_subtype_val m)).congr_of_eventuallyEq
        ((hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hm)).mono h)
  have h2 : ContDiffAt ℝ ∞ (fun p : R3 => p 2) m.1 := by fun_prop
  rcases modelBrane_eq m with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
    have hn := hs.contDiffAt.norm ℝ (norm_pos_iff.1 (show 0 < ‖shadow m.1‖ by linarith [h0.1]))
  · refine h (fun p => ![conj (shadow p) / ‖shadow p‖, p 2,
      (univUnitBall.symm (8 * ‖shadow p‖ - 3) : ℝ)]) h0 (fun m hm => ?_) fun k => ?_
    · rcases modelBrane_eq m with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [h2, by linarith [h1.1, hm.2], by linarith [h1.1, hm.2]]
    · fin_cases k
      · exact (Complex.conjCLE.contDiff.contDiffAt.comp m.1 hs.contDiffAt).mul
          ((hr hn).inv (Complex.ofReal_ne_zero.2 (by linarith [h0.1])))
      · exact hr h2
      · exact hr (hb ((contDiffAt_const.mul hn).sub contDiffAt_const) (by linarith [h0.1])
          (by linarith [h0.2]))
  · refine h (fun p => ![2 * shadow p / ‖shadow p‖, -Complex.I * p 2,
      -Complex.I * (univUnitBall.symm (2 * ‖shadow p‖ - 3) : ℝ)]) h0 (fun m hm => ?_) fun k => ?_
    · rcases modelBrane_eq m with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
      exacts [by linarith [h1.2, hm.1], h2, by linarith [h1.1, hm.2]]
    · fin_cases k
      · exact (contDiffAt_const.mul hs.contDiffAt).mul
          ((hr hn).inv (Complex.ofReal_ne_zero.2 (by linarith [h0.1])))
      · exact contDiffAt_const.mul (hr h2)
      · exact contDiffAt_const.mul (hr (hb ((contDiffAt_const.mul hn).sub contDiffAt_const)
          (by linarith [h0.1]) (by linarith [h0.2])))
  · have hre := Complex.reCLM.contDiff.contDiffAt.comp m.1 hs.contDiffAt
    have him := Complex.imCLM.contDiff.contDiffAt.comp m.1 hs.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun p => univUnitBall.symm (‖shadow p‖ / 2 - 3)) m.1 :=
      hb ((hn.div_const 2).sub contDiffAt_const) (by linarith [h0.1]) (by linarith [h0.2])
    have h4 {f g : R3 → ℝ} (hf : ContDiffAt ℝ ∞ f m.1) (hg : ContDiffAt ℝ ∞ g m.1) :
        ContDiffAt ℝ ∞ (fun p => (⟨f p, g p⟩ : ℂ)) m.1 :=
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp m.1 (hf.prodMk hg)
    have h5 : ‖shadow m.1‖ ≠ 0 := by linarith [h0.1]
    refine h (fun p => ![(Real.exp (p 2) : ℂ), ⟨2 * (shadow p).re / ‖shadow p‖,
      -(univUnitBall.symm (‖shadow p‖ / 2 - 3) * (shadow p).re + (shadow p).im) / ‖shadow p‖⟩,
      ⟨2 * (shadow p).im / ‖shadow p‖, ((shadow p).re -
        univUnitBall.symm (‖shadow p‖ / 2 - 3) * (shadow p).im) / ‖shadow p‖⟩]) h0
      (fun m hm => ?_) fun k => ?_
    · rcases modelBrane_eq m with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
      exacts [by linarith [h1.2, hm.1], by linarith [h1.2, hm.1], h2]
    · fin_cases k
      · exact hr h2.exp
      · exact h4 ((contDiffAt_const.mul hre).div hn h5) (((h3.mul hre).add him).neg.div hn h5)
      · exact h4 ((contDiffAt_const.mul him).div hn h5) ((hre.sub (h3.mul him)).div hn h5)

/-- The vectors tangent to the third Lagrangian. -/
private theorem exists_eq_of_isOnMeridian {z w : Fin 3 → ℂ} (h : IsOnMeridian 2 1 ![z 1, z 2])
    (h1 : (z 1).re * (w 1).re + (z 2).re * (w 2).re = 0)
    (h2 : (z 1).re * (w 2).im - (z 2).re * (w 1).im + (w 1).re * (z 2).im - (w 2).re * (z 1).im =
      0) :
    let c := ((z 1).re * (z 1).im + (z 2).re * (z 2).im) / 4
    ∃ a b : ℝ, w 1 = ⟨-(a * (z 2).re), b * (z 1).re - a * c * (z 2).re⟩ ∧
      w 2 = ⟨a * (z 1).re, b * (z 2).re + a * c * (z 1).re⟩ := by
  have h3 := h.1
  simp at h3
  have h4 : (w 1).re = -(((z 1).re * (w 2).re - (z 2).re * (w 1).re) / 4 * (z 2).re) := by
    linear_combination (z 1).re / 4 * h1 - (w 1).re / 4 * h3
  have h5 : (w 2).re = ((z 1).re * (w 2).re - (z 2).re * (w 1).re) / 4 * (z 1).re := by
    linear_combination (z 2).re / 4 * h1 - (w 2).re / 4 * h3
  refine ⟨((z 1).re * (w 2).re - (z 2).re * (w 1).re) / 4,
    ((z 1).re * (w 1).im + (z 2).re * (w 2).im) / 4, Complex.ext h4 ?_, Complex.ext h5 ?_⟩
  · linear_combination -(w 1).im / 4 * h3 - (z 2).re / 4 * h2 + (z 2).re * (z 2).im / 4 * h4 -
      (z 2).re * (z 1).im / 4 * h5
  · linear_combination -(w 2).im / 4 * h3 + (z 1).re / 4 * h2 - (z 1).re * (z 2).im / 4 * h4 +
      (z 1).re * (z 1).im / 4 * h5

/-- The tangent spaces of the three Lagrangians. -/
theorem forall_mfderiv_modelBrane (m : thickening modelRegion) :
    let z := (modelBrane m).1
    let D : R3 →L[ℝ] Fin 3 → ℂ := mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m
    let c := ((z 1).re * (z 1).im + (z 2).re * (z 2).im) / 4
    (c = 0 ∧ (∀ v, (conj (z 0) * D v 0).re = 0) ∧
        ((∀ v, (D v 1).im = 0 ∧ (D v 2).im = 0) ∨ ∀ v, (D v 1).re = 0 ∧ (D v 2).re = 0)) ∨
      (z 0).im = 0 ∧ ∀ v, (D v 0).im = 0 ∧ ∃ a b : ℝ,
        D v 1 = ⟨-(a * (z 2).re), b * (z 1).re - a * c * (z 2).re⟩ ∧
          D v 2 = ⟨a * (z 1).re, b * (z 2).re + a * c * (z 1).re⟩ := by
  intro z D c
  have h (v) := mfderiv_modelBrane (m := m) (v := v) rfl
  rcases mem_range_modelBrane.1 (mem_range_self m) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · replace h v := (h v).resolve_right fun h => h.elim (fun h => by linarith [h.1]) fun h => by
      have h4 := h.2.2.1.2
      simp [h2, h3] at h4
    exact .inl ⟨by simp [c, z, h2, h3], fun v => (h v).2.2.2.1, .inl fun v => (h v).2.2.2.2⟩
  · replace h v := ((h v).resolve_left fun h => by linarith [h.1]).resolve_right fun h => by
      have h4 := h.2.2.1.2
      simp [h2, h3] at h4
    exact .inl ⟨by simp [c, z, h2, h3], fun v => (h v).2.2.2.1, .inr fun v => (h v).2.2.2.2⟩
  · have h4 := h3.2
    replace h v := ((h v).resolve_left fun h => by simp [h] at h4).resolve_left
      fun h => by simp [h] at h4
    exact .inr ⟨h1, fun v => ⟨(h v).2.2.2.1, exists_eq_of_isOnMeridian h3 (h v).2.2.2.2.1
      (h v).2.2.2.2.2⟩⟩

/-- The form vanishes on the three Lagrangians. -/
theorem form_mfderiv_modelBrane {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}
    (hσ : IsProductForm c c' σ) (m : thickening modelRegion) (v w : R3) :
    σ.toFun (modelBrane m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m v,
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m w] = 0 := by
  let D : R3 →L[ℝ] Fin 3 → ℂ := mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m
  refine (hσ.2.2 (modelBrane m) (D v) (D w)).trans ?_
  rcases forall_mfderiv_modelBrane m with ⟨-, h, h1⟩ | ⟨-, h⟩
  · have h0 : (conj (D v 0) * D w 0).im = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (Complex.normSq_eq_zero.not.2 (modelBrane m).2)
      have hv := h v
      have hw := h w
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hv hw
      rw [Complex.normSq_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination (((modelBrane m).1 0).re * (D w 0).im -
        ((modelBrane m).1 0).im * (D w 0).re) * hv - (((modelBrane m).1 0).re * (D v 0).im -
          ((modelBrane m).1 0).im * (D v 0).re) * hw
    rw [h0]
    rcases h1 with h1 | h1 <;> simp [D, h1]
  · obtain ⟨h1, a, b, h2, h3⟩ := h v
    obtain ⟨h1', a', b', h2', h3'⟩ := h w
    have h0 : (conj (D v 0) * D w 0).im = 0 := by simp [D, h1, h1']
    rw [h0]
    change _ * (_ / _) + c' * ((conj (D v 1) * D w 1).im + (conj (D v 2) * D w 2).im) = 0
    rw [show D v 1 = _ from h2, show D v 2 = _ from h3, show D w 1 = _ from h2',
      show D w 2 = _ from h3']
    simp [-mul_eq_zero]
    ring

/-- The three Lagrangians are closed, and they are Lagrangian. -/
theorem isLagrangianEmbedding_modelBrane {c c' : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace} (hσ : IsProductForm c c' σ) :
    IsClosed (range modelBrane) ∧ σ.IsLagrangianEmbedding (𝓡 3) modelBrane := by
  refine ⟨?_, isEmbeddedSubmanifold_of_leftInverse contMDiff_modelBrane
    (fun m => contDiffAt_modelInverse (mem_range_self m)) modelInverse_modelBrane, ?_,
      form_mfderiv_modelBrane hσ⟩
  · have hr (k) : Continuous fun z : modelSpace => (z.1 k).re :=
      Complex.continuous_re.comp ((continuous_apply k).comp continuous_subtype_val)
    have hi (k) : Continuous fun z : modelSpace => (z.1 k).im :=
      Complex.continuous_im.comp ((continuous_apply k).comp continuous_subtype_val)
    have h0 : Continuous fun z : modelSpace => ‖z.1 0‖ :=
      ((continuous_apply 0).comp continuous_subtype_val).norm
    have h1 : range modelBrane = {z : modelSpace |
        (‖z.1 0‖ = 1 ∧ (z.1 1).im = 0 ∧ (z.1 2).im = 0) ∨
          (‖z.1 0‖ = 2 ∧ (z.1 1).re = 0 ∧ (z.1 2).re = 0) ∨
            ((z.1 0).im = 0 ∧ 0 ≤ (z.1 0).re ∧ IsOnMeridian 2 1 ![z.1 1, z.1 2])} :=
      Set.ext fun z => mem_range_modelBrane.trans (or_congr_right (or_congr_right
        (and_congr_right fun h => and_congr_left fun _ => ⟨le_of_lt, fun h1 =>
          h1.lt_of_ne fun h2 => z.2 (Complex.ext h2.symm h)⟩)))
    rw [h1]
    exact ((isClosed_eq h0 continuous_const).inter ((isClosed_eq (hi 1) continuous_const).inter
      (isClosed_eq (hi 2) continuous_const))).union (((isClosed_eq h0 continuous_const).inter
        ((isClosed_eq (hr 1) continuous_const).inter (isClosed_eq (hr 2) continuous_const))).union
          ((isClosed_eq (hi 0) continuous_const).inter ((isClosed_le continuous_const (hr 0)).inter
            ((isClosed_eq (((hr 1).pow 2).add ((hr 2).pow 2)) continuous_const).inter
              (isClosed_eq (((hr 1).mul (hi 2)).sub ((hr 2).mul (hi 1))) continuous_const)))))
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]

end BareCurves

end
