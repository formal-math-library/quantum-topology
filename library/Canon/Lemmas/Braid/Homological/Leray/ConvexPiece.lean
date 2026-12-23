import Canon.Lemmas.Braid.Homological.Leray.OrdCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Sheets of the Lawrence–Krammer cover over a product of convex sets

Let `K` and `K'` be convex sets of the plane.  Over the ordered pairs `(x, y)` with `x` in `K`
and `y` in `K'` the cover `Braid.Leray.OrdCover p` is a disjoint union of sheets, and every sheet
is contractible:

* `Braid.Leray.contractibleSpace_sheet`: if both logarithms have continuous branches `F` and `Ω`
  on `K × K'`, a sheet is the graph of a translate of the pair `(F, Ω)`, a copy of the convex set
  of the pairs `(x, y)` in the disc;
* `Braid.Leray.contractibleSpace_sheet_of_closedBall`: if only the logarithm of the product has a
  continuous branch `F`, and `K` and `K'` have a closed disc of the unit disc in common, a sheet
  is the set of the points `(x, y, F (x, y), w)` with `exp w = x - y`; moving `x` and `y` along
  straight lines to the two ends of the diameter of that disc in the direction of `x - y`
  retracts it onto a line.
-/

namespace Braid

namespace Leray

open Complex

variable {n : ℕ} {p : Fin n → ℝ}

/-- The point at the time `s` of the segment from `a` to `b`. -/
private noncomputable def seg (s : unitInterval) (a b : ℂ) : ℂ :=
  (1 - (s : ℝ)) • a + (s : ℝ) • b

/-- Every point of the segment between two points of a convex set lies in the set. -/
private theorem seg_mem {K : Set ℂ} (hK : Convex ℝ K) (s : unitInterval) {a b : ℂ} (ha : a ∈ K)
    (hb : b ∈ K) : seg s a b ∈ K :=
  hK ha hb (by linarith [s.2.2]) s.2.1 (by ring)

/-- Every point of the segment between two points of the closed unit disc lies in the disc. -/
private theorem norm_seg_le (s : unitInterval) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖seg s a b‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (seg_mem (convex_closedBall (0 : ℂ) 1) s
    (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb))

/-- The segment from `a` to `b` starts at `a`. -/
private theorem seg_zero (a b : ℂ) : seg 0 a b = a := by
  simp [seg]

/-- The segment from `a` to `b` ends at `b`. -/
private theorem seg_one (a b : ℂ) : seg 1 a b = b := by
  simp [seg]

/-- The point of a segment depends continuously on the time and on the two ends of the segment. -/
private theorem continuous_seg {T : Type*} [TopologicalSpace T] {s : T → unitInterval}
    {a b : T → ℂ} (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => seg (s t) (a t) (b t) := by
  unfold seg
  have h1 : Continuous fun t => ((s t : unitInterval) : ℝ) := continuous_subtype_val.comp hs
  exact ((continuous_const.sub h1).smul ha).add (h1.smul hb)

/-- **Sheets over two convex sets with branches of both logarithms.** Let `K`, `K'` be convex
sets, each with a point in the closed unit disc, and let `F`, `Ω` be continuous on `K × K'`
with `exp (F (x, y)) = ∏ (x - p j) (y - p j)` and `exp (Ω (x, y)) = x - y`.  Then the points
`(x, y, F (x, y), Ω (x, y))` of the cover with `x` in `K` and `y` in `K'` form a contractible
space. -/
theorem contractibleSpace_sheet {K K' : Set ℂ} (hK : Convex ℝ K) (hK' : Convex ℝ K')
    {x₀ y₀ : ℂ} (hx₀ : x₀ ∈ K) (hy₀ : y₀ ∈ K') (hx₀' : ‖x₀‖ ≤ 1) (hy₀' : ‖y₀‖ ≤ 1)
    {F Ω : ℂ × ℂ → ℂ} (hF : ContinuousOn F (K ×ˢ K')) (hΩ : ContinuousOn Ω (K ×ˢ K'))
    (hF' : ∀ x ∈ K, ∀ y ∈ K', exp (F (x, y)) = ∏ j, ((x - p j) * (y - p j)))
    (hΩ' : ∀ x ∈ K, ∀ y ∈ K', exp (Ω (x, y)) = x - y) :
    ContractibleSpace ↥{z : OrdCover p | z.fst ∈ K ∧ z.snd ∈ K' ∧
      z.logProd = F (z.fst, z.snd) ∧ z.logDiff = Ω (z.fst, z.snd)} := by
  set Z : Set (OrdCover p) := {z : OrdCover p | z.fst ∈ K ∧ z.snd ∈ K' ∧
    z.logProd = F (z.fst, z.snd) ∧ z.logDiff = Ω (z.fst, z.snd)} with hZ
  -- the moving pair of points
  let X : unitInterval × Z → ℂ := fun a => seg a.1 a.2.1.fst x₀
  let Y : unitInterval × Z → ℂ := fun a => seg a.1 a.2.1.snd y₀
  have hXK : ∀ a, X a ∈ K := fun a => seg_mem hK a.1 a.2.2.1 hx₀
  have hYK : ∀ a, Y a ∈ K' := fun a => seg_mem hK' a.1 a.2.2.2.1 hy₀
  have hXc : Continuous X :=
    continuous_seg continuous_fst
      (OrdCover.continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hYc : Continuous Y :=
    continuous_seg continuous_fst
      (OrdCover.continuous_snd.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hXY : Continuous fun a => (X a, Y a) := hXc.prodMk hYc
  have hmem : ∀ a, (X a, Y a) ∈ K ×ˢ K' := fun a => ⟨hXK a, hYK a⟩
  let G : unitInterval × Z → OrdCover p := fun a =>
    OrdCover.mk (X a) (Y a) (F (X a, Y a)) (Ω (X a, Y a))
      (norm_seg_le a.1 a.2.1.norm_fst_le hx₀') (norm_seg_le a.1 a.2.1.norm_snd_le hy₀')
      (hF' _ (hXK a) _ (hYK a)) (hΩ' _ (hXK a) _ (hYK a))
  have hG : Continuous G :=
    OrdCover.continuous_mk hXc hYc (hF.comp_continuous hXY hmem) (hΩ.comp_continuous hXY hmem)
      _ _ _ _
  have hGZ : ∀ a, G a ∈ Z := fun a => ⟨hXK a, hYK a, rfl, rfl⟩
  let pt : Z := ⟨OrdCover.mk x₀ y₀ (F (x₀, y₀)) (Ω (x₀, y₀)) hx₀' hy₀' (hF' _ hx₀ _ hy₀)
    (hΩ' _ hx₀ _ hy₀), hx₀, hy₀, rfl, rfl⟩
  refine (contractible_iff_id_nullhomotopic Z).2 ⟨pt, ⟨?_⟩⟩
  refine
    { toFun := fun a => ⟨G a, hGZ a⟩
      continuous_toFun := hG.subtype_mk _
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }
  · apply Subtype.ext
    have h1 : X (0, z) = z.1.fst := seg_zero _ _
    have h2 : Y (0, z) = z.1.snd := seg_zero _ _
    refine OrdCover.ext h1 h2 ?_ ?_
    · show F (X (0, z), Y (0, z)) = z.1.logProd
      rw [h1, h2]
      exact z.2.2.2.1.symm
    · show Ω (X (0, z), Y (0, z)) = z.1.logDiff
      rw [h1, h2]
      exact z.2.2.2.2.symm
  · apply Subtype.ext
    have h1 : X (1, z) = x₀ := seg_one _ _
    have h2 : Y (1, z) = y₀ := seg_one _ _
    refine OrdCover.ext h1 h2 ?_ ?_
    · show F (X (1, z), Y (1, z)) = F (x₀, y₀)
      rw [h1, h2]
    · show Ω (X (1, z), Y (1, z)) = Ω (x₀, y₀)
      rw [h1, h2]

/-- **Sheets over two convex sets that share a disc.** Let `K`, `K'` be convex sets that both
contain a closed disc of positive radius inside the closed unit disc, and let `F` be continuous
on `K × K'` with `exp (F (x, y)) = ∏ (x - p j) (y - p j)`.  Then the points `(x, y, F (x, y), w)`
of the cover with `x` in `K` and `y` in `K'` form a contractible space: it retracts onto the
line of the points whose two points are the ends of a diameter of the disc. -/
theorem contractibleSpace_sheet_of_closedBall {K K' : Set ℂ} (hK : Convex ℝ K)
    (hK' : Convex ℝ K') {m : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall m r ⊆ K ∩ K' ∩ Metric.closedBall 0 1)
    {F : ℂ × ℂ → ℂ} (hF : ContinuousOn F (K ×ˢ K'))
    (hF' : ∀ x ∈ K, ∀ y ∈ K', exp (F (x, y)) = ∏ j, ((x - p j) * (y - p j))) :
    ContractibleSpace ↥{z : OrdCover p | z.fst ∈ K ∧ z.snd ∈ K' ∧
      z.logProd = F (z.fst, z.snd)} := by
  set Z : Set (OrdCover p) := {z : OrdCover p | z.fst ∈ K ∧ z.snd ∈ K' ∧
    z.logProd = F (z.fst, z.snd)} with hZ
  -- the two ends of the diameter in the direction `θ`
  let ex : ℝ → ℂ := fun θ => m + r * exp (θ * I)
  let ey : ℝ → ℂ := fun θ => m - r * exp (θ * I)
  have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * exp (θ * I)‖ = r := fun θ => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  have hexb : ∀ θ, ex θ ∈ Metric.closedBall m r := fun θ => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    show ‖m + r * exp (θ * I) - m‖ ≤ r
    rw [add_sub_cancel_left, hnorm]
  have heyb : ∀ θ, ey θ ∈ Metric.closedBall m r := fun θ => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    show ‖m - r * exp (θ * I) - m‖ ≤ r
    rw [sub_sub_cancel_left, norm_neg, hnorm]
  have hexK : ∀ θ, ex θ ∈ K := fun θ => (hball (hexb θ)).1.1
  have heyK : ∀ θ, ey θ ∈ K' := fun θ => (hball (heyb θ)).1.2
  have hex1 : ∀ θ, ‖ex θ‖ ≤ 1 := fun θ => mem_closedBall_zero_iff.1 (hball (hexb θ)).2
  have hey1 : ∀ θ, ‖ey θ‖ ≤ 1 := fun θ => mem_closedBall_zero_iff.1 (hball (heyb θ)).2
  have hexc : Continuous ex := by fun_prop
  have heyc : Continuous ey := by fun_prop
  have hdiff : ∀ θ : ℝ, exp ((Real.log (2 * r) : ℝ) + θ * I) = ex θ - ey θ := fun θ => by
    rw [exp_add, ← ofReal_exp, Real.exp_log (by positivity)]
    show ((2 * r : ℝ) : ℂ) * exp (θ * I) = m + r * exp (θ * I) - (m - r * exp (θ * I))
    push_cast
    ring
  -- the line onto which the sheet retracts
  let ι : ℝ → Z := fun θ =>
    ⟨OrdCover.mk (ex θ) (ey θ) (F (ex θ, ey θ)) ((Real.log (2 * r) : ℝ) + θ * I) (hex1 θ) (hey1 θ)
      (hF' _ (hexK θ) _ (heyK θ)) (hdiff θ), hexK θ, heyK θ, rfl⟩
  have hι : Continuous ι := by
    refine Continuous.subtype_mk (OrdCover.continuous_mk hexc heyc ?_ (by fun_prop) _ _ _ _) _
    exact hF.comp_continuous (hexc.prodMk heyc) fun θ => ⟨hexK θ, heyK θ⟩
  -- the retraction
  let w : unitInterval × Z → ℂ := fun a => a.2.1.logDiff
  have hw : Continuous w := OrdCover.continuous_logDiff.comp
    (continuous_subtype_val.comp continuous_snd)
  let σ : unitInterval × Z → ℝ := fun a =>
    (1 - (a.1 : ℝ)) + (a.1 : ℝ) * (2 * r) * Real.exp (-(w a).re)
  have hσ : ∀ a, 0 < σ a := fun a => by
    have h1 : 0 ≤ 1 - (a.1 : ℝ) := by linarith [a.1.2.2]
    have h2 : 0 ≤ (a.1 : ℝ) * (2 * r) * Real.exp (-(w a).re) := by
      have := a.1.2.1
      positivity
    rcases eq_or_lt_of_le a.1.2.1 with h0 | h0
    · show 0 < (1 - (a.1 : ℝ)) + (a.1 : ℝ) * (2 * r) * Real.exp (-(w a).re)
      rw [← h0]
      norm_num
    · have h3 : 0 < (a.1 : ℝ) * (2 * r) * Real.exp (-(w a).re) := by positivity
      exact add_pos_of_nonneg_of_pos h1 h3
  have hσc : Continuous σ := by
    have h1 : Continuous fun a : unitInterval × Z => ((a.1 : unitInterval) : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun a : unitInterval × Z => (w a).re := continuous_re.comp hw
    exact (continuous_const.sub h1).add ((h1.mul continuous_const).mul
      (Real.continuous_exp.comp h2.neg))
  let X : unitInterval × Z → ℂ := fun a => seg a.1 a.2.1.fst (ex (w a).im)
  let Y : unitInterval × Z → ℂ := fun a => seg a.1 a.2.1.snd (ey (w a).im)
  let W : unitInterval × Z → ℂ := fun a => w a + (Real.log (σ a) : ℝ)
  have hXK : ∀ a, X a ∈ K := fun a => seg_mem hK a.1 a.2.2.1 (hexK _)
  have hYK : ∀ a, Y a ∈ K' := fun a => seg_mem hK' a.1 a.2.2.2.1 (heyK _)
  have him : Continuous fun a : unitInterval × Z => (w a).im := continuous_im.comp hw
  have hXc : Continuous X :=
    continuous_seg continuous_fst
      (OrdCover.continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (hexc.comp him)
  have hYc : Continuous Y :=
    continuous_seg continuous_fst
      (OrdCover.continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      (heyc.comp him)
  have hWc : Continuous W :=
    hw.add (continuous_ofReal.comp (Real.continuousOn_log.comp_continuous hσc
      fun a => (hσ a).ne'))
  have hdir : ∀ a : unitInterval × Z, exp (((w a).im : ℝ) * I) =
      exp (w a) * ((Real.exp (-(w a).re) : ℝ) : ℂ) := fun a => by
    rw [ofReal_exp, ← exp_add]
    congr 1
    have h4 : w a = ((w a).re : ℂ) + ((w a).im : ℂ) * I := (re_add_im _).symm
    push_cast
    linear_combination (-1 : ℂ) * h4
  have hXY : ∀ a, exp (W a) = X a - Y a := fun a => by
    have h1 : exp (w a) = a.2.1.fst - a.2.1.snd := a.2.1.exp_logDiff
    show exp (w a + (Real.log (σ a) : ℝ)) =
      ((1 - (a.1 : ℝ)) • a.2.1.fst + (a.1 : ℝ) • (m + r * exp (((w a).im : ℝ) * I))) -
        ((1 - (a.1 : ℝ)) • a.2.1.snd + (a.1 : ℝ) • (m - r * exp (((w a).im : ℝ) * I)))
    rw [exp_add, ← ofReal_exp, Real.exp_log (hσ a), hdir a, real_smul, real_smul, real_smul,
      real_smul]
    have h2 : a.2.1.fst = exp (w a) + a.2.1.snd := by rw [h1]; ring
    rw [h2]
    show exp (w a) * (((1 - (a.1 : ℝ)) + (a.1 : ℝ) * (2 * r) * Real.exp (-(w a).re) : ℝ) : ℂ) = _
    push_cast
    ring
  have hmem : ∀ a, (X a, Y a) ∈ K ×ˢ K' := fun a => ⟨hXK a, hYK a⟩
  let G : unitInterval × Z → OrdCover p := fun a =>
    OrdCover.mk (X a) (Y a) (F (X a, Y a)) (W a)
      (norm_seg_le a.1 a.2.1.norm_fst_le (hex1 _)) (norm_seg_le a.1 a.2.1.norm_snd_le (hey1 _))
      (hF' _ (hXK a) _ (hYK a)) (hXY a)
  have hG : Continuous G :=
    OrdCover.continuous_mk hXc hYc (hF.comp_continuous (hXc.prodMk hYc) hmem) hWc _ _ _ _
  have hGZ : ∀ a, G a ∈ Z := fun a => ⟨hXK a, hYK a, rfl⟩
  -- the homotopy equivalence with the line
  have e : ContinuousMap.HomotopyEquiv Z ℝ :=
    { toFun := ⟨fun z => z.1.logDiff.im,
        continuous_im.comp (OrdCover.continuous_logDiff.comp continuous_subtype_val)⟩
      invFun := ⟨ι, hι⟩
      left_inv := by
        refine ContinuousMap.Homotopic.symm ⟨?_⟩
        refine
          { toFun := fun a => ⟨G a, hGZ a⟩
            continuous_toFun := hG.subtype_mk _
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }
        · apply Subtype.ext
          have h1 : X (0, z) = z.1.fst := seg_zero _ _
          have h2 : Y (0, z) = z.1.snd := seg_zero _ _
          refine OrdCover.ext h1 h2 ?_ ?_
          · show F (X (0, z), Y (0, z)) = z.1.logProd
            rw [h1, h2]
            exact z.2.2.2.symm
          · show w (0, z) + (Real.log (σ (0, z)) : ℝ) = z.1.logDiff
            have h3 : σ (0, z) = 1 := by
              show (1 - ((0 : unitInterval) : ℝ)) +
                ((0 : unitInterval) : ℝ) * (2 * r) * Real.exp (-(w (0, z)).re) = 1
              simp
            rw [h3, Real.log_one, ofReal_zero, add_zero]
        · apply Subtype.ext
          have h1 : X (1, z) = ex z.1.logDiff.im := seg_one _ _
          have h2 : Y (1, z) = ey z.1.logDiff.im := seg_one _ _
          refine OrdCover.ext h1 h2 ?_ ?_
          · show F (X (1, z), Y (1, z)) = F (ex z.1.logDiff.im, ey z.1.logDiff.im)
            rw [h1, h2]
          · show w (1, z) + (Real.log (σ (1, z)) : ℝ) =
              (Real.log (2 * r) : ℝ) + (z.1.logDiff.im : ℝ) * I
            have h3 : σ (1, z) = 2 * r * Real.exp (-(z.1.logDiff).re) := by
              show (1 - ((1 : unitInterval) : ℝ)) +
                ((1 : unitInterval) : ℝ) * (2 * r) * Real.exp (-(z.1.logDiff).re) = _
              simp
            rw [h3, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
            show z.1.logDiff + ((Real.log (2 * r) + -(z.1.logDiff).re : ℝ) : ℂ) = _
            have h4 : z.1.logDiff = (z.1.logDiff.re : ℂ) + (z.1.logDiff.im : ℂ) * I :=
              (re_add_im _).symm
            push_cast
            linear_combination h4
      right_inv := by
        have h : (ContinuousMap.mk (fun z : Z => z.1.logDiff.im)
            (continuous_im.comp (OrdCover.continuous_logDiff.comp continuous_subtype_val))).comp
              ⟨ι, hι⟩ = ContinuousMap.id ℝ := by
          ext θ
          show ((Real.log (2 * r) : ℝ) + (θ : ℂ) * I).im = θ
          simp
        rw [h] }
  exact e.contractibleSpace

end Leray

end Braid
