import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Integral
import Canon.CobordismProgram.Wall.Proofs.Planar.SheetReading
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Raising a height in the last time

A height `F` is multiplied by the exponential of `K` times its integral in the last time from a
centre `c`.  The zeros and the slopes at them change only by a positive factor, so it stays the
height of a sheet with a rising wall; the slope in the last time becomes a positive multiple of
`F₁ + K F ^ 2`, which on a compact part of the box is positive for all large `K`.

## Main definitions

* `CobordismProgram.Walls.Planar.raisedHeight c F K`: the raised height.

## Main results

* `CobordismProgram.Walls.Planar.IsSheetHeight.raise`: raised heights are heights.
* `CobordismProgram.Walls.Planar.timeSlope_one_raisedHeight`: the slope in the last time.
* `CobordismProgram.Walls.Planar.eventually_timeSlope_one_raisedHeight_pos`: it becomes positive.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism Topology MeasureTheory Real
open scoped ContDiff Interval

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {l : ℕ}

/-- The integral of a height in the last time from a centre. -/
def timePrimitive (c : TopologicalSimplex l → ℝ) (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)
    (z : (Fin 2 → ℝ) × TopologicalSimplex l) : ℝ :=
  (z.1 1 - c z.2) * ∫ u in (0 : ℝ)..1, F (![z.1 0, c z.2 + u * (z.1 1 - c z.2)], z.2)

/-- **The raised height.** -/
def raisedHeight (c : TopologicalSimplex l → ℝ) (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)
    (K : TopologicalSimplex l → ℝ) (z : (Fin 2 → ℝ) × TopologicalSimplex l) : ℝ :=
  F z * exp (K z.2 * timePrimitive c F z)

/-- Raising by zero changes nothing. -/
@[simp]
theorem raisedHeight_zero (c : TopologicalSimplex l → ℝ)
    (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ) : raisedHeight c F (fun _ ↦ 0) = F :=
  funext fun z ↦ by simp [raisedHeight]

/-- Raising commutes with pulling back the parameter. -/
theorem raisedHeight_pullback {l' : ℕ} (φ : TopologicalSimplex l' → TopologicalSimplex l)
    (c : TopologicalSimplex l → ℝ) (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)
    (K : TopologicalSimplex l → ℝ) (z : (Fin 2 → ℝ) × TopologicalSimplex l') :
    raisedHeight (c ∘ φ) (fun w ↦ F (w.1, φ w.2)) (K ∘ φ) z = raisedHeight c F K (z.1, φ z.2) :=
  rfl

/-- The raised height has the zeros of the height. -/
theorem raisedHeight_eq_zero_iff {c : TopologicalSimplex l → ℝ}
    {F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ} {K : TopologicalSimplex l → ℝ}
    {z : (Fin 2 → ℝ) × TopologicalSimplex l} : raisedHeight c F K z = 0 ↔ F z = 0 := by
  simp [raisedHeight, exp_ne_zero]

variable {k : Fin 2 → ℕ} {I : IntervalGrid k l} {c : TopologicalSimplex l → ℝ}
  {F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}

/-- The segment in the last time from the centre to a place of the box stays inside. -/
theorem segment_mem_box (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {z : (Fin 2 → ℝ) × TopologicalSimplex l} (hz : z ∈ I.box) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (![z.1 0, c z.2 + u * (z.1 1 - c z.2)], z.2) ∈ I.box :=
  Fin.forall_fin_two.2 ⟨hz 0, (convex_Ioo _ _).add_smul_sub_mem (hc z.2) (hz 1) hu⟩

/-- The integral from the centre is smooth along the times. -/
theorem isSmoothAlongFibres_timePrimitive (hF : IsSmoothAlongFibres F I.box) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s)) :
    IsSmoothAlongFibres (timePrimitive c F) I.box := by
  let g : (Fin 2 → ℝ) × (ℝ × ℝ) → Fin 2 → ℝ := fun x ↦
    ![x.1 0, x.2.1 + x.2.2 * (x.1 1 - x.2.1)]
  have hg : ContDiff ℝ ∞ g := contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨by simp only [g, Matrix.cons_val_zero]; fun_prop,
      by simp only [g, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop⟩)
  have hpoint := IsSmoothAlongFibres.of_contDiff_param hg
    (φ := fun p : TopologicalSimplex l × ℝ ↦ (c p.1, p.2)) (by fun_prop) univ
  have hV : IsOpen ({x | (g (x.1, c x.2.1, x.2.2), x.2.1) ∈ I.box} :
      Set ((Fin 2 → ℝ) × (TopologicalSimplex l × ℝ))) :=
    I.isOpen_box.preimage (((hg.continuous).comp (by fun_prop)).prodMk (by fun_prop))
  have hW : IsOpen ({x | (x.1, x.2.1) ∈ I.box} :
      Set ((Fin 2 → ℝ) × (TopologicalSimplex l × ℝ))) :=
    I.isOpen_box.preimage (by fun_prop)
  have hint := CobordismLow.DimensionTwo.isSmoothAlongFibres_unitIntegral_of_mem hV
    ((hF.pullback (continuous_fst (X := TopologicalSimplex l) (Y := ℝ))).comp
      (hpoint.mono (subset_univ _)) hV hW fun _ hx ↦ hx)
    I.isOpen_box fun z hz u hu ↦ segment_mem_box hc hz hu
  exact (IsSmoothAlongFibres.of_contDiff_param (P := TopologicalSimplex l)
    (g := fun x : ((Fin 2 → ℝ) × ℝ) × ℝ ↦ (x.1.1 1 - x.2) * x.1.2) (by fun_prop) hcc univ).comp
      ((IsSmoothAlongFibres.of_contDiff contDiff_id).prodMk hint) I.isOpen_box isOpen_univ
        fun _ _ ↦ mem_univ _

/-- **The derivative of the integral in the last time is the height.** -/
theorem timeSlope_one_timePrimitive (hF : IsSmoothAlongFibres F I.box) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {z : (Fin 2 → ℝ) × TopologicalSimplex l} (hz : z ∈ I.box) :
    timeSlope 1 (timePrimitive c F) z = F z := by
  obtain ⟨t, s⟩ := z
  have hsegm : ∀ y ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s),
      (![t 0, y], s) ∈ I.box := fun y hy ↦ Fin.forall_fin_two.2 ⟨hz 0, hy⟩
  have hcont : ContinuousOn (fun y ↦ F (![t 0, y], s))
      (Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s)) :=
    hF.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hsegm
  have hsub : uIcc (c s) (t 1) ⊆ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s) :=
    ordConnected_Ioo.uIcc_subset (hc s) (hz 1)
  have hd : HasDerivAt (fun x ↦ ∫ y in c s..x, F (![t 0, y], s)) (F (![t 0, t 1], s)) (t 1) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.mono hsub).intervalIntegrable
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo _ (hz 1))
      (hcont.continuousAt (isOpen_Ioo.mem_nhds (hz 1)))
  have e : (fun x ↦ timePrimitive c F (Function.update t 1 x, s)) =
      fun x ↦ ∫ y in c s..x, F (![t 0, y], s) := funext fun x ↦ by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun y ↦ F (![t 0, y], s)) (x - c s) (c s)
    simpa [timePrimitive, mul_comm, add_comm] using h
  have et : ![t 0, t 1] = t := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [et] at hd
  exact (e ▸ hasDerivAt_timeSlope (isSmoothAlongFibres_timePrimitive hF hcc hc) 1 hz).unique hd

/-- **The slopes of a raised height.** -/
theorem timeSlope_raisedHeight (hF : IsSmoothAlongFibres F I.box) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    (K : TopologicalSimplex l → ℝ) (i : Fin 2) {z : (Fin 2 → ℝ) × TopologicalSimplex l}
    (hz : z ∈ I.box) :
    timeSlope i (raisedHeight c F K) z = exp (K z.2 * timePrimitive c F z) *
      (timeSlope i F z + K z.2 * F z * timeSlope i (timePrimitive c F) z) := by
  have hd : HasFDerivAt (fun t ↦ raisedHeight c F K (t, z.2)) _ z.1 :=
    (hF.hasFDerivAt hz).mul
      (((isSmoothAlongFibres_timePrimitive hF hcc hc).hasFDerivAt hz).const_mul (K z.2)).exp
  rw [timeSlope, fibreDeriv, hd.fderiv]
  simp [timeSlope]
  ring

/-- **The slope of a raised height in the last time.** -/
theorem timeSlope_one_raisedHeight (hF : IsSmoothAlongFibres F I.box) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    (K : TopologicalSimplex l → ℝ) {z : (Fin 2 → ℝ) × TopologicalSimplex l} (hz : z ∈ I.box) :
    timeSlope 1 (raisedHeight c F K) z =
      exp (K z.2 * timePrimitive c F z) * (timeSlope 1 F z + K z.2 * F z ^ 2) := by
  rw [timeSlope_raisedHeight hF hcc hc K 1 hz, timeSlope_one_timePrimitive hF hcc hc hz]
  ring

/-- The raised height is smooth along the times. -/
theorem isSmoothAlongFibres_raisedHeight (hF : IsSmoothAlongFibres F I.box) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {K : TopologicalSimplex l → ℝ} (hK : Continuous K) :
    IsSmoothAlongFibres (raisedHeight c F K) I.box :=
  (IsSmoothAlongFibres.of_contDiff_param (P := TopologicalSimplex l)
    (g := fun x : (ℝ × ℝ) × ℝ ↦ x.1.1 * exp (x.2 * x.1.2)) (by fun_prop) hK univ).comp
      (hF.prodMk (isSmoothAlongFibres_timePrimitive hF hcc hc)) I.isOpen_box isOpen_univ
        fun _ _ ↦ mem_univ _

section

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {I : IntervalGrid (fun i ↦ (q.unop i).len) l}

/-- **Raised heights are heights.** -/
theorem IsSheetHeight.raise (h : IsSheetHeight I F) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {K : TopologicalSimplex l → ℝ} (hK : Continuous K) :
    IsSheetHeight I (raisedHeight c F K) where
  smooth := isSmoothAlongFibres_raisedHeight h.smooth hcc hc hK
  rises z hz h0 := by
    rw [raisedHeight_eq_zero_iff] at h0
    rw [timeSlope_raisedHeight h.smooth hcc hc K 1 hz, h0]
    simpa using mul_pos (exp_pos _) (h.rises z hz h0)
  cut₀ z hz i hi := mt raisedHeight_eq_zero_iff.1 (h.cut₀ z hz i hi)
  cut₁ z hz j hj h0 := by
    rw [raisedHeight_eq_zero_iff] at h0
    rw [timeSlope_raisedHeight h.smooth hcc hc K 0 hz, h0]
    simpa [exp_ne_zero] using h.cut₁ z hz j hj h0

/-- **Raised enough, the slope in the last time is positive** on a compact part of the box. -/
theorem eventually_timeSlope_one_raisedHeight_pos (h : IsSheetHeight I F) (hcc : Continuous c)
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {L : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hL : IsCompact L) (hLI : L ⊆ I.box) :
    ∀ᶠ r in atTop, ∀ (K : TopologicalSimplex l → ℝ), ∀ z ∈ L, r ≤ K z.2 →
      0 < timeSlope 1 (raisedHeight c F K) z := by
  have hF₁ : ContinuousOn (timeSlope 1 F) L :=
    ((h.smooth.fibreDeriv I.isOpen_box).continuousOn.clm_apply continuousOn_const).mono hLI
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hF₁
  have hC : IsCompact (L ∩ timeSlope 1 F ⁻¹' Iic 0) := hL.of_isClosed_subset
    (hF₁.preimage_isClosed_of_isClosed hL.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨m, hm, hmF⟩ := hC.exists_forall_le' (f := fun z ↦ F z ^ 2)
    ((h.smooth.continuousOn.mono (inter_subset_left.trans hLI)).pow 2) (a := 0) fun z hz ↦
      sq_pos_iff.2 fun h0 ↦ (h.rises z (hLI hz.1) h0).not_ge hz.2
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (B / m)] with r hr hrB K z hz hK
  rw [timeSlope_one_raisedHeight h.smooth hcc hc K (hLI hz)]
  refine mul_pos (exp_pos _) ?_
  rcases le_or_gt (timeSlope 1 F z) 0 with hle | hlt
  · have h₁ := (div_lt_iff₀ hm).1 hrB
    have h₂ : r * m ≤ K z.2 * F z ^ 2 :=
      mul_le_mul hK (hmF z ⟨hz, hle⟩) hm.le (hr.trans hK)
    have h₃ := (abs_le.1 (hB z hz)).1
    linarith
  · exact add_pos_of_pos_of_nonneg hlt (mul_nonneg (hr.trans hK) (sq_nonneg _))

end

end CobordismProgram.Walls.Planar
