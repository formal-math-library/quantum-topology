import Canon.AlgebraicTopology.Bordism.MadsenTillmann
import Canon.Lemmas.ComplementaryLemmas.Scanning.Family

/-!
# The scanning charts depend smoothly on the centre and the sides of the window

The scanning chart with centre `z` and positive sides `ε` identifies `ℝᵖ × ℝᵐ` with the window
`∏ (zᵢ - π/2 εᵢ, zᵢ + π/2 εᵢ) × ℝᵐ`. This file shows that the chart, its inverse and its derivative
depend smoothly or continuously on `z` and `ε` together with the point.

## Main results

* `ComplementaryLemmas.Scanning.contDiff_scanChart`, `ComplementaryLemmas.Scanning.contDiffAt_scanInv`
* `ComplementaryLemmas.Scanning.continuous_scanGL`
-/

noncomputable section

namespace ComplementaryLemmas.Scanning

open Function Set Topology Manifold
open scoped ContDiff Manifold

variable {p m : ℕ}

/-- The scanning chart is smooth in the centre, the sides and the point together, for all sides. -/
theorem contDiff_scanChart :
    ContDiff ℝ ∞ fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
      scanChart q.1 q.2.1 q.2.2 := by
  refine (contDiff_piLp 2).2 fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [scanChart, Fin.append_left]
    have h : ContDiff ℝ ∞ fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
        q.2.2 (Fin.castAdd m i) := (contDiff_piLp_apply 2).comp (contDiff_snd.comp contDiff_snd)
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).add
      (((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).mul
        (Real.contDiff_arctan.comp h))
  · simp only [scanChart, Fin.append_right]
    exact (contDiff_piLp_apply 2).comp (contDiff_snd.comp contDiff_snd)

/-- The inverse of the scanning chart with centre `z` and sides `ε`. -/
def scanInv (z ε : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin (p + m))) :
    EuclideanSpace ℝ (Fin (p + m)) :=
  WithLp.toLp 2 (Fin.append (fun i => Real.tan ((y (Fin.castAdd m i) - z i) / ε i))
    fun j => y (Fin.natAdd p j))

/-- The points of the window with centre `z` and sides `ε`. -/
def IsInWindow (z ε : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin (p + m))) : Prop :=
  ∀ i, |y (Fin.castAdd m i) - z i| < Real.pi / 2 * ε i

/-- A window with a point has positive sides. -/
theorem IsInWindow.pos {z ε : Fin p → ℝ} {y : EuclideanSpace ℝ (Fin (p + m))}
    (h : IsInWindow z ε y) (i : Fin p) : 0 < ε i :=
  pos_of_mul_pos_right ((abs_nonneg _).trans_lt (h i)) Real.pi_div_two_pos.le

/-- The coordinates of a point of the window, scaled by the sides. -/
theorem IsInWindow.div_mem {z ε : Fin p → ℝ} {y : EuclideanSpace ℝ (Fin (p + m))}
    (h : IsInWindow z ε y) (i : Fin p) :
    (y (Fin.castAdd m i) - z i) / ε i ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (h.pos i), div_lt_iff₀ (h.pos i)]
  exact h i

/-- The scanning chart with positive sides takes values in the window. -/
theorem isInWindow_scanChart {z ε : Fin p → ℝ} (hε : ∀ i, 0 < ε i)
    (y : EuclideanSpace ℝ (Fin (p + m))) : IsInWindow z ε (scanChart z ε y) := by
  intro i
  simp only [scanChart, Fin.append_left, add_sub_cancel_left, abs_mul, abs_of_pos (hε i)]
  rw [mul_comm]
  exact mul_lt_mul_of_pos_right (abs_lt.2 (Real.arctan_mem_Ioo _)) (hε i)

/-- `scanInv` is a left inverse of the scanning chart with positive sides. -/
theorem scanInv_scanChart {z ε : Fin p → ℝ} (hε : ∀ i, 0 < ε i)
    (y : EuclideanSpace ℝ (Fin (p + m))) : scanInv z ε (scanChart z ε y) = y :=
  (scanChartPartialHomeomorph z ε hε).left_inv (mem_univ y)

/-- `scanInv` is a right inverse of the scanning chart on the window. -/
theorem scanChart_scanInv {z ε : Fin p → ℝ} {y : EuclideanSpace ℝ (Fin (p + m))}
    (h : IsInWindow z ε y) : scanChart z ε (scanInv z ε y) = y :=
  (scanChartPartialHomeomorph z ε h.pos).right_inv h.div_mem

/-- The inverse of the scanning chart is smooth in the centre, the sides and the point together. -/
theorem contDiffAt_scanInv {q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m))}
    (hq : IsInWindow q.1 q.2.1 q.2.2) :
    ContDiffAt ℝ ∞ (fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
      scanInv q.1 q.2.1 q.2.2) q := by
  refine (contDiffAt_piLp 2).2 fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [scanInv, Fin.append_left]
    have h : ContDiff ℝ ∞ fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
        q.2.2 (Fin.castAdd m i) := (contDiff_piLp_apply 2).comp (contDiff_snd.comp contDiff_snd)
    have h1 : ContDiff ℝ ∞ fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
        q.1 i := (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) =>
        q.2.1 i := (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
    exact ContDiffAt.comp (g := Real.tan) q
      (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hq.div_mem i)).ne')
      ((h.sub h1).contDiffAt.div h2.contDiffAt (hq.pos i).ne')
  · simp only [scanInv, Fin.append_right]
    exact ((contDiff_piLp_apply 2).comp (contDiff_snd.comp contDiff_snd)).contDiffAt

section Total

variable {B : Type*} [TopologicalSpace B] {z ε : B → Fin p → ℝ} (hz : Continuous z)
  (hε : Continuous ε)

/-- The scanning charts of a family of windows, as one chart over the parameter space. -/
def totalChart : OpenPartialHomeomorph (B × EuclideanSpace ℝ (Fin (p + m)))
    (B × EuclideanSpace ℝ (Fin (p + m))) where
  toFun q := (q.1, scanChart (z q.1) (ε q.1) q.2)
  invFun q := (q.1, scanInv (z q.1) (ε q.1) q.2)
  source := {q | ∀ i, 0 < ε q.1 i}
  target := {q | IsInWindow (z q.1) (ε q.1) q.2}
  map_source' q hq := isInWindow_scanChart hq q.2
  map_target' q hq := hq.pos
  left_inv' q hq := Prod.ext rfl (scanInv_scanChart hq q.2)
  right_inv' q hq := Prod.ext rfl (scanChart_scanInv hq)
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp (hε.comp continuous_fst))
  open_target := by
    simp only [IsInWindow, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
  continuousOn_toFun := (continuous_fst.prodMk (contDiff_scanChart.continuous.comp
    ((hz.comp continuous_fst).prodMk
      ((hε.comp continuous_fst).prodMk continuous_snd)))).continuousOn
  continuousOn_invFun := continuousOn_fst.prodMk fun q hq =>
    ((contDiffAt_scanInv (q := (z q.1, ε q.1, q.2)) hq).continuousAt.comp
      (f := fun q : B × EuclideanSpace ℝ (Fin (p + m)) => (z q.1, ε q.1, q.2))
      ((hz.comp continuous_fst).prodMk
        ((hε.comp continuous_fst).prodMk continuous_snd)).continuousAt).continuousWithinAt

end Total

section Smooth

variable {k : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin k)) B]
  {z ε : B → Fin p → ℝ} (hz : ContMDiff (𝓡 k) 𝓘(ℝ, Fin p → ℝ) ∞ z)
  (hε : ContMDiff (𝓡 k) 𝓘(ℝ, Fin p → ℝ) ∞ ε)

include hz hε in
/-- Centre, sides and point, as a smooth function on the total space of a family of windows. -/
theorem contMDiff_windowData :
    ContMDiff ((𝓡 k).prod (𝓡 (p + m)))
      𝓘(ℝ, (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m))) ∞
      fun q : B × EuclideanSpace ℝ (Fin (p + m)) => (z q.1, ε q.1, q.2) :=
  (hz.comp contMDiff_fst).prodMk_space ((hε.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The total scanning chart of a smooth family of windows is smooth. -/
theorem contMDiff_totalChart :
    ContMDiff ((𝓡 k).prod (𝓡 (p + m))) ((𝓡 k).prod (𝓡 (p + m))) ∞
      (totalChart (m := m) hz.continuous hε.continuous) :=
  contMDiff_fst.prodMk (contDiff_scanChart.contMDiff.comp (contMDiff_windowData hz hε))

/-- The inverse of the total scanning chart of a smooth family of windows is smooth. -/
theorem contMDiffOn_totalChart_symm :
    ContMDiffOn ((𝓡 k).prod (𝓡 (p + m))) ((𝓡 k).prod (𝓡 (p + m))) ∞
      (totalChart (m := m) hz.continuous hε.continuous).symm
      (totalChart (m := m) hz.continuous hε.continuous).target := fun q hq =>
  (contMDiffAt_fst.prodMk ((contDiffAt_scanInv
    (q := (z q.1, ε q.1, q.2)) hq).contMDiffAt.comp q
      (contMDiff_windowData hz hε q))).contMDiffWithinAt

end Smooth

/-- The derivative of the inverse scanning chart, as an invertible matrix, depends continuously on
the centre, the sides and the point together. -/
theorem continuous_scanGL
    (hΦ : ∀ q : {q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) //
      ∀ i, 0 < q.2.1 i}, scanChartPartialHomeomorph q.1.1 q.1.2.1 q.2 ∈
        contDiffGroupoid ∞ (𝓡 (p + m))) :
    Continuous fun q => preimageFrameGL
      (scanChartPartialHomeomorph q.1.1 q.1.2.1 q.2) rfl (hΦ q) q.1.2.2 := by
  let σm := euclideanModelEquiv (p + m)
  let Tm : (EuclideanSpace ℝ (Fin (p + m)) →L[ℝ] EuclideanSpace ℝ (Fin (p + m))) →ₗ[ℝ]
      Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ (σm.arrowCongr σm).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ
  have hTm : Continuous Tm := LinearMap.continuous_of_finiteDimensional Tm
  have hA' : Continuous fun q : {q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) //
      ∀ i, 0 < q.2.1 i} => fderiv ℝ (scanChart q.1.1 q.1.2.1) q.1.2.2 := by
    refine (ContDiff.fderiv (m := ∞) (n := 0) (f := fun (q : (Fin p → ℝ) × (Fin p → ℝ) ×
      EuclideanSpace ℝ (Fin (p + m))) y => scanChart q.1 q.2.1 y) (g := fun q => q.2.2) ?_
      (contDiff_snd.comp contDiff_snd) (by simp)).continuous.comp continuous_subtype_val
    exact contDiff_scanChart.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  have hA : Continuous fun q : {q : (Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m)) //
      ∀ i, 0 < q.2.1 i} => fderiv ℝ (scanInv q.1.1 q.1.2.1) (scanChart q.1.1 q.1.2.1 q.1.2.2) := by
    refine continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (f := Subtype.val)
      (ContDiffAt.fderiv (n := ∞) (m := 0) (f := fun (q : (Fin p → ℝ) × (Fin p → ℝ) ×
        EuclideanSpace ℝ (Fin (p + m))) y => scanInv q.1 q.2.1 y)
        (g := fun q => scanChart q.1 q.2.1 q.2.2) ?_ (contDiff_scanChart.contDiffAt.of_le (by simp))
        (by simp)).continuousAt continuous_subtype_val.continuousAt
    exact (contDiffAt_scanInv (q := (q.1.1, q.1.2.1, scanChart q.1.1 q.1.2.1 q.1.2.2))
      (isInWindow_scanChart q.2 q.1.2.2)).comp (q.1, scanChart q.1.1 q.1.2.1 q.1.2.2)
      (f := fun r : ((Fin p → ℝ) × (Fin p → ℝ) × EuclideanSpace ℝ (Fin (p + m))) ×
        EuclideanSpace ℝ (Fin (p + m)) => (r.1.1, r.1.2.1, r.2))
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)).contDiffAt
  refine Units.continuous_iff.2 ⟨(hTm.comp hA).congr fun q => ?_,
    (hTm.comp hA').congr fun q => ?_⟩
  · change Tm _ = ((Bundle.FrameBundle.toGL (p + m) (σm.symm.trans ((preimageFrameEquiv
      (scanChartPartialHomeomorph q.1.1 q.1.2.1 q.2) rfl (hΦ q) q.1.2.2).trans σm)) :
      GL (Fin (p + m)) ℝ) : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    rw [Bundle.FrameBundle.coe_toGL]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun v => rfl)
  · change Tm _ = (((Bundle.FrameBundle.toGL (p + m) (σm.symm.trans ((preimageFrameEquiv
      (scanChartPartialHomeomorph q.1.1 q.1.2.1 q.2) rfl (hΦ q) q.1.2.2).trans σm)))⁻¹ :
      GL (Fin (p + m)) ℝ) : Matrix (Fin (p + m)) (Fin (p + m)) ℝ)
    rw [← map_inv, Bundle.FrameBundle.coe_toGL]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun v => rfl)

end ComplementaryLemmas.Scanning
