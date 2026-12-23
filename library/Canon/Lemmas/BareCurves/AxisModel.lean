/-
Coordinates and a model curve for a curve over a ring.
-/
import Canon.Lemmas.BareCurves.CompareCurves
import Canon.Lemmas.BareCurves.StraightStructure

/-!
# The model of a disc

A curve over a ring near the first axis continues to a map `w`.  In the coordinates along `w` the
complex structure continues to one that is standard near infinity, and this has a global curve `V`.

## Main results

* `BareCurves.exists_isDiscModel`
-/

open Complex HolderDbar Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

theorem IsNearStandard.mono {J : Along → Along →L[ℝ] Along} {ε ε' : ℝ} (h : IsNearStandard J ε)
    (hε : ε ≤ ε') : IsNearStandard J ε' :=
  ⟨h.contDiffOn, h.sq, fun x hx y => (h.norm_sub_le x hx y).trans (by gcongr),
    fun x hx x' hx' y => (h.norm_sub_le' x hx x' hx' y).trans (by gcongr)⟩

theorem IsLocalised.mono {J : Along → Along →L[ℝ] Along} {H : Set ℂ} {U : Set Along} {δ δ' : ℝ}
    (h : IsLocalised J H U δ) (hδ : δ ≤ δ') : IsLocalised J H U δ' :=
  ⟨h.isOpen, h.contDiffOn, h.sq, h.mem,
    fun x h1 h2 y => (h.norm_sub_le x h1 h2 y).trans (by gcongr),
    fun x h1 h2 x' h3 h4 y => (h.norm_sub_le_sqrt x h1 h2 x' h3 h4 y).trans (by gcongr),
    fun x h1 h2 x' h3 h4 y => (h.norm_sub_le_of_eq x h1 h2 x' h3 h4 y).trans (by gcongr),
    h.eq_smul⟩

theorem IsGlobalCurve.mono {J : Along → Along →L[ℝ] Along} {H : Set ℂ} {δ δ' : ℝ} {V : ℂ → Along}
    {χ : ℂ → Fin 2 → ℂ} (h : IsGlobalCurve J H δ V χ) (hδ : δ ≤ δ') : IsGlobalCurve J H δ' V χ :=
  ⟨h.contDiff, h.fst_mem, fun z hz => (h.norm_sub_le z hz).trans hδ,
    fun z hz => (h.norm_fderiv_sub_le z hz).trans hδ, h.fderiv_I_mul, h.star_eq, h.differentiableOn,
    h.snd_eq, h.star_tail⟩

/-- The map `w` is near the first axis, with real boundary values, and `k` is the inverse of its
first coordinate on `H`. -/
structure IsAxisMap (H : Set ℂ) (δ : ℝ) (w : ℂ → Along) (k : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  contDiff_inv : ContDiff ℝ ∞ k
  norm_sub_le : ∀ z ∈ H, ‖w z - (z, 0)‖ ≤ δ
  norm_fderiv_sub_le : ∀ z ∈ H, ‖fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ
  star_eq : ∀ z ∈ frontier H, star (w z) = w z
  fst_mem : ∀ z ∈ H, (w z).1 ∈ H
  inv_mem : ∀ z ∈ H, k z ∈ H
  fst_inv : ∀ z ∈ H, (w (k z)).1 = z
  inv_fst : ∀ z ∈ H, k (w z).1 = z
  inv_frontier : ∀ z ∈ frontier H, k z ∈ frontier H

theorem exists_isAxisMap {H : Set ℂ} (hH : IsHalf H) {w : ℂ → Along} (hw : ContDiff ℝ ∞ w) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (h1 : ∀ z ∈ H, ‖w z - (z, 0)‖ ≤ δ)
    (h2 : ∀ z ∈ H, ‖fderiv ℝ w z - .inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ δ)
    (h3 : ∀ z ∈ frontier H, star (w z) = w z) : ∃ k, IsAxisMap H δ w k := by
  obtain ⟨k, hk, h4, h5, h6⟩ := exists_fst_inverse hH hw (fun z hz => (h2 z hz).trans hδ) h3
  exact ⟨k, hw, hk, h1, h2, h3, fun z hz => h4.mapsTo hz, fun z hz => (h4.symm h5.symm).mapsTo hz,
    fun z hz => h5.2 hz, fun z hz => h5.1 hz, fun z hz => h6 hz⟩

/-- The derivatives of a curve are complex linear. -/
theorem IsCurveIn.fderivWithin_I_mul {J : Along → Along →L[ℝ] Along} {H Q : Set ℂ} {ε : ℝ}
    {v : ℂ → Along} (hv : IsCurveIn J H Q v) (hJ : IsNearStandard J ε) {z : ℂ} (hz : z ∈ H ∩ Q)
    (hvz : v z ∈ ball 0 2) (a : ℂ) :
    J (v z) (fderivWithin ℝ v H z a) = fderivWithin ℝ v H z (I * a) := by
  have h2 := hv.fderivWithin_I z hz
  have h3 := hJ.sq _ hvz (fderivWithin ℝ v H z 1)
  rw [← h2] at h3
  rw [fderivWithin_apply_eq, fderivWithin_apply_eq z (I * a), map_add, map_smul, map_smul, h3, ← h2]
  simp
  abel

/-- The map `w` continues the curve `v` over a ring; `J'` continues the structure `J` in the
coordinates along `w`; and `V` is a global curve for `J'`. -/
structure IsDiscModel (J : Along → Along →L[ℝ] Along) (H : Set ℂ) (δ : ℝ) (v w : ℂ → Along)
    (k : ℂ → ℂ) (J' : Along → Along →L[ℝ] Along) (U : Set Along) (V : ℂ → Along)
    (χ : ℂ → Fin 2 → ℂ) (l : ℂ → ℂ) : Prop where
  coord : IsAxisMap H δ w k
  curve : IsAxisMap H δ V l
  isLocalised : IsLocalised J' H U δ
  isGlobalCurve : IsGlobalCurve J' H δ V χ
  eq_curve : ∀ z ∈ H, 5 / 16 ≤ ‖z‖ → ‖z‖ ≤ 7 / 8 → w z = v z
  axisFrame_apply : ∀ x : Along, x.1 ∈ H → ‖x.1‖ ≤ 3 / 8 → ‖x.2‖ ≤ 1 → ∀ y,
    axisFrame w x.1 (J' x y) = J (w x.1 + (0, x.2)) (axisFrame w x.1 y)
  apply_axis : ∀ z ∈ H, 5 / 16 < ‖z‖ → ‖z‖ < 7 / 8 → ∀ a, J' (z, 0) (a, 0) = (I * a, 0)

/-- **The model of a disc.** -/
theorem exists_isDiscModel : ∃ C : ℝ, 1 ≤ C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, 400 * (C * ε) ≤ 1 → IsNearStandard J ε →
    ∀ {v : ℂ → Along}, IsCurveIn J H {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} v →
    (∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}, ‖v z - (z, 0)‖ ≤ ε) →
    ∃ w k J' U V χ l, IsDiscModel J H (C * ε) v w k J' U V χ l := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_ring_extension
  obtain ⟨C₂, hC₂, h2⟩ := exists_straight_structure
  obtain ⟨C₃, hC₃, h3⟩ := exists_globalCurve
  refine ⟨(C₁ + 1) * (C₂ + 1) * (C₃ + 1), one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith), ?_⟩
  intro H hH J ε hε hJ v hv hvε
  have hε0 := nonneg_of_ring hH hvε
  set ε₁ := (C₁ + 1) * ε with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have h4 : (C₁ + 1) * (C₂ + 1) * (C₃ + 1) * ε =
      C₃ * (C₂ * ε₁) + C₃ * ε₁ + C₂ * ε₁ + ε₁ := by
    rw [hε₁]
    ring
  have h5 : 0 ≤ C₂ * ε₁ := by positivity
  have h6 : 0 ≤ C₃ * ε₁ := by positivity
  have h7 : 0 ≤ C₃ * (C₂ * ε₁) := by positivity
  have h8 : C₁ * ε ≤ ε₁ := by linarith
  have h9 : ε ≤ ε₁ := by linarith [mul_nonneg hC₁.le hε0]
  rw [h4] at hε ⊢
  obtain ⟨w, hw, hwv, hw1, hw2, hw3⟩ := h1 hH (by
    rw [← one_div, le_div_iff₀' hC₁]
    linarith) hJ hv hvε
  obtain ⟨J', U, hJ', hJw, hJa⟩ := h2 hH (by
    rw [← one_div, le_div_iff₀' hC₂]
    linarith) (hJ.mono h9) hw (fun z hz => (hw1 z hz).trans h8) (hw2.mono rootDist_nonneg h8)
  obtain ⟨V, χ, hV⟩ := h3 hH (by
    rw [← one_div, le_div_iff₀' hC₃]
    linarith) hJ'
  set δ := C₃ * (C₂ * ε₁) + C₃ * ε₁ + C₂ * ε₁ + ε₁
  have hV' := hV.mono (show _ ≤ δ by linarith)
  obtain ⟨k, hk⟩ := exists_isAxisMap hH hw (δ := δ) (by linarith)
    (fun z hz => (hw1 z hz).trans (by linarith)) (fun z hz => (hw2 z hz).1.trans (by linarith)) hw3
  obtain ⟨l, hl⟩ := exists_isAxisMap hH hV'.contDiff (δ := δ) (by linarith) hV'.norm_sub_le
    hV'.norm_fderiv_sub_le hV'.star_eq
  refine ⟨w, k, J', U, V, χ, l, hk, hl, hJ'.mono (by linarith), hV', hwv, hJw,
    fun z hz h10 h11 => hJa z hz fun a => ?_⟩
  have h12 : z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} := ⟨hz, by linarith, by linarith⟩
  have h13 : w =ᶠ[𝓝[H] z] v := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually (Ioo_mem_nhds h10 h11))] with y hy hy1
    exact hwv y hy hy1.1.le hy1.2.le
  rw [← fderivWithin_eq_fderiv (hH.uniqueDiffOn z hz) (hw.differentiable (by simp) z),
    h13.fderivWithin_eq (hwv z hz h10.le h11.le), hwv z hz h10.le h11.le]
  refine hv.fderivWithin_I_mul hJ h12 ?_ a
  have h14 : ‖((z, 0) : Along)‖ = ‖z‖ := by simp [Prod.norm_def]
  rw [mem_ball_zero_iff]
  linarith [norm_le_norm_sub_add (v z) (z, 0), hvε z h12]

end BareCurves
