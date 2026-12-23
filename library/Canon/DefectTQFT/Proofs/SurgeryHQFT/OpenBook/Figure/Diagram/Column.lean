/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Seam

/-!
# Columns of depth correction

Over finitely many thin columns of the picture plane, each for a short time in every period, the
depth is corrected by a function affine across and in time, so that a plaque standing there with
these two slopes comes into the middle plane.  The correction keeps the place across and the time
and translates the depth, so it is an isotopy of space and nothing passes anything in depth.

## Main definitions

* `Coordinates.columnShift`: the map of the pages.

## Main results

* `Coordinates.columnShift_near`, `Coordinates.columnShift_of_far`: what it does.
* `Coordinates.columnShift_im_lt_iff`: it keeps the order in depth.
* `Coordinates.exists_columnFamily`: it is an isotopy of space.
-/

open Set Filter Function Manifold Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The time since the nearest integer under the bump at the integers. -/
def bumpOffset (w u : ℝ) : ℝ :=
  seamBump w u * (u - round u)

/-- The correction of the depth: about the column at `q i` and the time `t₀ i` it is `(q i).im`
with the slopes `a i` across and in time. -/
def columnDepth (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ w t x : ℝ) : ℝ :=
  ∑ i, plateau ρ (x - (q i).re) *
    (seamBump w (t - t₀ i) * ((q i).im + (a i).1 * (x - (q i).re)) +
      (a i).2 * bumpOffset w (t - t₀ i))

/-- **The correction** in the proportion `r`. -/
def columnShift (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ w r t : ℝ) (y : ℂ) : ℂ :=
  ⟨y.re, y.im - r * columnDepth q t₀ a ρ w t y.re⟩

theorem plateau_eq_one {ρ u : ℝ} (hρ : 0 < ρ) (hu : |u| ≤ ρ) : plateau ρ u = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h : (u / ρ) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_div, abs_of_pos hρ]
    exact pow_le_one₀ (by positivity) ((div_le_one hρ).2 hu)
  linarith

theorem plateau_eq_zero {ρ u : ℝ} (hρ : 0 < ρ) (hu : 2 * ρ ≤ |u|) : plateau ρ u = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have h := pow_le_pow_left₀ zero_le_two ((le_div_iff₀ hρ).2 hu) 2
  rw [← abs_of_pos hρ, ← abs_div, sq_abs] at h
  linarith

theorem contDiff_plateau (ρ : ℝ) : ContDiff ℝ ∞ (plateau ρ) :=
  smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const ρ).pow 2))

theorem seamBump_eq_zero_of_forall {w u : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 4)
    (hu : ∀ k : ℤ, 2 * w ≤ |u - k|) : seamBump w u = 0 := by
  have h₀ := hu ⌊u⌋
  have h₁ := hu (⌊u⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le u))] at h₀
  push_cast at h₁
  rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one u])] at h₁
  rw [← seamBump_add_int w u (-⌊u⌋)]
  refine seamBump_eq_zero hw hw' ⟨?_, ?_⟩ <;> push_cast <;> linarith

theorem bumpOffset_add_int (w u : ℝ) (k : ℤ) : bumpOffset w (u + k) = bumpOffset w u := by
  simp [bumpOffset, seamBump_add_int, round_add_intCast, add_sub_add_right_eq_sub]

theorem bumpOffset_of_near {w u : ℝ} {k : ℤ} (hw : 0 < w) (hw' : w ≤ 1 / 4)
    (hu : |u - k| ≤ w) : bumpOffset w u = u - k := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hu
  have hb : seamBump w u = 1 := by
    rw [← seamBump_add_int w u (-k)]
    exact seamBump_eq_one hw hw' (by simpa [← sub_eq_add_neg] using hu)
  have hk : round u = k := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith
  rw [bumpOffset, hb, hk, one_mul]

theorem contDiff_bumpOffset {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 4) :
    ContDiff ℝ ∞ (bumpOffset w) := by
  refine contDiff_iff_contDiffAt.2 fun u₀ => ?_
  rcases eq_or_ne (Int.fract u₀) (1 / 2) with h | h
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    have hu : u₀ - ⌊u₀⌋ = 1 / 2 := h
    filter_upwards [Ioo_mem_nhds (show u₀ - (1 / 2 - 2 * w) < u₀ by linarith)
      (show u₀ < u₀ + (1 / 2 - 2 * w) by linarith)] with u hu'
    rw [bumpOffset, ← seamBump_add_int w u (-⌊u₀⌋),
      seamBump_eq_zero hw hw'.le ⟨by push_cast; linarith [hu'.1], by push_cast; linarith [hu'.2]⟩,
      zero_mul]
  · refine ((contDiff_seamBump w).mul (contDiff_id.sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (f := fun u => seamBump w u * (u - (round u₀ : ℝ))) ?_
    have hf : (⌊u₀ + 1 / 2⌋ : ℝ) < u₀ + 1 / 2 := by
      refine (Int.floor_le _).lt_of_ne fun he => h ?_
      rw [show u₀ = 1 / 2 + ((⌊u₀ + 1 / 2⌋ - 1 : ℤ) : ℝ) by push_cast; linarith,
        Int.fract_add_intCast, Int.fract_eq_self]
      norm_num
    filter_upwards [Ioo_mem_nhds (show (⌊u₀ + 1 / 2⌋ : ℝ) - 1 / 2 < u₀ by linarith)
      (show u₀ < (⌊u₀ + 1 / 2⌋ : ℝ) + 1 / 2 by linarith [Int.lt_floor_add_one (u₀ + 1 / 2)])]
      with u hu
    have e : round u = round u₀ := by
      rw [round_eq, round_eq, Int.floor_eq_iff]
      constructor <;> linarith [hu.1, hu.2]
    rw [bumpOffset, e]

theorem columnDepth_add_int (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ w t x : ℝ) (k : ℤ) :
    columnDepth q t₀ a ρ w (t + k) x = columnDepth q t₀ a ρ w t x := by
  simp only [columnDepth, add_sub_right_comm t (k : ℝ), seamBump_add_int, bumpOffset_add_int]

theorem contDiff_columnDepth (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ : ℝ) {w : ℝ}
    (hw : 0 < w) (hw' : w < 1 / 4) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => columnDepth q t₀ a ρ w p.1 p.2 :=
  ContDiff.sum fun _ _ =>
    ((contDiff_plateau ρ).comp (contDiff_snd.sub contDiff_const)).mul
      ((((contDiff_seamBump w).comp (contDiff_fst.sub contDiff_const)).mul
        (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const)))).add
        (contDiff_const.mul ((contDiff_bumpOffset hw hw').comp (contDiff_fst.sub contDiff_const))))

/-- **Off every column**, across or in time, it is the identity. -/
theorem columnShift_of_far {q : ι → ℂ} {t₀ : ι → ℝ} (a : ι → ℝ × ℝ) {ρ w : ℝ} (r : ℝ)
    (hρ : 0 < ρ) (hw : 0 < w) (hw' : w ≤ 1 / 4) {t : ℝ} {y : ℂ}
    (h : ∀ i, 2 * ρ ≤ |y.re - (q i).re| ∨ ∀ k : ℤ, 2 * w ≤ |t - t₀ i - k|) :
    columnShift q t₀ a ρ w r t y = y := by
  have h0 : columnDepth q t₀ a ρ w t y.re = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h i with hx | ht
    · rw [plateau_eq_zero hρ hx, zero_mul]
    · simp [bumpOffset, seamBump_eq_zero_of_forall hw hw' ht]
  simp [columnShift, h0]

/-- **Near a column the depth loses the affine function**: the columns are to be apart across or
in time. -/
theorem columnShift_near {q : ι → ℂ} {t₀ : ι → ℝ} (a : ι → ℝ × ℝ) {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : 0 < w) (hw' : w ≤ 1 / 4)
    (hq : Pairwise fun i j =>
      3 * ρ ≤ |(q i).re - (q j).re| ∨ ∀ k : ℤ, 3 * w ≤ |t₀ i - t₀ j - k|)
    {i : ι} {t : ℝ} {k : ℤ} {y : ℂ} (hre : |y.re - (q i).re| ≤ ρ) (ht : |t - t₀ i - k| ≤ w) :
    columnShift q t₀ a ρ w 1 t y = ⟨y.re,
      y.im - ((q i).im + (a i).1 * (y.re - (q i).re) + (a i).2 * (t - t₀ i - k))⟩ := by
  have hd : columnDepth q t₀ a ρ w t y.re =
      (q i).im + (a i).1 * (y.re - (q i).re) + (a i).2 * (t - t₀ i - k) := by
    rw [columnDepth, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ i) h]
    · have hb : seamBump w (t - t₀ i) = 1 := by
        rw [← seamBump_add_int w _ (-k)]
        exact seamBump_eq_one hw hw' (by simpa [← sub_eq_add_neg] using ht)
      rw [plateau_eq_one hρ hre, hb, bumpOffset_of_near hw hw' ht]
      ring
    · rcases hq hj with hx | hs
      · rw [plateau_eq_zero hρ, zero_mul]
        linarith [abs_sub_le (q j).re y.re (q i).re, abs_sub_comm y.re (q j).re]
      · have hs' : ∀ l : ℤ, 2 * w ≤ |t - t₀ j - l| := fun l => by
          have := hs (k - l)
          push_cast at this
          rw [show t₀ j - t₀ i - ((k : ℝ) - l) = (t - t₀ i - k) - (t - t₀ j - l) by ring] at this
          linarith [abs_sub (t - t₀ i - k) (t - t₀ j - l)]
        simp [bumpOffset, seamBump_eq_zero_of_forall hw hw' hs']
  simp [columnShift, hd]

/-- **The place across is kept and the depth is translated**, so its order is kept. -/
theorem columnShift_im_lt_iff (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ w r t : ℝ) {y y' : ℂ}
    (h : y.re = y'.re) :
    (columnShift q t₀ a ρ w r t y).im < (columnShift q t₀ a ρ w r t y').im ↔ y.im < y'.im := by
  simp [columnShift, h]

/-- **The correction is an isotopy of space**: its germs at a compact periodic set of points of
the pages off the axis. -/
theorem exists_columnFamily (q : ι → ℂ) (t₀ : ι → ℝ) (a : ι → ℝ × ℝ) (ρ : ℝ) {w : ℝ}
    (hw : 0 < w) (hw' : w < 1 / 4) {K : Set (ℝ × ℂ)}
    (hper : ∀ t z (k : ℤ), (t, z) ∈ K → (t + k, z) ∈ K)
    (hK : IsCompact (K ∩ Icc (0 : ℝ) 1 ×ˢ univ)) (hre : ∀ y ∈ K, y.2.re < n) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Θ ∧ ∀ y ∈ K, ∀ᶠ x in 𝓝 y,
      Θ 1 (spot n x.2 x.1) = spot n (columnShift q t₀ a ρ w 1 x.1 x.2) x.1 := by
  have hD := contDiff_columnDepth q t₀ a ρ hw hw'
  refine exists_pageFamily (n := n) (f := fun r t y => columnShift q t₀ a ρ w r t y)
    (Ω := {y : ℝ × ℂ | y.2.re < n})
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const) (fun y hy => hy)
    (fun t z k h => h) hre hper hK ?_
    (fun r t z k => by simp only [columnShift, columnDepth_add_int])
    (fun y _ => by simp [columnShift]) (fun r _ y hy => hre y hy)
    (fun r _ t z z' _ _ e => ?_) fun r _ y _ => ?_
  · refine ContDiff.contDiffOn ?_
    have hre' : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2.re :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hre'.prodMk
      ((Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_fst.mul (hD.comp ((contDiff_fst.comp contDiff_snd).prodMk hre')))))
  · have h₁ := congrArg Complex.re e
    have h₂ := congrArg Complex.im e
    simp only [columnShift] at h₁ h₂
    rw [h₁] at h₂
    exact Complex.ext h₁ (by linarith)
  · have hG : ContDiff ℝ ∞ (columnDepth q t₀ a ρ w y.1) := by
      simpa only [comp_def] using hD.comp (contDiff_prodMk_right y.1)
    have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp y.2
      ((Complex.reCLM.hasFDerivAt (x := y.2)).prodMk
        ((Complex.imCLM.hasFDerivAt (x := y.2)).fun_sub (((hG.differentiable (by simp)
          y.2.re).hasDerivAt.comp_hasFDerivAt y.2 Complex.reCLM.hasFDerivAt).const_mul r)))
    rw [(hd.congr_of_eventuallyEq (f₁ := columnShift q t₀ a ρ w r y.1) (.of_forall fun z =>
      Complex.ext (by simp [columnShift]) (by simp [columnShift]))).fderiv]
    refine ⟨?_, LinearMap.surjective_of_injective
      (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap) ?_⟩ <;>
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
        ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, sub_apply, smul_apply, smul_eq_mul,
        Complex.reCLM_apply, Complex.imCLM_apply] at hv
      obtain ⟨h₁, h₂⟩ := hv
      exact Complex.ext h₁ (by simpa [h₁] using h₂)

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
