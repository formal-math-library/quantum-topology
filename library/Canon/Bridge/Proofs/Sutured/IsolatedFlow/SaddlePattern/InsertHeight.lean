/-
A height that increases along the field with three saddles in each strip.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Notched

/-!
# The height of the changed field

On the sheet in the side the changed field is the old one except in the middle of the strips,
where it is that of the model.  It is tangent to the sheet, and the old height, glued in each box
to a low enough height of the model, increases along it except at the new saddles.

## Main results

* `Canon.Sutured.SheetFlow.StripFamily.field_cases`
* `Canon.Sutured.SheetFlow.StripFamily.tangent_field`
* `Canon.Sutured.SheetFlow.StripFamily.exists_height`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow.StripFamily

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {G : SheetFlow o P.height s φ} (F : StripFamily G) {ε : ℝ}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **On the sheet in the side the field is the old one or, in the middle of a strip, the
model.** -/
theorem field_cases (hε : F.Fits ε) {x : N} (hx0 : 0 ≤ P.height x) (hx1 : φ x = 1) :
    F.field ε x = G.field x ∨ ∃ z u v, x = (F.strip z).chart (point u v 0) ∧ |u| < 2 * ε ∧
      v ∈ Icc ((F.strip z).bot u) ((F.strip z).top u) := by
  by_cases hreg : ∀ z, x ∉ (F.strip z).region
  · exact Or.inl (F.field_eq hε hreg)
  · push Not at hreg
    obtain ⟨z, p, hp, rfl⟩ := hreg
    obtain ⟨e, hv⟩ := F.coords_of_mem_region hp hx0 hx1
    by_cases hu : |p 0| < 2 * ε
    · exact Or.inr ⟨z, p 0, p 1, by rw [← e], hu,
        hv (by linarith [hε.1, hε.2 z])⟩
    · refine Or.inl ?_
      rw [F.field_apply hε z hp, carryField_apply _ ((F.isStrip z).box_subset hp),
        StripModel.shift_eq_zero_of_le hε.1 (not_lt.1 hu)]
      exact (congrArg (G.field ((F.strip z).chart p) + ·) (map_zero _)).trans (add_zero _)

/-- Between the graphs of a strip the second coordinate is in the margins. -/
theorem mem_margins (z : Fin G.size) {u v : ℝ} (hu : |u| ≤ (F.strip z).width)
    (hv : v ∈ Icc ((F.strip z).bot u) ((F.strip z).top u)) :
    (F.strip z).second - (F.strip z).margin < v ∧ v < (F.strip z).first + (F.strip z).margin := by
  obtain ⟨-, -, ht, hb⟩ := (F.isStrip z).graph u hu
  exact ⟨by linarith [(abs_lt.1 hb).1, hv.1], by linarith [(abs_lt.1 ht).2, hv.2]⟩

/-- The changed field is tangent to the sheet. -/
theorem tangent_field (hφ : P.IsSheet φ) (hε : F.Fits ε) {x : N} (hx0 : 0 ≤ P.height x)
    (hx1 : φ x = 1) : rateAlong (F.field ε) (fun y => (φ y).im) x = 0 := by
  rcases F.field_cases hε hx0 hx1 with h | ⟨z, u, v, rfl, hu, hv⟩
  · rw [rateAlong, h]
    exact G.tangent x hx0 hx1
  · have hu' : |u| < (F.strip z).width := by linarith [hε.1, hε.2 z]
    obtain ⟨hv1, hv2⟩ := F.mem_margins z hu'.le hv
    rw [F.rateAlong_field hε z (by linarith [abs_nonneg u]) hv1.le hv2.le hφ.contMDiff_im,
      StripFamily.model]
    exact (F.isStrip z).fderiv_im_eq_zero hφ hu' hv _ _

variable [T2Space N]

/-- **A height for the changed field.** -/
theorem exists_height (hε : F.Fits ε) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x, 0 ≤ P.height x → φ x = 1 →
      (∀ z k, x ≠ (F.strip z).chart (point (ε * centre k) 0 0)) →
      0 < rateAlong (F.field ε) g x := by
  classical
  have hbound : ∀ z, 0 < StripModel.bound (F.strip z).first (F.strip z).second (F.strip z).margin :=
    fun z => by
      have h1 := le_max_left (F.strip z).first (-(F.strip z).second)
      have h2 := (F.isStrip z).pos
      have h3 := (F.isStrip z).margin.1
      unfold StripModel.bound
      linarith
  choose A hA using fun z => StripModel.exists_weight_height (hbound z)
  set box := fun z => stripBox (F.strip z).first (F.strip z).second (2 * (F.strip z).width)
    (2 * (F.strip z).margin)
  set M : Fin G.size → E3 → ℝ := fun z =>
    StripModel.height (F.strip z).first (F.strip z).second (F.strip z).margin ε (A z)
  have hsub : ∀ z, box z ⊆ (F.strip z).chart.source := fun z => (F.isStrip z).box_subset
  choose C hC using fun z => (isCompact_stripBox (F.strip z).first (F.strip z).second
    (2 * (F.strip z).width) (2 * (F.strip z).margin)).exists_bound_of_continuousOn
      ((StripModel.contDiff_height.continuous.continuousOn.sub
        (((F.isStrip z).toIsBranchChart.contDiffOn_comp G.contMDiff_height).continuousOn.mono
          (hsub z))) : ContinuousOn (fun p => M z p - G.height ((F.strip z).chart p)) (box z))
  set w : Fin G.size → E3 → ℝ := fun z =>
    StripModel.glue (F.strip z).first (F.strip z).second (F.strip z).width (F.strip z).margin
  set D : Fin G.size → E3 → ℝ := fun z p => M z p - C z - G.height ((F.strip z).chart p)
  have hD : ∀ z, ∀ p ∈ box z, D z p ≤ 0 := fun z p hp => by
    have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC z p hp))
    simp only [Pi.sub_apply] at this
    simp only [D, M]
    linarith
  have hw0 : ∀ z, ∀ p ∉ box z, w z p * D z p = 0 := fun z p hp => by
    rw [show w z p = 0 from StripModel.glue_eq_zero (F.isStrip z).width_pos
      (F.isStrip z).margin.1 (Or.inr hp), zero_mul]
  have hDs : ∀ z, ContDiffOn ℝ ∞ (D z) (F.strip z).chart.source := fun z =>
    (StripModel.contDiff_height.contDiffOn.sub contDiffOn_const).sub
      ((F.isStrip z).toIsBranchChart.contDiffOn_comp G.contMDiff_height)
  set f : Fin G.size → N → ℝ := fun z => carryFun (F.strip z).chart fun p => w z p * D z p
  have hf : ∀ z, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f z) := fun z =>
    contMDiff_carryFun (F.isStrip z).mem_atlas (isCompact_stripBox _ _ _ _) (hsub z)
      (StripModel.contDiff_glue.contDiffOn.mul (hDs z)) (hw0 z)
  refine ⟨fun y => G.height y + ∑ z, f z y, G.contMDiff_height.add (contMDiff_finsetSum fun z _ =>
    hf z), fun x hx0 hx1 hne => ?_⟩
  -- the other strips do not count
  have hclosed : ∀ z, IsClosed (F.strip z).region := fun z =>
    isClosed_image_of_isCompact (isCompact_stripBox _ _ _ _) (hsub z)
  have hoff : ∀ z, x ∉ (F.strip z).region → f z =ᶠ[𝓝 x] fun _ => 0 := fun z hz => by
    filter_upwards [(hclosed z).isOpen_compl.mem_nhds hz] with y hy
    exact carryFun_eq_zero (hw0 z) hy
  by_cases hreg : ∀ z, x ∉ (F.strip z).region
  · have hev : (fun y => G.height y + ∑ z, f z y) =ᶠ[𝓝 x] G.height := by
      filter_upwards [eventually_all.2 fun z => hoff z (hreg z)] with y hy
      rw [Finset.sum_eq_zero fun z _ => hy z, add_zero]
    rw [rateAlong, hev.mfderiv_eq, F.field_eq hε hreg]
    refine G.increases x hx0 hx1 ?_
    rintro ⟨z, rfl⟩
    have S := F.isStrip z
    exact hreg z ⟨point 0 0 0, ⟨by simp [S.width_pos.le],
      by simp only [point_one]; linarith [S.margin.1, S.neg],
      by simp only [point_one]; linarith [S.margin.1, S.pos], by simp [S.width_pos.le]⟩, S.map_zero⟩
  push Not at hreg
  obtain ⟨z, p, hp, rfl⟩ := hreg
  have S := F.isStrip z
  set Φ := (F.strip z).chart
  have hps := hsub z hp
  obtain ⟨e, hv⟩ := F.coords_of_mem_region hp hx0 hx1
  -- the height near `p` in the strip
  have hev : (fun q => G.height (Φ q) + ∑ z', f z' (Φ q)) =ᶠ[𝓝 p]
      fun q => G.height (Φ q) + w z q * D z q := by
    filter_upwards [Φ.open_source.mem_nhds hps, (Φ.continuousAt hps).eventually
      (eventually_all.2 fun z' => show ∀ᶠ y in 𝓝 (Φ p), z' = z ∨ f z' y = 0 from by
        by_cases hz : z' = z
        · exact Eventually.of_forall fun _ => Or.inl hz
        · exact (hoff z' fun hz' => Set.disjoint_left.1 (F.disjoint hz) hz' ⟨p, hp, rfl⟩).mono
            fun _ => Or.inr)] with q hq hq'
    rw [Finset.sum_eq_single z (fun z' _ hne' => (hq' z').resolve_left hne') (by simp)]
    exact congrArg (_ + ·) (carryFun_apply _ hq)
  have hgd : DifferentiableAt ℝ (fun q => G.height (Φ q)) p :=
    ((S.toIsBranchChart.contDiffOn_comp G.contMDiff_height).differentiableOn (by simp)
      ).differentiableAt (Φ.open_source.mem_nhds hps)
  have hMd : DifferentiableAt ℝ (M z) p := (StripModel.contDiff_height.differentiable (by simp)) p
  have hwd : DifferentiableAt ℝ (w z) p := (StripModel.contDiff_glue.differentiable (by simp)) p
  have hDd : HasFDerivAt (D z) (fderiv ℝ (M z) p - fderiv ℝ (fun q => G.height (Φ q)) p) p :=
    (hMd.hasFDerivAt.sub_const (C z)).fun_sub hgd.hasFDerivAt
  -- the direction of the field
  obtain ⟨V, hV, hsmall, hbig⟩ : ∃ V : E3,
      rateAlong (F.field ε) (fun y => G.height y + ∑ z, f z y) (Φ p) =
        fderiv ℝ (fun q => G.height (Φ q) + w z q * D z q) p V ∧
      (|p 0| < 2 * ε → V = F.model z ε (p 0) (p 1)) ∧
      (2 * ε ≤ |p 0| → V = point (p 0) (-(p 1)) 0) := by
    refine ⟨point (p 0) (-(p 1)) 0 + StripModel.shift (F.strip z).first (F.strip z).second
      (F.strip z).width (F.strip z).margin ε p, ?_, fun hu => ?_, fun hu => ?_⟩
    · rw [← hev.fderiv_eq, rateAlong, F.field_apply hε z hp, carryField_apply _ hps,
        S.toIsBranchChart.fderiv_comp (g := fun y => G.height y + ∑ z, f z y)
          (G.contMDiff_height.add (contMDiff_finsetSum fun z _ => hf z)) hps]
      congr 1
      rw [← S.field_eq p hps (by rw [e]; rfl)]
      exact (map_add _ _ _).symm
    · obtain ⟨h1, h2⟩ := F.mem_margins z (by linarith [hε.1, hε.2 z])
        (hv (by linarith [hε.1, hε.2 z]))
      rw [StripModel.shift_add S.width_pos S.margin.1 h1.le h2.le (by rw [e]; rfl)]
      rfl
    · rw [StripModel.shift_eq_zero_of_le hε.1 hu, add_zero]
  rw [hV, (hgd.hasFDerivAt.fun_add (hwd.hasFDerivAt.fun_mul hDd)).fderiv]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  have hne' : ¬((p 0 = 0 ∨ p 0 = ε ∨ p 0 = -ε) ∧ p 1 = 0) := by
    rintro ⟨h0, h1⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, p 0 = ε * centre k := by
      rcases h0 with h0 | h0 | h0
      · exact ⟨1, by simp [centre, h0]⟩
      · exact ⟨2, by simp [centre, h0]; ring⟩
      · exact ⟨0, by simp [centre, h0]⟩
    exact hne z k (congrArg Φ (by rw [e, hk, h1]))
  have hold : 2 * ε ≤ |p 0| → 0 < fderiv ℝ (fun q => G.height (Φ q)) p (point (p 0) (-(p 1)) 0) :=
    fun hu => by
      rw [S.toIsBranchChart.fderiv_comp G.contMDiff_height hps, S.field_eq p hps (by rw [e]; rfl)]
      refine G.increases _ hx0 hx1 ?_
      rintro ⟨z', hz'⟩
      by_cases h : z' = z
      · subst h
        have := Φ.injOn hps (S.segment_subset 0 ⟨S.neg.le, S.pos.le⟩)
          (hz'.symm.trans S.map_zero.symm)
        rw [this] at hu
        simp only [point_zero, abs_zero] at hu
        linarith [hε.1]
      · refine Set.disjoint_left.1 (F.disjoint h) ?_ ⟨p, hp, rfl⟩
        exact ⟨point 0 0 0, ⟨by simp [(F.isStrip z').width_pos.le],
          by simp only [point_one]; linarith [(F.isStrip z').margin.1, (F.isStrip z').neg],
          by simp only [point_one]; linarith [(F.isStrip z').margin.1, (F.isStrip z').pos],
          by simp [(F.isStrip z').width_pos.le]⟩, (F.isStrip z').map_zero.trans hz'⟩
  by_cases hu : |p 0| < (F.strip z).width
  · obtain ⟨hv1, hv2⟩ := F.mem_margins z hu.le (hv hu.le)
    have hbd : |p 1| ≤
        StripModel.bound (F.strip z).first (F.strip z).second (F.strip z).margin := by
      unfold StripModel.bound
      rw [abs_le]
      constructor <;> linarith [le_max_left (F.strip z).first (-(F.strip z).second),
        le_max_right (F.strip z).first (-(F.strip z).second)]
    have hinc := hA z ε hε.1 p hbd hne'
    rcases lt_or_ge |p 0| (2 * ε) with hin | hout
    · -- in the middle the height is that of the model
      have hw1 : w z =ᶠ[𝓝 p] fun _ => 1 := by
        have hc := fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
        have h1 : ∀ᶠ q in 𝓝 p, |q 0| ≤ (F.strip z).width / 2 ∧
            (F.strip z).second - (F.strip z).margin ≤ q 1 ∧
            q 1 ≤ (F.strip z).first + (F.strip z).margin ∧ |q 2| ≤ (F.strip z).width := by
          refine Filter.Eventually.and ((hc 0).abs.continuousAt.preimage_mem_nhds
            (Iic_mem_nhds (by linarith [hε.2 z]))) (Filter.Eventually.and
              ((hc 1).continuousAt.preimage_mem_nhds (Ici_mem_nhds hv1)) (Filter.Eventually.and
                ((hc 1).continuousAt.preimage_mem_nhds (Iic_mem_nhds hv2))
                ((hc 2).abs.continuousAt.preimage_mem_nhds (Iic_mem_nhds ?_))))
          rw [e]
          simp [S.width_pos]
        filter_upwards [h1] with q ⟨a1, a2, a3, a4⟩
        exact StripModel.glue_eq_one S.width_pos S.margin.1 a1 a2 a3 a4
      rw [hw1.self_of_nhds, hw1.fderiv_eq, fderiv_fun_const, hsmall hin]
      simp only [Pi.zero_apply, zero_apply, mul_zero, add_zero, one_mul]
      rw [add_sub_cancel]
      exact hinc
    · -- between, the weight falls and the glued height is below
      rw [hbig hout]
      have e1 : point (ε * StripModel.speed (p 0 / ε))
          (StripModel.lift (3 * StripModel.bound (F.strip z).first (F.strip z).second
            (F.strip z).margin) (p 0 / ε) - p 1) 0 = point (p 0) (-(p 1)) 0 := by
        rw [← StripModel.shift_add S.width_pos S.margin.1 hv1.le hv2.le (by rw [e]; rfl),
          StripModel.shift_eq_zero_of_le hε.1 hout, add_zero]
      rw [e1] at hinc
      obtain ⟨hw1, hw2⟩ := StripModel.glue_mem (a := (F.strip z).first)
        (b := (F.strip z).second) (σ := (F.strip z).width) (δ := (F.strip z).margin) p
      have hfall := StripModel.fderiv_glue_nonpos (a := (F.strip z).first)
        (b := (F.strip z).second) S.width_pos S.margin.1 hv1 hv2 (by rw [e]; rfl) (p 0) (-(p 1))
        zero_le_one (one_mul (p 0)).symm
      have h3 := mul_nonneg_of_nonpos_of_nonpos hfall (hD z p hp)
      have h4 := hold hout
      rcases hw1.lt_or_eq with hw | hw
      · nlinarith [mul_pos hw hinc, mul_nonneg (sub_nonneg.2 hw2) h4.le]
      · rw [show w z p = 0 from hw.symm]
        nlinarith
  · -- outside the width the weight is least
    have hw : w z p = 0 :=
      StripModel.glue_eq_zero S.width_pos S.margin.1 (Or.inl (not_lt.1 hu))
    have hmin : IsLocalMin (w z) p := Eventually.of_forall fun q =>
      hw.trans_le (StripModel.glue_mem q).1
    have hout : 2 * ε ≤ |p 0| := by linarith [not_lt.1 hu, hε.2 z, hε.1]
    rw [hw, hmin.fderiv_eq_zero, hbig hout]
    simp only [zero_apply, mul_zero, add_zero, zero_mul]
    exact hold hout

end Canon.Sutured.SheetFlow.StripFamily
