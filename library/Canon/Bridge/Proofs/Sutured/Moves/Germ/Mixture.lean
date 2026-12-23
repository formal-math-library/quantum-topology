/-
A height changed near the boundary to the common one, with the same sides.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Height
import Canon.Sutured.Diagram
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mixing a height with the common one

Let a height increase along a field and have, near the boundary, the sign of the coordinate across
the annuli.  Scaled down, it is mixed with the steep height by a function of the weighted depth
that varies slowly on a logarithmic scale.  The result is the steep height near the boundary,
increases along the field and has everywhere the sign of the first height.

## Main definitions

* `Sutured.Moves.logCut b N`: one near zero, zero beyond `b`, slowly varying in between.

## Main results

* `Sutured.Moves.SideCollar.eventually_height_sign`
* `Sutured.Moves.SideCollar.exists_mixture`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Moves

open Manifold (halfLineCoord halfLineMk)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- One up to `b * exp (-N)`, zero from `b` on, and in between a function of the logarithm. -/
def logCut (b N s : ℝ) : ℝ := if s ≤ 0 then 1 else Real.smoothTransition (Real.log (b / s) / N)

section LogCut

variable {b N : ℝ} (hb : 0 < b) (hN : 0 < N)
include hb hN

theorem logCut_eq_one {s : ℝ} (hs : s ≤ b * Real.exp (-N)) : logCut b N s = 1 := by
  by_cases h : s ≤ 0
  · exact if_pos h
  rw [logCut, if_neg h]
  refine Real.smoothTransition.one_of_one_le ((one_le_div hN).2 ?_)
  rw [Real.le_log_iff_exp_le (div_pos hb (not_le.1 h)), le_div_iff₀ (not_le.1 h)]
  calc Real.exp N * s ≤ Real.exp N * (b * Real.exp (-N)) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = b := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem logCut_eq_zero {s : ℝ} (hs : b ≤ s) : logCut b N s = 0 := by
  rw [logCut, if_neg (by linarith)]
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hN.le)
  exact Real.log_nonpos (div_nonneg hb.le (hb.le.trans hs)) ((div_le_one (hb.trans_le hs)).2 hs)

omit hb hN in
theorem logCut_mem_Icc (b N s : ℝ) : logCut b N s ∈ Icc (0 : ℝ) 1 := by
  unfold logCut
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_logCut : ContDiff ℝ ∞ (logCut b N) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s (b * Real.exp (-N)) with h | h
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun u hu => logCut_eq_one hb hN hu.le)
  · have hs : 0 < s := (mul_pos hb (Real.exp_pos _)).trans_le h
    refine (Real.smoothTransition.contDiffAt.comp s
      (((contDiffAt_const.div contDiffAt_id hs.ne').log (div_pos hb hs).ne').div_const N)
        ).congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun u hu => ?_)
    simp [logCut, not_le.2 hu]

/-- The derivative is not positive, and times the variable it is at most a bound of the
transition divided by `N`. -/
theorem deriv_logCut {B : ℝ} (hB : ∀ u, |deriv Real.smoothTransition u| ≤ B) {s : ℝ} :
    deriv (logCut b N) s ≤ 0 ∧ |deriv (logCut b N) s * s| ≤ B / N := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases le_or_gt s 0 with hs | hs
  · have h0 : deriv (logCut b N) s = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
        ((gt_mem_nhds (hs.trans_lt (mul_pos hb (Real.exp_pos _)))).mono fun u hu =>
          logCut_eq_one hb hN hu.le), deriv_const]
    rw [h0, zero_mul, abs_zero]
    exact ⟨le_rfl, div_nonneg hB0 hN.le⟩
  · have hin : HasDerivAt (fun u => Real.log (b / u) / N) (-(1 / (s * N))) s := by
      refine (((((hasDerivAt_inv hs.ne').const_mul b)).log
        (mul_ne_zero hb.ne' (inv_ne_zero hs.ne'))).div_const N).congr_deriv ?_
      field_simp
    have hd : HasDerivAt (logCut b N)
        (deriv Real.smoothTransition (Real.log (b / s) / N) * -(1 / (s * N))) s := by
      refine ((((Real.smoothTransition.contDiff (n := 1)).differentiable
        (by simp)) _).hasDerivAt.comp s hin).congr_of_eventuallyEq
          ((lt_mem_nhds hs).mono fun u hu => ?_)
      simp [logCut, not_le.2 hu]
    rw [hd.deriv]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
      (by simp only [neg_nonpos]; positivity), ?_⟩
    rw [show deriv Real.smoothTransition (Real.log (b / s) / N) * -(1 / (s * N)) * s =
        -(deriv Real.smoothTransition (Real.log (b / s) / N) / N) by field_simp,
      abs_neg, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (hB _) hN.le

end LogCut

/-- The derivative of the smooth transition is bounded. -/
theorem exists_bound_deriv_smoothTransition : ∃ B, ∀ u, |deriv Real.smoothTransition u| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max B 0, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · exact (hB u hu).trans (le_max_left _ _)
  · suffices deriv Real.smoothTransition u = 0 by simp [this]
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
        ((gt_mem_nhds h).mono fun v hv => Real.smoothTransition.zero_of_nonpos hv.le), deriv_const]
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
        ((lt_mem_nhds h).mono fun v hv => Real.smoothTransition.one_of_one_le hv.le), deriv_const]

namespace SideCollar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (C : SideCollar γ) {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {κ : ℝ}

/-- Near the boundary the steep height has the sign of the coordinate. -/
theorem eventually_height_sign (κ : ℝ) : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M),
    (C.height κ q < 0 ↔ C.coord q < 0) ∧ (C.height κ q = 0 ↔ C.coord q = 0) := by
  have hdc : Continuous fun a : ℝ × ℝ => fderiv ℝ (steepHeight κ) a ((0, 1) : ℝ × ℝ) :=
    ((contDiff_steepHeight κ).continuous_fderiv (by simp)).clm_apply continuous_const
  have hd0 : 0 < fderiv ℝ (steepHeight κ) ((0, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) := by
    rw [fderiv_steepHeight_apply]
    simpa using Profile.deriv_rise_pos (t := 0) (by norm_num) (by norm_num)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hdc.continuousAt.eventually (lt_mem_nhds hd0))
  have hmono : ∀ x, |x| < η → StrictMonoOn (fun t => steepHeight κ (x, t)) (Ioo (-η) η) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      ((contDiff_steepHeight κ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun t ht => ?_
    rw [interior_Ioo] at ht
    have hd : HasDerivAt (fun s => steepHeight κ (x, s))
        (fderiv ℝ (steepHeight κ) (x, t) ((0, 1) : ℝ × ℝ)) t :=
      (((contDiff_steepHeight κ).differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    rw [hd.deriv]
    refine hball ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨hx, abs_lt.2 ht⟩
  have hcT := C.contMDiff_coord.continuous
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 3).boundary M, (y : M) = q := ⟨⟨q, hq⟩, rfl⟩
  by_cases h0 : C.coordinate y = 0
  · have hT0 : |C.coord y| < η := by rw [C.coord_boundary, h0, abs_zero]; exact hη
    have hX0 : |C.depth y| < η := by rw [C.depth_boundary, abs_zero]; exact hη
    filter_upwards [C.cutoff_eventuallyEq_one one_pos (C.boundary_subset_strip (by norm_num) y.2),
      hcT.abs.continuousAt.eventually (gt_mem_nhds hT0),
      C.contMDiff_depth.continuous.abs.continuousAt.eventually (gt_mem_nhds hX0)] with q hq hqT hqX
    have hz : steepHeight κ (C.depth q, 0) = 0 := by simp [steepHeight, Profile.rise_zero]
    have hm := hmono _ hqX
    have ht : C.coord q ∈ Ioo (-η) η := abs_lt.1 hqT
    have h0η : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
    rw [height, hq, one_mul]
    constructor
    · conv_lhs => rw [← hz]
      exact hm.lt_iff_lt ht h0η
    · conv_lhs => rw [← hz]
      exact hm.injOn.eq_iff ht h0η
  · have hg : C.height κ y = Profile.rise (C.coordinate y) := C.height_boundary κ y
    have hr0 := Profile.rise_zero
    rcases lt_or_gt_of_ne h0 with h | h
    · have h1 : C.height κ y < 0 := by
        rw [hg]
        rcases le_or_gt (C.coordinate y) (-1) with h' | h'
        · rw [Profile.rise_of_le h']; norm_num
        · rw [← hr0]
          exact strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
            Profile.contDiff_rise.continuous.continuousOn
            (fun t ht => by rw [interior_Icc] at ht; exact Profile.deriv_rise_pos ht.1 ht.2)
            ⟨h'.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
      filter_upwards [(C.contMDiff_height κ).continuous.continuousAt.eventually (gt_mem_nhds h1),
        hcT.continuousAt.eventually (gt_mem_nhds (show C.coord y < 0 by rwa [C.coord_boundary]))]
        with q hq1 hq2
      exact ⟨iff_of_true hq1 hq2, iff_of_false hq1.ne hq2.ne⟩
    · have h1 : 0 < C.height κ y := by
        rw [hg]
        rcases le_or_gt 1 (C.coordinate y) with h' | h'
        · rw [Profile.rise_of_ge h']; norm_num
        · rw [← hr0]
          exact strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
            Profile.contDiff_rise.continuous.continuousOn
            (fun t ht => by rw [interior_Icc] at ht; exact Profile.deriv_rise_pos ht.1 ht.2)
            ⟨by norm_num, by norm_num⟩ ⟨by linarith, h'.le⟩ h
      filter_upwards [(C.contMDiff_height κ).continuous.continuousAt.eventually (lt_mem_nhds h1),
        hcT.continuousAt.eventually (lt_mem_nhds (show 0 < C.coord y by rwa [C.coord_boundary]))]
        with q hq1 hq2
      exact ⟨iff_of_false hq1.asymm hq2.asymm, iff_of_false hq1.ne' hq2.ne'⟩

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate of a function mixed with another. -/
theorem rate_mix {χ u v : M → ℝ} (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ v) (c : ℝ) (q : M) :
    rate w (fun q => χ q * u q + (1 - χ q) * (c * v q)) q =
      rate w χ q * (u q - c * v q) + (χ q * rate w u q + (1 - χ q) * (c * rate w v q)) := by
  have h1 : rate w (fun q => u q - c * v q) q = rate w u q - c * rate w v q := by
    have k : HasFDerivAt (fun a : ℝ × ℝ => a.1 - c * a.2) _ (u q, v q) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (u q, v q))).sub ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u q, v q))).const_mul c)
    rw [rate_comp₂ (F := fun a => a.1 - c * a.2) (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
      hu hv, k.fderiv]
    simp
  have h2 : rate w (fun q => χ q * (u q - c * v q)) q =
      χ q * (rate w u q - c * rate w v q) + (u q - c * v q) * rate w χ q := by
    have k : HasFDerivAt (fun a : ℝ × ℝ => a.1 * a.2) _ (χ q, u q - c * v q) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (χ q, u q - c * v q))).mul
        (hasFDerivAt_snd (𝕜 := ℝ))
    rw [rate_comp₂ (F := fun a => a.1 * a.2) (contDiff_fst.mul contDiff_snd) hχ
      (v := fun q => u q - c * v q) (hu.sub (contMDiff_const.mul hv)), k.fderiv, ← h1]
    simp
  have k : HasFDerivAt (fun a : ℝ × ℝ => a.1 + c * a.2) _ (χ q * (u q - c * v q), v q) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (χ q * (u q - c * v q), v q))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (χ q * (u q - c * v q), v q))).const_mul c)
  rw [show (fun q => χ q * u q + (1 - χ q) * (c * v q)) =
      fun q => (fun q => χ q * (u q - c * v q)) q + c * v q by funext q; ring,
    rate_comp₂ (F := fun a => a.1 + c * a.2) (contDiff_fst.add (contDiff_const.mul contDiff_snd))
      (u := fun q => χ q * (u q - c * v q)) (hχ.mul (hu.sub (contMDiff_const.mul hv))) hv,
    k.fderiv, h2]
  simp
  ring

variable (hT : γ.tori = ∅) (hbv : ∀ q, γ.IsBoundaryVector q (w q))
  (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
include C hT hbv hw

/-- A field with the boundary condition has no zero near the boundary. -/
theorem eventually_ne_zero : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), w q ≠ 0 := by
  have hy : ∀ y : (𝓡∂ 3).boundary M, rate w C.depth y ≠ 0 ∨ rate w C.coord y ≠ 0 := fun y => by
    rcases C.rate_cases hT hbv y with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    exacts [Or.inl h.ne, Or.inl h.ne', Or.inr h.ne']
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  have key : ∀ φ : M → ℝ, ∀ r : M, w r = 0 → rate w φ r = 0 := fun φ r hr => by
    rw [rate, hr]
    exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ r).map_zero
  rcases hy ⟨q, hq⟩ with h | h
  · exact ((contMDiff_rate hw C.contMDiff_depth).continuous.continuousAt.eventually_ne h).mono
      fun r hr h0 => hr (key _ r h0)
  · exact ((contMDiff_rate hw C.contMDiff_coord).continuous.continuousAt.eventually_ne h).mono
      fun r hr h0 => hr (key _ r h0)

/-- **Mixing.**  A height that increases along the field and has near the boundary the sign of the
coordinate becomes one that equals the steep height there and has everywhere the same sign. -/
theorem exists_mixture (hκ : C.IsSteep w κ) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hI : ∀ q, |f q| ≤ 1)
    (hinc : IncreasesAlong w f γ.edges)
    (hsgn : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M),
      (f q < 0 ↔ C.coord q < 0) ∧ (f q = 0 ↔ C.coord q = 0)) :
    ∃ f₁ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₁ ∧
      f₁ =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] C.height κ ∧ (∀ q, |f₁ q| ≤ 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, |f₁ q| < 1) ∧ IncreasesAlong w f₁ γ.edges ∧
      ∀ q, (f₁ q < 0 ↔ f q < 0) ∧ (f₁ q = 0 ↔ f q = 0) := by
  have hcT := C.contMDiff_coord.continuous
  have hcg := (C.contMDiff_height κ).continuous
  -- away from the middle the height is away from zero
  set c₀ := min (Profile.rise (1 / 2)) (-Profile.rise (-(1 / 2))) / 2
  have hrise : StrictMonoOn Profile.rise (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Profile.contDiff_rise.continuous.continuousOn
      fun t ht => by rw [interior_Icc] at ht; exact Profile.deriv_rise_pos ht.1 ht.2
  have hc₀ : 0 < c₀ := by
    have h1 := hrise (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num) (show (1 / 2 : ℝ) ∈ Icc (-1) 1 by
      norm_num) (by norm_num)
    have h2 := hrise (show (-(1 / 2) : ℝ) ∈ Icc (-1) 1 by norm_num)
      (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num) (by norm_num)
    rw [Profile.rise_zero] at h1 h2
    exact half_pos (lt_min h1 (by linarith))
  have hside : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), 1 / 2 ≤ |C.coord q| → c₀ ≤ |C.height κ q| := by
    refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    rcases lt_or_ge |C.coord q| (1 / 2) with h | h
    · exact (hcT.abs.continuousAt.eventually (gt_mem_nhds h)).mono fun r hr h' =>
        absurd h' (not_le.2 hr)
    · have hv : c₀ < |C.height κ q| := by
        rw [show C.height κ q = _ from C.height_boundary κ ⟨q, hq⟩]
        rw [show C.coord q = _ from C.coord_boundary ⟨q, hq⟩] at h
        have hc2 : c₀ * 2 = min (Profile.rise (1 / 2)) (-Profile.rise (-(1 / 2))) :=
          div_mul_cancel₀ _ two_ne_zero
        rcases le_abs.1 h with h' | h'
        · refine lt_of_lt_of_le ?_ (le_abs_self _)
          linarith [min_le_left (Profile.rise (1 / 2)) (-Profile.rise (-(1 / 2))),
            Profile.monotone_rise h']
        · refine lt_of_lt_of_le ?_ (neg_le_abs _)
          linarith [min_le_right (Profile.rise (1 / 2)) (-Profile.rise (-(1 / 2))),
            Profile.monotone_rise (show C.coordinate ⟨q, hq⟩ ≤ -(1 / 2) by linarith)]
      exact (hcg.abs.continuousAt.eventually (lt_mem_nhds hv)).mono fun r hr _ => hr.le
  -- in the middle both heights increase at a definite rate
  obtain ⟨c₁, hc₁, hmid⟩ : ∃ c₁ > 0, ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M),
      |C.coord q| ≤ 1 / 2 → c₁ ≤ rate w f q ∧ c₁ ≤ rate w (C.height κ) q := by
    have := compactSpace_boundary (M := M)
    set A : Set ((𝓡∂ 3).boundary M) := {y | |C.coordinate y| ≤ 1 / 2}
    have hA : IsCompact A :=
      (isClosed_le C.contMDiff_coordinate.continuous.abs continuous_const).isCompact
    have hgp := (IsSteep.eventually_rate_height_pos C hT hbv hw hκ).self_of_nhdsSet
    have hne := (C.eventually_ne_zero hT hbv hw).self_of_nhdsSet
    have hpos : ∀ y ∈ A, 0 < min (rate w f (y : M)) (rate w (C.height κ) (y : M)) := by
      intro y (hy : |C.coordinate y| ≤ 1 / 2)
      have he : (y : M) ∉ γ.edges := by
        rintro ⟨i, z, h | h⟩
        · obtain rfl : y = γ.collarToBoundary i (z, -1) := Subtype.ext h
          rw [C.coordinate_collar, Profile.saturate_of_abs_le (by norm_num)] at hy
          norm_num at hy
        · obtain rfl : y = γ.collarToBoundary i (z, 1) := Subtype.ext h
          rw [C.coordinate_collar, Profile.saturate_of_abs_le (by norm_num)] at hy
          norm_num at hy
      exact lt_min (hinc _ he (hne _ y.2)) (hgp _ y.2 he)
    have hcont : Continuous fun y : (𝓡∂ 3).boundary M =>
        min (rate w f (y : M)) (rate w (C.height κ) (y : M)) :=
      ((contMDiff_rate hw hf).continuous.comp continuous_subtype_val).min
        ((contMDiff_rate hw (C.contMDiff_height κ)).continuous.comp continuous_subtype_val)
    obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ y ∈ A,
        c ≤ min (rate w f (y : M)) (rate w (C.height κ) (y : M)) := by
      rcases A.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := hA.exists_isMinOn h hcont.continuousOn
        exact ⟨_, hpos y₀ hy₀, fun y hy => hmin hy⟩
    refine ⟨c / 2, half_pos hc, eventually_nhdsSet_iff_forall.2 fun q hq => ?_⟩
    rcases lt_or_ge (1 / 2) |C.coord q| with h | h
    · exact (hcT.abs.continuousAt.eventually (lt_mem_nhds h)).mono fun r hr h' =>
        absurd h' (not_le.2 hr)
    · rw [show C.coord q = _ from C.coord_boundary ⟨q, hq⟩] at h
      have h2 := hcle ⟨q, hq⟩ h
      filter_upwards [(contMDiff_rate hw hf).continuous.continuousAt.eventually
          (lt_mem_nhds (show c / 2 < rate w f q by linarith [h2.trans (min_le_left _ _)])),
        (contMDiff_rate hw (C.contMDiff_height κ)).continuous.continuousAt.eventually
          (lt_mem_nhds (show c / 2 < rate w (C.height κ) q by
            linarith [h2.trans (min_le_right _ _)]))] with r hr1 hr2
      exact fun _ => ⟨hr1.le, hr2.le⟩
  obtain ⟨K, hK⟩ := IsSteep.exists_abs_rate_le C hT hbv hw hκ
  obtain ⟨δ₀, hδ₀, hall⟩ := C.exists_strip (((((((C.eventually_height_sign κ).and hsgn).and
    hside).and hmid).and (IsSteep.eventually_rate_height_pos C hT hbv hw hκ)).and
    (IsSteep.eventually_coord_mul_rate_nonpos C hT hbv hw hκ)).and
    hK)
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδall : ∀ q ∈ C.strip δ, q ∈ C.strip δ₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, lt_of_lt_of_le (show halfLineCoord p.1 < δ from hp) (min_le_left δ₀ (1 / 2)), rfl⟩
  -- the parameters
  set ε := min (c₀ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hc₀) (by norm_num)
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hcT.continuousOn
  set b := δ / 4 * edgeWeight κ (max R 0)
  have hb : 0 < b := mul_pos (by positivity) (Real.exp_pos _)
  obtain ⟨B, hB⟩ := exists_bound_deriv_smoothTransition
  set N := 4 * (B * max K 0) / (ε * c₁) + 1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hN : 0 < N := by positivity
  have hNb : B / N * max K 0 * 2 < ε * c₁ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hN]
    have : ε * c₁ * N = 4 * (B * max K 0) + ε * c₁ := by simp only [N]; field_simp
    nlinarith [mul_pos hε hc₁, mul_nonneg hB0 (le_max_right K 0)]
  set u := C.weightedDepth κ
  have hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u := C.contMDiff_weightedDepth κ
  set χ : M → ℝ := fun q => C.cutoff δ q * logCut b N (u q)
  have hlc := contDiff_logCut hb hN
  have hχs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ :=
    (C.contMDiff_cutoff hδ).mul (hlc.contMDiff.comp hu)
  have hχ01 : ∀ q, χ q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨mul_nonneg (C.cutoff_mem_Icc δ q).1 (logCut_mem_Icc _ _ _).1,
      mul_le_one₀ (C.cutoff_mem_Icc δ q).2 (logCut_mem_Icc _ _ _).1 (logCut_mem_Icc _ _ _).2⟩
  -- outside the thin strip the mixture is the scaled height
  have hout : ∀ q ∉ C.strip (δ / 2), χ =ᶠ[𝓝 q] fun _ => 0 := by
    intro q hq
    by_cases h2 : q ∈ C.strip 2
    · obtain ⟨p, hp, rfl⟩ := h2
      have hx : δ / 2 ≤ halfLineCoord p.1 := not_lt.1 fun h => hq ⟨p, h, rfl⟩
      have hub : b < u (C.collar p) := by
        have hw1 : edgeWeight κ (max R 0) ≤ edgeWeight κ (C.coord (C.collar p)) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : |C.coord (C.collar p)| ≤ max R 0 := (hR _ (mem_univ _)).trans (le_max_left _ _)
          have h2 : C.coord (C.collar p) ^ 2 ≤ max R 0 ^ 2 :=
            sq_le_sq.2 (h1.trans (le_abs_self _))
          nlinarith [hκ.1]
        have hx' : C.depth (C.collar p) = halfLineCoord p.1 := C.depth_apply (le_of_lt hp)
        calc b < δ / 2 * edgeWeight κ (max R 0) :=
              mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
          _ ≤ u (C.collar p) := by
              show _ ≤ C.depth _ * _
              rw [hx']
              exact mul_le_mul hx hw1 (Real.exp_pos _).le (by linarith)
      exact (hu.continuous.continuousAt.eventually (lt_mem_nhds hub)).mono fun r hr => by
        simp [χ, logCut_eq_zero hb hN hr.le]
    · have := compactSpace_boundary (M := M)
      have hcl : IsClosed (C.collar '' ((halfLineMk '' Icc 0 δ) ×ˢ univ)) :=
        ((isCompact_slab δ).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
      have hnot : q ∉ C.collar '' ((halfLineMk '' Icc 0 δ) ×ˢ univ) := by
        rintro ⟨p, ⟨⟨s, hs, hsp⟩, -⟩, rfl⟩
        refine h2 ⟨p, ?_, rfl⟩
        show halfLineCoord p.1 < 2
        rw [← hsp, Manifold.halfLineCoord_mk_of_nonneg hs.1]
        linarith [hs.2, min_le_right δ₀ (1 / 2)]
      filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with r hr
      suffices C.cutoff δ r = 0 by simp [χ, this]
      by_cases hrr : r ∈ range C.collar
      · obtain ⟨p, rfl⟩ := hrr
        rw [cutoff, lift_apply]
        exact depthBump_eq_zero hδ (not_lt.1 fun h => hr ⟨p, mem_slab h.le, rfl⟩)
      · rw [cutoff, lift_of_notMem C _ hrr]
  have hin : ∀ q ∈ C.strip (δ / 2), χ =ᶠ[𝓝 q] fun r => logCut b N (u r) := fun q hq =>
    (C.cutoff_eventuallyEq_one hδ hq).mono fun r hr => by simp [χ, hr]
  have hχpos : ∀ q, χ q ≠ 0 → q ∈ C.strip δ := fun q hq => by
    by_contra h
    refine hq ((hout q fun ⟨p, hp, e⟩ => h ⟨p, lt_trans hp (half_lt_self hδ), e⟩).self_of_nhds)
  set f₁ : M → ℝ := fun q => χ q * C.height κ q + (1 - χ q) * (ε * f q)
  have hf₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₁ :=
    (hχs.mul (C.contMDiff_height κ)).add ((contMDiff_const.sub hχs).mul (contMDiff_const.mul hf))
  have hεf : ∀ q, |ε * f q| ≤ ε := fun q => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (hI q)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨f₁, hf₁, ?_, fun q => ?_, fun q hq => ?_, fun q he hne => ?_, fun q => ?_⟩
  · refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    have hu0 : u q < b * Real.exp (-N) := by
      rw [show u q = _ * _ from rfl, show C.depth q = _ from C.depth_boundary ⟨q, hq⟩, zero_mul]
      exact mul_pos hb (Real.exp_pos _)
    filter_upwards [hin q (C.boundary_subset_strip (half_pos hδ) hq),
      hu.continuous.continuousAt.eventually (gt_mem_nhds hu0)] with r hr hr'
    simp [f₁, hr, logCut_eq_one hb hN hr'.le]
  · obtain ⟨h0, h1⟩ := hχ01 q
    calc |f₁ q| ≤ |χ q * C.height κ q| + |(1 - χ q) * (ε * f q)| := abs_add_le _ _
      _ ≤ χ q * 1 + (1 - χ q) * 1 := by
          rw [abs_mul, abs_mul (1 - χ q), abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
          exact add_le_add (mul_le_mul_of_nonneg_left (C.abs_height_lt_one hκ.1 q).1 h0)
            (mul_le_mul_of_nonneg_left ((hεf q).trans hε1.le) (sub_nonneg.2 h1))
      _ = 1 := by ring
  · obtain ⟨h0, h1⟩ := hχ01 q
    have hg := (C.abs_height_lt_one hκ.1 q).2 hq
    calc |f₁ q| ≤ |χ q * C.height κ q| + |(1 - χ q) * (ε * f q)| := abs_add_le _ _
      _ ≤ χ q * max |C.height κ q| ε + (1 - χ q) * max |C.height κ q| ε := by
          rw [abs_mul, abs_mul (1 - χ q), abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
            (mul_le_mul_of_nonneg_left ((hεf q).trans (le_max_right _ _)) (sub_nonneg.2 h1))
      _ < 1 := by rw [← add_mul, add_sub_cancel, one_mul]; exact max_lt hg hε1
  · have hrf : 0 < rate w f q := hinc q he hne
    show 0 < rate w f₁ q
    rw [rate_mix hχs (C.contMDiff_height κ) hf ε q]
    obtain ⟨h0, h1⟩ := hχ01 q
    by_cases hqs : q ∈ C.strip (δ / 2)
    swap
    · have hrχ : rate w χ q = 0 := by
        rw [rate_congr (hout q hqs), rate, mfderiv_const]
        rfl
      rw [hrχ, (hout q hqs).self_of_nhds]
      simpa using mul_pos hε hrf
    obtain ⟨⟨⟨⟨⟨⟨hgs, hfs⟩, hsd⟩, hmd⟩, hgp⟩, hTu⟩, hKu⟩ := hall q (hδall q (by
      obtain ⟨p, hp, e⟩ := hqs
      exact ⟨p, lt_trans hp (half_lt_self hδ), e⟩))
    have hgpq := hgp he
    have hrχ : rate w χ q = deriv (logCut b N) (u q) * rate w u q := by
      have hl : HasFDerivAt (logCut b N) _ (u q) :=
        ((hlc.differentiable (by simp)) (u q)).hasDerivAt.hasFDerivAt
      have hk : HasFDerivAt (fun a : ℝ × ℝ => logCut b N a.1) _ (u q, u q) :=
        HasFDerivAt.comp (g := logCut b N) (u q, u q) hl
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (u q, u q)))
      rw [rate_congr (hin q hqs), show (fun r => logCut b N (u r)) =
          fun r => (fun a : ℝ × ℝ => logCut b N a.1) (u r, u r) from rfl,
        rate_comp₂ (F := fun a : ℝ × ℝ => logCut b N a.1) (hlc.comp contDiff_fst) hu hu,
        hk.fderiv]
      simp [mul_comm]
    obtain ⟨hd, hdb⟩ := deriv_logCut hb hN hB (s := u q)
    rw [hrχ]
    have hfq := hεf q
    rcases le_or_gt (1 / 2) |C.coord q| with ht | ht
    · -- the change of the edgeWeight has the sign of the difference
      have hge := hsd ht
      have hTu' := hTu ht
      have h3 : 0 ≤ deriv (logCut b N) (u q) * rate w u q * (C.height κ q - ε * f q) := by
        have hεc : ε < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc₀)
        rcases lt_abs.1 (show 0 < |C.coord q| by linarith) with hp | hp
        · have hgpos : 0 < C.height κ q :=
            lt_of_le_of_ne (not_lt.1 fun h => hp.asymm (hgs.1.1 h))
              fun h => hp.ne' (hgs.2.1 h.symm)
          rw [abs_of_pos hgpos] at hge
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hd (nonpos_of_mul_nonpos_right
            hTu' hp)) (by linarith [(abs_le.1 hfq).2])
        · have hgneg : C.height κ q < 0 := hgs.1.2 (by linarith)
          rw [abs_of_neg hgneg] at hge
          have : 0 ≤ rate w u q := by
            by_contra h
            nlinarith [not_le.1 h]
          exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hd this)
            (by linarith [(abs_le.1 hfq).1])
      have h4 : 0 < χ q * rate w (C.height κ) q + (1 - χ q) * (ε * rate w f q) := by
        rcases h0.eq_or_lt with h | h
        · rw [← h]; simpa using mul_pos hε hrf
        · exact add_pos_of_pos_of_nonneg (mul_pos h hgpq)
            (mul_nonneg (sub_nonneg.2 h1) (mul_pos hε hrf).le)
      linarith
    · obtain ⟨hm1, hm2⟩ := hmd ht.le
      have hK' := hKu (by linarith)
      have hu0 : 0 ≤ u q := by
        obtain ⟨p, hp, rfl⟩ := hqs
        show 0 ≤ C.depth _ * _
        have hx : halfLineCoord p.1 < δ / 2 := hp
        rw [C.depth_apply (by linarith [min_le_right δ₀ (1 / 2)])]
        exact mul_nonneg (Manifold.halfLineCoord_nonneg _) (Real.exp_pos _).le
      have hgap : |C.height κ q - ε * f q| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [(C.abs_height_lt_one hκ.1 q).1, hεf q])
      have h3 : |deriv (logCut b N) (u q) * rate w u q * (C.height κ q - ε * f q)| ≤
          B / N * max K 0 * 2 := by
        rw [abs_mul, abs_mul]
        refine mul_le_mul ?_ hgap (abs_nonneg _) (by positivity)
        calc |deriv (logCut b N) (u q)| * |rate w u q|
            ≤ |deriv (logCut b N) (u q)| * (max K 0 * u q) :=
              mul_le_mul_of_nonneg_left (hK'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                hu0)) (abs_nonneg _)
          _ = |deriv (logCut b N) (u q) * u q| * max K 0 := by
              rw [abs_mul, abs_of_nonneg hu0]; ring
          _ ≤ B / N * max K 0 := mul_le_mul_of_nonneg_right hdb (le_max_right _ _)
      have h4 : ε * c₁ ≤ χ q * rate w (C.height κ) q + (1 - χ q) * (ε * rate w f q) := by
        nlinarith [mul_le_mul_of_nonneg_left hm2 h0,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hε.le) (sub_nonneg.2 h1),
          mul_le_mul_of_nonneg_left (show ε * c₁ ≤ c₁ from mul_le_of_le_one_left hc₁.le hε1.le) h0]
      linarith [(abs_le.1 h3).1]
  · obtain ⟨h0, h1⟩ := hχ01 q
    rcases h0.eq_or_lt with h | h
    · simp only [f₁, ← h, zero_mul, sub_zero, one_mul, zero_add, mul_eq_zero, hε.ne', false_or,
        and_true]
      exact ⟨fun h' => (pos_iff_neg_of_mul_neg h').1 hε, fun h' => mul_neg_of_pos_of_neg hε h'⟩
    obtain ⟨⟨⟨⟨⟨⟨hgs, hfs⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hall q (hδall q (hχpos q h.ne'))
    rcases lt_trichotomy (f q) 0 with hn | hn | hn
    · have hgn : C.height κ q < 0 := hgs.1.2 (hfs.1.1 hn)
      have : f₁ q < 0 := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hgn)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (mul_neg_of_pos_of_neg hε hn).le)
      exact ⟨iff_of_true this hn, iff_of_false this.ne hn.ne⟩
    · have hg0 : C.height κ q = 0 := hgs.2.2 (hfs.2.1 hn)
      simp [f₁, hg0, hn]
    · have hgp : 0 < C.height κ q :=
        lt_of_le_of_ne (not_lt.1 fun h' => hn.asymm (hfs.1.2 (hgs.1.1 h')))
          fun h' => hn.ne' (hfs.2.2 (hgs.2.1 h'.symm))
      have : 0 < f₁ q := add_pos_of_pos_of_nonneg (mul_pos h hgp)
        (mul_nonneg (sub_nonneg.2 h1) (mul_pos hε hn).le)
      exact ⟨iff_of_false this.asymm hn.asymm, iff_of_false this.ne' hn.ne'⟩

end SideCollar

end Sutured.Moves
