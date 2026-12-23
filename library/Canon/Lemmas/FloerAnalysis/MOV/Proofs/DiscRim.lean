/-
A smooth disc whose rim collar is a radial wall over a level annulus.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth discs with radial rim collars

A round circle in the middle of a collared level annulus which bounds a singular disc in the
positive side bounds a smooth disc there above a small height, and that disc can be chosen so that
near its rim it is the radial wall over the circle: at the point `z` the height is
`ε + k (1 - ‖z‖)` and the point of the annulus is the direction of `z`.  The loop theorem gives a
disc whose rim winds once round the annulus, a motion of the annulus carries the round circle to
that rim, the germ of the disc at the rim is straightened by a diffeomorphism of its domain, and
the disc is rewritten over the thin band with the motion run in the height.

## Main results

* `FloerAnalysis.MOV.mapsTo_ball_of_image_sphere`: a homeomorphism of the plane which keeps the
  circle keeps the disc.
* `FloerAnalysis.MOV.exists_disc_radialRim`: the disc.
-/

noncomputable section

open Set Filter Function Metric Topology Complex
open scoped Manifold ContDiff RealInnerProductSpace Real

namespace FloerAnalysis.MOV

open Canon

/-- A homeomorphism of the plane which keeps the unit circle keeps the open disc. -/
theorem mapsTo_ball_of_image_sphere (T : ℂ ≃ₜ ℂ) (hT : T '' sphere 0 1 = sphere 0 1) :
    MapsTo T (ball 0 1) (ball 0 1) := by
  have hE : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
    have h1 : IsPreconnected (sphere (0 : ℂ) 1 ×ˢ Ioi (1 : ℝ)) :=
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0
        zero_le_one).isPreconnected.prod isPreconnected_Ioi
    convert h1.image (fun p : ℂ × ℝ => p.2 • p.1) (by fun_prop) using 1
    ext z
    refine ⟨fun hz => ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, (hz : 1 < ‖z‖)⟩, ?_⟩, ?_⟩
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hz : 1 < ‖z‖))
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hz0
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hz : 1 < ‖z‖))
      show ‖z‖ • ‖z‖⁻¹ • z = z
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]
    · rintro ⟨⟨u, a⟩, ⟨hu, ha : (1 : ℝ) < a⟩, rfl⟩
      rw [mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans ha)]
      exact ha
  have hoff : ∀ x, ‖x‖ ≠ 1 → ‖T x‖ ≠ 1 := fun x hx h1 => by
    obtain ⟨y, hy, hyx⟩ := hT.symm.subset (mem_sphere_zero_iff_norm.2 h1)
    exact hx (mem_sphere_zero_iff_norm.1 (T.injective hyx ▸ hy))
  intro x hx
  by_contra hTx
  have hout : ∀ y ∈ ball (0 : ℂ) 1, 1 < ‖T y‖ := fun y hy => by
    have hcover : T '' ball 0 1 ⊆ ball 0 1 ∪ {z | 1 < ‖z‖} := by
      rintro _ ⟨u, hu, rfl⟩
      exact (lt_or_gt_of_ne (hoff u (mem_ball_zero_iff.1 hu).ne)).imp
        (fun h => mem_ball_zero_iff.2 h) id
    rcases isPreconnected_iff_subset_of_disjoint.1
      ((convex_ball (0 : ℂ) 1).isPreconnected.image T T.continuous.continuousOn) _ _ isOpen_ball
      (isOpen_lt continuous_const continuous_norm) hcover
      (eq_empty_of_forall_notMem fun z hz =>
        (lt_irrefl (1 : ℝ)) (hz.2.2.trans (mem_ball_zero_iff.1 hz.2.1))) with h | h
    · exact absurd (h (mem_image_of_mem T hx)) hTx
    · exact h (mem_image_of_mem T hy)
  -- then the outside goes into the disc, and the outside would be bounded
  obtain ⟨y₀, hy₀⟩ := T.surjective 0
  have hy₀' : 1 < ‖y₀‖ := by
    rcases lt_trichotomy ‖y₀‖ 1 with h | h | h
    · have := hout y₀ (mem_ball_zero_iff.2 h)
      rw [hy₀, norm_zero] at this
      linarith
    · have h0 : T y₀ ∈ sphere (0 : ℂ) 1 :=
        hT ▸ mem_image_of_mem T (mem_sphere_zero_iff_norm.2 h)
      simp [hy₀] at h0
    · exact h
  have hin : T '' {z | 1 < ‖z‖} ⊆ ball 0 1 := by
    have hcover : T '' {z | 1 < ‖z‖} ⊆ ball 0 1 ∪ {z | 1 < ‖z‖} := by
      rintro _ ⟨u, hu, rfl⟩
      exact (lt_or_gt_of_ne (hoff u (show 1 < ‖u‖ from hu).ne')).imp
        (fun h => mem_ball_zero_iff.2 h) id
    refine (isPreconnected_iff_subset_of_disjoint.1 (hE.image T T.continuous.continuousOn) _ _
      isOpen_ball (isOpen_lt continuous_const continuous_norm) hcover
      (eq_empty_of_forall_notMem fun z hz =>
        (lt_irrefl (1 : ℝ)) (hz.2.2.trans (mem_ball_zero_iff.1 hz.2.1)))).resolve_right fun h => ?_
    have := h (mem_image_of_mem T (show y₀ ∈ {z : ℂ | 1 < ‖z‖} from hy₀'))
    simp only [mem_ofPred_eq, hy₀, norm_zero] at this
    linarith
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).image T.continuous).isBounded.exists_norm_le
  set z₁ : ℂ := ((|B| + 2 : ℝ) : ℂ)
  have hz₁ : ‖z₁‖ = |B| + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨u, hu⟩ := T.surjective z₁
  by_cases hu1 : ‖u‖ ≤ 1
  · have := hB z₁ ⟨u, mem_closedBall_zero_iff.2 hu1, hu⟩
    linarith [le_abs_self B]
  · have := mem_ball_zero_iff.1 (hin ⟨u, not_le.1 hu1, hu⟩)
    linarith [abs_nonneg B]

/-- The tangent of the circle is at right angles to the radius. -/
private theorem inner_mul_I (u : ℂ) : ⟪u, u * I⟫ = 0 := by
  simp [Complex.inner, Complex.mul_re]
  ring

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **A smooth disc with a radial rim collar.** -/
theorem exists_disc_radialRim {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {r R δ k : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hR : 1 < R) (hk : 0 < k) (hδ : 0 < δ)
    {β : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hβsrc : β.source = {p | ‖p.1‖ ∈ Ioo r R ∧ |p.2| < δ})
    (hβh : ∀ p ∈ β.source, h (β p) = p.2)
    (hβ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β β.source)
    (hβ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ β.symm β.target) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z, ‖z‖ < 1 → 0 < h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → F z = β (z, 0)) :
    ∃ (ε ρ : ℝ) (Φ : ℂ → N), 0 < ε ∧ ε < δ ∧ 0 < ρ ∧ ρ < 1 / 2 ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ Φ (ball 0 (1 + ρ)) ∧ InjOn Φ (ball 0 (1 + ρ)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + ρ), Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Φ z)) ∧
      (∀ z : ℂ, |‖z‖ - 1| < ρ → Φ z = β (‖z‖⁻¹ • z, ε + k * (1 - ‖z‖))) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ε < h (Φ z) := by
  obtain ⟨ε₀, hε₀, hchart⟩ := Chartwise.exists_rimChart hh hreg hr hβsrc hβh hβ hβ' hF hF0
    fun z hz => ⟨hβsrc ▸ ⟨by rw [hz]; exact ⟨hr1, hR⟩, by simpa using hδ⟩, hF1 z hz⟩
  set ε := min ε₀ δ / 2
  have hmin := lt_min hε₀ hδ
  have hε : 0 < ε := half_pos hmin
  have hεδ : ε < δ := (half_lt_self hmin).trans_le (min_le_right _ _)
  obtain ⟨e, c, hes, hes', hesrc, hloop, hann, hess, habove, hrim, hrimd⟩ :=
    hchart ε hε ((half_lt_self hmin).trans_le (min_le_left _ _))
  -- the motion of the annulus onto the rim
  obtain ⟨T₁, ⟨K₁, hK₁, hK₁A, hfix₁⟩, hT₁⟩ := hloop.exists_motion_annulus hr hr1 hR hann hess
  have hT₁c : ContDiff ℝ ∞ fun q : ℝ × ℂ => T₁.toFun q.1 q.2 := contMDiff_iff_contDiff.1 (by
    have := T₁.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hT₁i : ContDiff ℝ ∞ fun q : ℝ × ℂ => T₁.invFun q.1 q.2 := contMDiff_iff_contDiff.1 (by
    have := T₁.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hannT : ∀ τ z, ‖z‖ ∈ Ioo r R → ‖T₁.toFun τ z‖ ∈ Ioo r R := fun τ z hz => by
    by_contra hy
    have h1 := hfix₁ τ _ fun hK => hy (hK₁A hK)
    have h2 := LeftInverse.injective (T₁.left_inv τ) h1
    exact hy (h2.symm ▸ hz)
  have hannI : ∀ τ z, ‖z‖ ∈ Ioo r R → ‖T₁.invFun τ z‖ ∈ Ioo r R := fun τ z hz => by
    by_contra hy
    have h1 := hfix₁ τ _ fun hK => hy (hK₁A hK)
    rw [T₁.right_inv] at h1
    exact hy (h1 ▸ hz)
  set κ : ℝ → ℂ := T₁.invFun 1 ∘ c
  have hinvd : ContDiff ℝ ∞ (T₁.invFun 1) := hT₁i.comp (contDiff_const.prodMk contDiff_id)
  have hκ : PlaneCurves.IsLoop κ :=
    hloop.comp_immersion hinvd (LeftInverse.injective (T₁.right_inv 1))
      (PlaneCurves.injective_fderiv_motion T₁.symm 1)
  have hκr : range κ = sphere (0 : ℂ) 1 := by
    rw [range_comp, ← hT₁, image_image]
    simp only [T₁.left_inv, image_id']
  -- the circle matched with the rim
  obtain ⟨T₂, -, hT₂⟩ := hκ.exists_motion_circle
  have hT₂d : ContDiff ℝ ∞ (T₂.toFun 1) := (T₂.contMDiff_toFun_apply 1).contDiff
  have hT₂i : ContDiff ℝ ∞ (T₂.invFun 1) := (T₂.contMDiff_invFun_apply 1).contDiff
  obtain ⟨q, hq, hq', hqκ⟩ : ∃ q : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ q.symm ∧
      ∀ t, q (κ t) = circleMap 0 1 (2 * π * t) := by
    rcases hT₂ with hT₂ | hT₂
    · exact ⟨⟨⟨T₂.invFun 1, T₂.toFun 1, T₂.right_inv 1, T₂.left_inv 1⟩, hT₂i.continuous,
        hT₂d.continuous⟩, hT₂i, hT₂d, fun t => (congrArg _ (hT₂ t).symm).trans (T₂.left_inv 1 _)⟩
    · refine ⟨⟨⟨fun z => Complex.conjCLE (T₂.invFun 1 z), fun z => T₂.toFun 1 (Complex.conjCLE z),
        fun z => by simp [T₂.right_inv], fun z => by simp [T₂.left_inv]⟩,
        Complex.conjCLE.continuous.comp hT₂i.continuous,
        hT₂d.continuous.comp Complex.conjCLE.continuous⟩, Complex.conjCLE.contDiff.comp hT₂i,
        hT₂d.comp Complex.conjCLE.contDiff, fun t => ?_⟩
      show Complex.conjCLE (T₂.invFun 1 (κ t)) = _
      rw [← hT₂ t, T₂.left_inv]
      simp [circleMap, ← Complex.exp_conj, map_ofNat]
  have hcirc : range (fun t => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
    have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])
  have hqS : q '' sphere 0 1 = sphere 0 1 := by
    rw [← hκr, ← range_comp, funext (f := q ∘ κ) hqκ, hcirc, hκr]
  have hqball : MapsTo q (ball 0 1) (ball 0 1) := mapsTo_ball_of_image_sphere q hqS
  have hqcl : MapsTo q (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact ball_subset_closedBall (hqball (mem_ball_zero_iff.2 h1))
    · exact sphere_subset_closedBall (hqS ▸ mem_image_of_mem q (mem_sphere_zero_iff_norm.2 h1))
  -- the disc read over the round circle
  set J : ℂ → N := fun z => e (q z, 0)
  set Ji : N → ℂ := fun x => q.symm (e.symm x).1
  set U₂ := {z : ℂ | (q z, (0 : ℝ)) ∈ e.source}
  have hU₂ : IsOpen U₂ := e.open_source.preimage (q.continuous.prodMk continuous_const)
  have hJ : ∀ z ∈ U₂, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ J z := fun z hz =>
    (hes.contMDiffAt (e.open_source.mem_nhds hz)).comp z
      (hq.prodMk contDiff_const).contMDiff.contMDiffAt
  have hJJ : ∀ z ∈ U₂, Ji (J z) = z := fun z hz => by
    simp only [J, Ji, e.left_inv hz, q.symm_apply_apply]
  have hJi : ∀ z ∈ U₂, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Ji (J z) := fun z hz =>
    (hq'.comp contDiff_fst).contMDiff.contMDiffAt.comp (J z)
      (hes'.contMDiffAt (e.open_target.mem_nhds (e.map_source hz)))
  have hcl₂ : closedBall (0 : ℂ) 1 ⊆ U₂ := fun z hz => hesrc ⟨hqcl hz, rfl⟩
  set O₂ := U₂ ∩ J ⁻¹' β.target
  have hO₂ : IsOpen O₂ :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hJ z hz).continuousAt.continuousWithinAt)
      hU₂ β.open_target
  have hSrim : ∀ u ∈ sphere (0 : ℂ) 1, ∃ t, κ t = u ∧ u ∈ U₂ ∧
      (c t, ε) ∈ β.source ∧ J u = β (c t, ε) := fun u hu => by
    obtain ⟨t, rfl⟩ := hκr.symm.subset hu
    exact ⟨t, rfl, hcl₂ (sphere_subset_closedBall hu), (hrim t).1,
      by simp only [J, hqκ]; exact (hrim t).2⟩
  have hSO : sphere (0 : ℂ) 1 ⊆ O₂ := fun u hu => by
    obtain ⟨t, -, hu₂, hsrc, hJu⟩ := hSrim u hu
    exact ⟨hu₂, show J u ∈ β.target from hJu ▸ β.map_source hsrc⟩
  set s : ℂ → ℝ := fun z => h (J z)
  set w : ℂ → ℂ := fun z => T₁.invFun 1 (β.symm (J z)).1
  have hs : ∀ z ∈ U₂, ContDiffAt ℝ ∞ s z := fun z hz =>
    (hh.contMDiffAt.comp z (hJ z hz)).contDiffAt
  have hw : ∀ z ∈ O₂, ContDiffAt ℝ ∞ w z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z => β.symm (J z)) z := ((hβ'.contMDiffAt
      (β.open_target.mem_nhds hz.2)).comp z (hJ z hz.1)).contDiffAt
    exact hinvd.contDiffAt.comp z h1.fst
  have hsymm : ∀ z ∈ O₂, β.symm (J z) = (T₁.toFun 1 (w z), s z) := fun z hz => by
    refine Prod.ext (T₁.right_inv 1 _).symm ?_
    simp only [s]
    rw [← hβh _ (β.map_target hz.2), β.right_inv hz.2]
  have hwA : ∀ z ∈ O₂, ‖w z‖ ∈ Ioo r R := fun z hz =>
    hannI 1 _ ((hβsrc ▸ β.map_target hz.2 : β.symm (J z) ∈ {p : ℂ × ℝ | _})).1
  have hw0 : ∀ z ∈ O₂, w z ≠ 0 := fun z hz h0 => by
    have := (hwA z hz).1
    rw [h0, norm_zero] at this
    linarith
  have hSval : ∀ u ∈ sphere (0 : ℂ) 1, s u = ε ∧ w u = u := fun u hu => by
    obtain ⟨t, rfl, -, hsrc, hJu⟩ := hSrim u hu
    refine ⟨by simp only [s, hJu, hβh _ hsrc], ?_⟩
    simp only [w, hJu, β.left_inv hsrc]
    rfl
  have hsball : ∀ z : ℂ, ‖z‖ < 1 → ε < s z := fun z hz =>
    habove _ (mem_ball_zero_iff.1 (hqball (mem_ball_zero_iff.2 hz)))
  have hcurve : ∀ u : ℂ, HasDerivAt (fun t : ℝ => u * exp (t * I)) (u * I) 0 := fun u => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul u
  have hcurveS : ∀ u ∈ sphere (0 : ℂ) 1, ∀ t : ℝ, u * exp (t * I) ∈ sphere (0 : ℂ) 1 :=
    fun u hu t => by simp [mem_sphere_zero_iff_norm.1 hu, Complex.norm_exp_ofReal_mul_I]
  have hsrad : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ s u u < 0 := fun u hu => by
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hd : HasFDerivAt s (fderiv ℝ s u) u :=
      ((hs u (hSO hu).1).differentiableAt (by simp)).hasFDerivAt
    have htan : fderiv ℝ s u (u * I) = 0 :=
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) (hcurve u) (by simp)).unique
        ((hasDerivAt_const (0 : ℝ) ε).congr_of_eventuallyEq
          (Eventually.of_forall fun t => (hSval _ (hcurveS u hu t)).1))
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · have hline : HasDerivAt (fun t : ℝ => (1 + t) • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u
      have hsd := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hsd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun t ht => ne_of_lt ht)) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      rw [slope_def_field, comp_apply, comp_apply, add_zero, one_smul, (hSval u hu).1, sub_zero]
      refine div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hsball _ ?_).le) ht.2.le
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hdne := hrimd (q u) (mem_sphere_zero_iff_norm.1 (hqS ▸ mem_image_of_mem q hu))
      have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
      have hzero : fderiv ℝ s u = 0 := ContinuousLinearMap.ext fun v => by
        have hv : v = (v / u).re • u + (v / u).im • (u * I) := by
          rw [Complex.real_smul, Complex.real_smul]
          conv_lhs => rw [show v = u * (v / u) by field_simp, ← Complex.re_add_im (v / u)]
          ring
        rw [hv, map_add, map_smul, map_smul, h0, htan]
        simp
      have hk' : DifferentiableAt ℝ (fun z => h (e (z, 0))) (q u) :=
        by_contra fun hn => hdne (fderiv_zero_of_not_differentiableAt hn)
      refine hdne (ContinuousLinearMap.ext fun v => ?_)
      have hchain : fderiv ℝ s u =
          (fderiv ℝ (fun z => h (e (z, 0))) (q u)).comp (fderiv ℝ q u) :=
        fderiv_comp u hk' (hq.differentiable (by simp) u)
      have hqq : (fderiv ℝ q u).comp (fderiv ℝ q.symm (q u)) = ContinuousLinearMap.id ℝ ℂ := by
        have h1 := fderiv_comp (q u) (g := q) (f := q.symm)
          (hq.differentiable (by simp) _) (hq'.differentiable (by simp) _)
        rw [show ⇑q ∘ ⇑q.symm = id from funext q.apply_symm_apply, fderiv_id,
          q.symm_apply_apply] at h1
        exact h1.symm
      have h2 := DFunLike.congr_fun hchain (fderiv ℝ q.symm (q u) v)
      rw [hzero, ContinuousLinearMap.comp_apply] at h2
      have h3 : fderiv ℝ q u (fderiv ℝ q.symm (q u) v) = v := DFunLike.congr_fun hqq v
      rw [h3] at h2
      simpa using h2.symm
  -- straightening of the germ
  set dirw : ℂ → ℂ := fun z => ‖w z‖⁻¹ • w z
  set Q : ℂ → ℂ := fun z => (1 - (s z - ε) / k) • dirw z
  have hdirw : ∀ z ∈ O₂, ContDiffAt ℝ ∞ dirw z := fun z hz =>
    (((hw z hz).norm ℝ (hw0 z hz)).inv (norm_ne_zero_iff.2 (hw0 z hz))).smul (hw z hz)
  have hQ : ∀ z ∈ O₂, ContDiffAt ℝ ∞ Q z := fun z hz =>
    (contDiffAt_const.sub (((hs z hz.1).sub contDiffAt_const).div_const k)).smul (hdirw z hz)
  have hQS : ∀ u ∈ sphere (0 : ℂ) 1, Q u = u := fun u hu => by
    simp [Q, dirw, hSval u hu, mem_sphere_zero_iff_norm.1 hu]
  set f : ℝ → ℂ → ℂ := fun τ z => z + τ • (Q z - z)
  have hfd : ∀ τ : ℝ, ∀ u ∈ sphere (0 : ℂ) 1, HasFDerivAt (f τ)
      (ContinuousLinearMap.id ℝ ℂ + τ • (fderiv ℝ Q u - ContinuousLinearMap.id ℝ ℂ)) u :=
    fun τ u hu => (hasFDerivAt_id u).add
      ((((hQ u (hSO hu)).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id u)).const_smul τ)
  have hbij : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : ℂ) 1, Bijective (fderiv ℝ (f τ) u) :=
    fun τ hτ u hu => by
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
    set A := fderiv ℝ Q u
    have hQd : HasFDerivAt Q A u := ((hQ u (hSO hu)).differentiableAt (by simp)).hasFDerivAt
    have htan : A (u * I) = u * I :=
      (hQd.comp_hasDerivAt_of_eq (0 : ℝ) (hcurve u) (by simp)).unique
        ((hcurve u).congr_of_eventuallyEq
          (Eventually.of_forall fun t => hQS _ (hcurveS u hu t)))
    have hdd : HasFDerivAt dirw (fderiv ℝ dirw u) u :=
      ((hdirw u (hSO hu)).differentiableAt (by simp)).hasFDerivAt
    have hdir1 : dirw u = u := by simp [dirw, hSval u hu, hu1]
    have horth : ⟪u, fderiv ℝ dirw u u⟫ = 0 := by
      have hconst : (fun z => ⟪dirw z, dirw z⟫) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [hO₂.mem_nhds (hSO hu)] with z hz
        rw [real_inner_self_eq_norm_sq, show ‖dirw z‖ = 1 from norm_smul_inv_norm (hw0 z hz),
          one_pow]
      have h1 := DFunLike.congr_fun ((hdd.inner ℝ hdd).unique
        ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst)) u
      simp [fderivInnerCLM_apply, hdir1, Complex.inner] at h1
      simp [Complex.inner]
      linarith
    have hrad : ⟪u, A u⟫ = -(fderiv ℝ s u u) / k := by
      have hQd' : HasFDerivAt Q ((1 - (s u - ε) / k) • fderiv ℝ dirw u +
          (-(k⁻¹ • fderiv ℝ s u)).smulRight (dirw u)) u := by
        have h1 : HasFDerivAt (fun z => 1 - (s z - ε) / k) (-(k⁻¹ • fderiv ℝ s u)) u := by
          have hsd : HasFDerivAt s (fderiv ℝ s u) u :=
            ((hs u (hSO hu).1).differentiableAt (by simp)).hasFDerivAt
          have := ((hsd.sub_const ε).const_mul k⁻¹).const_sub 1
          simpa [div_eq_inv_mul] using this
        exact h1.smul hdd
      rw [hQd.unique hQd', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, horth, hdir1,
        real_inner_self_eq_norm_sq, hu1]
      simp [div_eq_inv_mul]
    rw [(hfd τ u hu).fderiv]
    set L := ContinuousLinearMap.id ℝ ℂ + τ • (A - ContinuousLinearMap.id ℝ ℂ)
    have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      have hvd : v = (v / u).re • u + (v / u).im • (u * I) := by
        rw [Complex.real_smul, Complex.real_smul]
        conv_lhs => rw [show v = u * (v / u) by field_simp, ← Complex.re_add_im (v / u)]
        ring
      have hLI : L (u * I) = u * I := by simp [L, htan]
      have hLu : ⟪u, L u⟫ = 1 + τ * (-(fderiv ℝ s u u) / k - 1) := by
        rw [show L u = u + τ • (A u - u) from rfl, inner_add_right, real_inner_smul_right,
          inner_sub_right, hrad, real_inner_self_eq_norm_sq, hu1]
        ring
      have hpos : 0 < ⟪u, L u⟫ := by
        have hb : 0 < -(fderiv ℝ s u u) / k := div_pos (neg_pos.2 (hsrad u hu)) hk
        rw [hLu]
        rcases hτ.2.lt_or_eq with h1 | h1
        · nlinarith [mul_nonneg hτ.1 hb.le]
        · rw [h1]; linarith
      rw [hvd, map_add, map_smul, map_smul, hLI] at hv
      have h1 := congrArg (fun z => ⟪u, z⟫) hv
      simp only [inner_add_right, inner_smul_right, inner_mul_I, mul_zero, add_zero,
        inner_zero_right, mul_eq_zero, hpos.ne', or_false] at h1
      rw [h1, zero_smul, zero_add] at hv
      rw [hvd, h1, (smul_eq_zero.1 hv).resolve_right (mul_ne_zero hu0 I_ne_zero)]
      simp
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (L : ℂ →ₗ[ℝ] ℂ)) hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hΘev⟩ := Manifold.exists_supportedFamily_extending
    (O := O₂) (isCompact_sphere (0 : ℂ) 1) hO₂ hSO (f := f) (V := ∅)
    (fun p hp => (contDiffAt_snd.add (contDiffAt_fst.smul
      (((hQ p.2 hp.2).comp p contDiffAt_snd).sub contDiffAt_snd))).contDiffWithinAt)
    (fun y _ => by simp [f]) hO₂ isOpen_empty (fun _ _ h => h.1.elim)
    (fun t _ a ha b hb hab => by simpa [f, hQS a ha, hQS b hb] using hab) hbij
    (fun t _ u hu => .inl (by simpa [f, hQS u hu] using hSO hu))
  obtain ⟨hΘc, -, ⟨Θi, hΘic, hΘinv⟩, -⟩ := hΘ
  obtain ⟨W₀, hW₀, hSW₀, hW₀ev⟩ := mem_nhdsSet_iff_exists.1 hΘev
  set D : ℂ ≃ₜ ℂ := ⟨⟨Θi 1, Θ 1, fun x => (hΘinv 1 x).2, fun x => (hΘinv 1 x).1⟩,
    (hΘic.comp (contDiff_const.prodMk contDiff_id)).continuous,
    (hΘc.comp (contDiff_const.prodMk contDiff_id)).continuous⟩
  have hDc : ContDiff ℝ ∞ D := hΘic.comp (contDiff_const.prodMk contDiff_id)
  have hDsc : ContDiff ℝ ∞ D.symm := hΘc.comp (contDiff_const.prodMk contDiff_id)
  have hΘQ : ∀ z ∈ W₀, D.symm z = Q z := fun z hz => by
    have h1 := hW₀ev hz 1
    rw [hτ1] at h1
    exact h1.trans (by simp [f])
  have hDS : ∀ u ∈ sphere (0 : ℂ) 1, D u = u := fun u hu => by
    conv_lhs => rw [← hQS u hu, ← hΘQ u (hSW₀ hu)]
    exact D.apply_symm_apply u
  have hDball : MapsTo D (ball 0 1) (ball 0 1) :=
    mapsTo_ball_of_image_sphere D ((EqOn.image_eq_self hDS :))
  set B₃ : Set ℂ := D ⁻¹' (W₀ ∩ O₂ ∩ {z | |s z - ε| < k})
  have hB₃ : IsOpen B₃ := by
    refine IsOpen.preimage D.continuous ?_
    exact ((continuousOn_of_forall_continuousAt fun z (hz : z ∈ W₀ ∩ O₂) =>
      (((hs z hz.2.1).continuousAt.sub continuousAt_const).abs)).isOpen_inter_preimage
      (hW₀.inter hO₂) isOpen_Iio)
  have hSB₃ : sphere (0 : ℂ) 1 ⊆ B₃ := fun u hu => by
    show D u ∈ W₀ ∩ O₂ ∩ {z | |s z - ε| < k}
    rw [hDS u hu]
    exact ⟨⟨hSW₀ hu, hSO hu⟩, by simp [(hSval u hu).1, hk]⟩
  set G : ℂ → ℝ := fun y => ‖w (D y)‖
  have hnorm : ∀ {z : ℂ}, z ≠ 0 → ‖(‖z‖⁻¹ • z)‖ = 1 := fun {z} hz => norm_smul_inv_norm hz
  -- the disc in the coordinates of the band
  have hband : ∀ y ∈ B₃, y ≠ 0 ∧ G y ∈ Ioo r R ∧ s (D y) = ε + k * (1 - ‖y‖) ∧
      β.symm (J (D y)) = (T₁.toFun 1 (G y • ‖y‖⁻¹ • y), ε + k * (1 - ‖y‖)) := fun y hy => by
    obtain ⟨⟨hyW, hyO⟩, hys⟩ := hy
    have hy' : y = (1 - (s (D y) - ε) / k) • dirw (D y) :=
      (D.symm_apply_apply y).symm.trans (hΘQ _ hyW)
    have hpos : 0 < 1 - (s (D y) - ε) / k := by
      rw [sub_pos, div_lt_one hk]
      exact (abs_lt.1 hys).2
    have hd1 : ‖dirw (D y)‖ = 1 := norm_smul_inv_norm (hw0 _ hyO)
    have hn : ‖y‖ = 1 - (s (D y) - ε) / k := by
      conv_lhs => rw [hy']
      rw [norm_smul, hd1, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    have hyne : y ≠ 0 := norm_pos_iff.1 (hn ▸ hpos)
    have hsy : s (D y) = ε + k * (1 - ‖y‖) := by
      rw [hn]
      field_simp
      ring
    have hdir : ‖y‖⁻¹ • y = dirw (D y) := by
      calc ‖y‖⁻¹ • y = ‖y‖⁻¹ • ((1 - (s (D y) - ε) / k) • dirw (D y)) := by rw [← hy']
        _ = dirw (D y) := by rw [← hn, smul_smul,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hyne), one_smul]
    refine ⟨hyne, hwA _ hyO, hsy, ?_⟩
    rw [hsymm _ hyO, hsy, hdir]
    simp only [G, dirw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hw0 _ hyO)), one_smul]
  obtain ⟨ρ', hρ', hρ'B⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hB₃ hSB₃
  obtain ⟨ρ₁, hρ₁, hρ₁1, hρ₁B⟩ :
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ thickening ρ₁ (sphere (0 : ℂ) 1) ⊆ B₃ :=
    ⟨min ρ' 1, lt_min hρ' one_pos, min_le_right _ _,
      (thickening_mono (min_le_left _ _) _).trans hρ'B⟩
  have hnearB : ∀ z : ℂ, |‖z‖ - 1| < ρ₁ → z ≠ 0 → z ∈ B₃ := fun z hz hz0 =>
    hρ₁B (mem_thickening_iff.2 ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (hnorm hz0), by
      rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      exact hz⟩)
  obtain ⟨m, hm, hinner⟩ : ∃ m > (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ 1 - ρ₁ / 2 → ε + m ≤ s (D z) := by
    set C := closedBall (0 : ℂ) (1 - ρ₁ / 2)
    have hC1 : C ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
    have hcont : ContinuousOn (fun z => s (D z) - ε) C := fun z hz =>
      (((hs _ (hcl₂ (ball_subset_closedBall (hDball (hC1 hz))))).continuousAt.comp
        D.continuous.continuousAt).sub continuousAt_const).continuousWithinAt
    obtain ⟨m, hm, hle⟩ := (isCompact_closedBall _ _).exists_forall_le' hcont
      (a := (0 : ℝ)) fun z hz => sub_pos.2 (hsball _ (mem_ball_zero_iff.1 (hDball (hC1 hz))))
    exact ⟨m, hm, fun z hz => by linarith [hle z (mem_closedBall_zero_iff.2 hz)]⟩
  set ρ := min (min (ρ₁ / 8) (1 / 8)) (min (m / (4 * k)) (min (ε / (2 * k)) ((δ - ε) / (4 * k))))
  have hρ : 0 < ρ := by
    simp only [ρ, lt_min_iff]
    exact ⟨⟨by linarith, by norm_num⟩, by positivity, by positivity,
      div_pos (by linarith) (by linarith)⟩
  have hρ1 : ρ ≤ ρ₁ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ8 : ρ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hρm : 4 * k * ρ ≤ m :=
    (le_div_iff₀' (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hρε : 2 * k * ρ ≤ ε :=
    (le_div_iff₀' (by linarith)).1
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hρδ : 4 * k * ρ ≤ δ - ε :=
    (le_div_iff₀' (by linarith)).1
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  -- the band rewritten with the motion run in the height
  set χ : ℝ → ℝ := fun a => Real.smoothTransition ((1 - a - ρ) / ρ)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const ρ)
  have hχ0 : ∀ a, 1 - ρ ≤ a → χ a = 0 := fun a ha =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le)
  have hχ1 : ∀ a, a ≤ 1 - 2 * ρ → χ a = 1 := fun a ha =>
    Real.smoothTransition.one_of_one_le ((one_le_div hρ).2 (by linarith))
  set Ψ : ℂ → ℂ × ℝ := fun z =>
    (T₁.toFun (χ ‖z‖) ((1 + χ ‖z‖ * (G z - 1)) • ‖z‖⁻¹ • z), ε + k * (1 - ‖z‖))
  set Z := {z : ℂ | 1 - 3 * ρ < ‖z‖ ∧ ‖z‖ < 1 + ρ}
  have hZ : ∀ z ∈ Z, z ≠ 0 ∧ z ∈ B₃ := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith [hz.1])
    exact ⟨hz0, hnearB z (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩) hz0⟩
  have hfac : ∀ z ∈ Z, 1 + χ ‖z‖ * (G z - 1) ∈ Ioo r R := fun z hz => by
    obtain ⟨-, hG, -⟩ := hband z (hZ z hz).2
    have hχb : χ ‖z‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [show 1 + χ ‖z‖ * (G z - 1) = (1 - χ ‖z‖) • (1 : ℝ) + χ ‖z‖ • G z by
      simp [smul_eq_mul]; ring]
    exact (convex_Ioo r R) ⟨hr1, hR⟩ hG (by linarith [hχb.2]) hχb.1 (by ring)
  have hΨsrc : ∀ z ∈ Z, Ψ z ∈ β.source := fun z hz => by
    rw [hβsrc]
    refine ⟨hannT _ _ ?_, abs_lt.2 ⟨?_, ?_⟩⟩
    · rw [norm_smul, hnorm (hZ z hz).1, mul_one, Real.norm_eq_abs,
        abs_of_pos (hr.trans (hfac z hz).1)]
      exact hfac z hz
    · show -δ < ε + k * (1 - ‖z‖)
      nlinarith [mul_lt_mul_of_pos_left hz.2 hk]
    · show ε + k * (1 - ‖z‖) < δ
      nlinarith [mul_lt_mul_of_pos_left hz.1 hk]
  have hGc : ∀ z ∈ B₃, ContDiffAt ℝ ∞ G z := fun z hz =>
    ((hw _ hz.1.2).comp z hDc.contDiffAt).norm ℝ (hw0 _ hz.1.2)
  have hΨc : ∀ z ∈ Z, ContDiffAt ℝ ∞ Ψ z := fun z hz => by
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ (hZ z hz).1
    have hχn : ContDiffAt ℝ ∞ (fun z : ℂ => χ ‖z‖) z := hχ.contDiffAt.comp z hn
    refine ContDiffAt.prodMk ?_ (contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_const.sub hn)))
    exact hT₁c.contDiffAt.comp z (hχn.prodMk ((contDiffAt_const.add (hχn.mul
      ((hGc z (hZ z hz).2).sub contDiffAt_const))).smul
        ((hn.inv (norm_ne_zero_iff.2 (hZ z hz).1)).smul contDiffAt_id)))
  set L : ℂ × ℝ → ℂ := fun p => (1 - (p.2 - ε) / k) •
    (‖T₁.invFun (χ (1 - (p.2 - ε) / k)) p.1‖⁻¹ • T₁.invFun (χ (1 - (p.2 - ε) / k)) p.1)
  have hLΨ : ∀ z ∈ Z, L (Ψ z) = z := fun z hz => by
    have h1 : 1 - (ε + k * (1 - ‖z‖) - ε) / k = ‖z‖ := by field_simp; ring
    simp only [L, Ψ, h1, T₁.left_inv]
    have hp := hr.trans (hfac z hz).1
    rw [norm_smul, hnorm (hZ z hz).1, mul_one, Real.norm_eq_abs, abs_of_pos hp,
      inv_smul_smul₀ hp.ne', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hZ z hz).1),
      one_smul]
  have hLc : ∀ z ∈ Z, ContDiffAt ℝ ∞ L (Ψ z) := fun z hz => by
    have ha : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 1 - (p.2 - ε) / k) (Ψ z) := by fun_prop
    have hv : ContDiffAt ℝ ∞
        (fun p : ℂ × ℝ => T₁.invFun (χ (1 - (p.2 - ε) / k)) p.1) (Ψ z) :=
      hT₁i.contDiffAt.comp _ ((hχ.contDiffAt.comp _ ha).prodMk contDiffAt_fst)
    have hne : T₁.invFun (χ (1 - ((Ψ z).2 - ε) / k)) (Ψ z).1 ≠ 0 := fun h0 => by
      have hmem : Ψ z ∈ {p : ℂ × ℝ | ‖p.1‖ ∈ Ioo r R ∧ |p.2| < δ} := hβsrc ▸ hΨsrc z hz
      have := (hannI (χ (1 - ((Ψ z).2 - ε) / k)) _ hmem.1).1
      rw [h0, norm_zero] at this
      linarith
    exact ha.smul (((hv.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul hv)
  set Φ : ℂ → N := fun z => if 1 - 3 * ρ < ‖z‖ then β (Ψ z) else J (D z)
  have hsame : ∀ z : ℂ, ‖z‖ < 1 - 2 * ρ → Φ z = J (D z) := fun z hz => by
    by_cases h3 : 1 - 3 * ρ < ‖z‖
    · have hzZ : z ∈ Z := ⟨h3, by linarith⟩
      obtain ⟨-, -, -, hb⟩ := hband z (hZ z hzZ).2
      simp only [Φ, if_pos h3, Ψ, hχ1 _ hz.le, one_mul, add_sub_cancel]
      rw [← hb, β.right_inv (hZ z hzZ).2.1.2.2]
    · simp only [Φ, if_neg h3]
  have hinU : ∀ z : ℂ, ‖z‖ ≤ 1 → D z ∈ U₂ := fun z hz => by
    rcases hz.lt_or_eq with h1 | h1
    · exact hcl₂ (ball_subset_closedBall (hDball (mem_ball_zero_iff.2 h1)))
    · rw [hDS z (mem_sphere_zero_iff_norm.2 h1)]
      exact hcl₂ (mem_closedBall_zero_iff.2 hz)
  have hlocal : ∀ z ∈ ball (0 : ℂ) (1 + ρ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ Φ z ∧
      ∃ Φi : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φi (Φ z) ∧
        (fun y => Φi (Φ y)) =ᶠ[𝓝 z] id := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    by_cases h3 : 1 - 3 * ρ < ‖z‖
    · have hev : ∀ᶠ y in 𝓝 z, y ∈ Z := ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h3, hz'⟩
      have hevΦ : Φ =ᶠ[𝓝 z] fun y => β (Ψ y) := by
        filter_upwards [hev] with y hy
        exact if_pos hy.1
      have hsrc := hΨsrc z ⟨h3, hz'⟩
      refine ⟨((hβ.contMDiffAt (β.open_source.mem_nhds hsrc)).comp z
        (hΨc z ⟨h3, hz'⟩).contMDiffAt).congr_of_eventuallyEq hevΦ, L ∘ β.symm, ?_, ?_⟩
      · rw [hevΦ.self_of_nhds]
        refine ContMDiffAt.comp _ ?_ (hβ'.contMDiffAt (β.open_target.mem_nhds (β.map_source hsrc)))
        rw [β.left_inv hsrc]
        exact (hLc z ⟨h3, hz'⟩).contMDiffAt
      · filter_upwards [hev, hevΦ] with y hy hy'
        show L (β.symm (Φ y)) = y
        rw [hy', β.left_inv (hΨsrc y hy), hLΨ y hy]
    · have hlt : ‖z‖ < 1 - 2 * ρ := by linarith [not_lt.1 h3]
      have hev : ∀ᶠ y in 𝓝 z, ‖y‖ < 1 - 2 * ρ :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const hlt
      have hevΦ : Φ =ᶠ[𝓝 z] fun y => J (D y) := hev.mono fun y hy => hsame y hy
      have hDz := hinU z (by linarith)
      refine ⟨((hJ _ hDz).comp z hDc.contMDiff.contMDiffAt).congr_of_eventuallyEq hevΦ,
        fun x => D.symm (Ji x), ?_, ?_⟩
      · rw [hevΦ.self_of_nhds]
        exact hDsc.contMDiff.contMDiffAt.comp _ (hJi _ hDz)
      · filter_upwards [hev, hevΦ] with y hy hy'
        show D.symm (Ji (Φ y)) = y
        rw [hy', hJJ _ (hinU y (by linarith)), D.symm_apply_apply]
  have hheight : ∀ z : ℂ, 1 - 3 * ρ < ‖z‖ → ‖z‖ < 1 + ρ → h (Φ z) = ε + k * (1 - ‖z‖) :=
    fun z h3 hz => by
    simp only [Φ, if_pos h3]
    rw [hβh _ (hΨsrc z ⟨h3, hz⟩)]
  have hdeep : ∀ z : ℂ, ‖z‖ ≤ 1 - 3 * ρ → ε + 2 * k * ρ < h (Φ z) := fun z hz => by
    rw [hsame z (by linarith)]
    by_cases hin : ‖z‖ ≤ 1 - ρ₁ / 2
    · have := hinner z hin
      show ε + 2 * k * ρ < s (D z)
      nlinarith
    · have hz0 : z ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hin hz
        linarith [not_le.1 hin]
      obtain ⟨-, -, hsz, -⟩ := hband z (hnearB z
        (abs_lt.2 ⟨by linarith [not_le.1 hin], by linarith⟩) hz0)
      show ε + 2 * k * ρ < s (D z)
      rw [hsz]
      nlinarith [mul_le_mul_of_nonneg_left hz hk.le]
  refine ⟨ε, ρ, Φ, hε, hεδ, hρ, by linarith, fun z hz => (hlocal z hz).1.contMDiffWithinAt,
    fun a ha b hb hab => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · -- injectivity
    have ha' := mem_ball_zero_iff.1 ha
    have hb' := mem_ball_zero_iff.1 hb
    by_cases ha3 : 1 - 3 * ρ < ‖a‖ <;> by_cases hb3 : 1 - 3 * ρ < ‖b‖
    · simp only [Φ, if_pos ha3, if_pos hb3] at hab
      have := β.injOn (hΨsrc a ⟨ha3, ha'⟩) (hΨsrc b ⟨hb3, hb'⟩) hab
      rw [← hLΨ a ⟨ha3, ha'⟩, this, hLΨ b ⟨hb3, hb'⟩]
    · by_cases ha2 : ‖a‖ < 1 - 2 * ρ
      · rw [hsame a ha2, hsame b (by linarith [not_lt.1 hb3])] at hab
        exact D.injective ((hJJ _ (hinU a (by linarith))).symm.trans
          ((congrArg Ji hab).trans (hJJ _ (hinU b (by linarith [not_lt.1 hb3])))))
      · have h1 := hheight a ha3 ha'
        have h2 := hdeep b (not_lt.1 hb3)
        rw [← hab, h1] at h2
        nlinarith [not_lt.1 ha2]
    · by_cases hb2 : ‖b‖ < 1 - 2 * ρ
      · rw [hsame a (by linarith [not_lt.1 ha3]), hsame b hb2] at hab
        exact D.injective ((hJJ _ (hinU a (by linarith [not_lt.1 ha3]))).symm.trans
          ((congrArg Ji hab).trans (hJJ _ (hinU b (by linarith)))))
      · have h1 := hheight b hb3 hb'
        have h2 := hdeep a (not_lt.1 ha3)
        rw [hab, h1] at h2
        nlinarith [not_lt.1 hb2]
    · rw [hsame a (by linarith [not_lt.1 ha3]), hsame b (by linarith [not_lt.1 hb3])] at hab
      exact D.injective ((hJJ _ (hinU a (by linarith [not_lt.1 ha3]))).symm.trans
        ((congrArg Ji hab).trans (hJJ _ (hinU b (by linarith [not_lt.1 hb3])))))
  · obtain ⟨hΦz, Φi, hΦi, hev⟩ := hlocal z hz
    have hcomp := mfderiv_comp z (hΦi.mdifferentiableAt (by simp))
      (hΦz.mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (show Φi ∘ Φ =ᶠ[𝓝 z] id from hev), mfderiv_id] at hcomp
    exact Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) Φi (Φ z))
      (by rw [← ContinuousLinearMap.coe_comp, ← hcomp]; exact injective_id)
  · have h3 : 1 - 3 * ρ < ‖z‖ := by linarith [(abs_lt.1 hz).1]
    simp only [Φ, if_pos h3, Ψ, hχ0 ‖z‖ (by linarith [(abs_lt.1 hz).1]), T₁.zero, zero_mul,
      add_zero, one_smul]
  · by_cases h3 : 1 - 3 * ρ < ‖z‖
    · rw [hheight z h3 (by linarith)]
      nlinarith
    · nlinarith [hdeep z (not_lt.1 h3)]

end FloerAnalysis.MOV

end
