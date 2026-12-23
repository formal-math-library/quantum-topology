/-
The domains of a side flow seen on a sheet whose flow has a vanishing pattern.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchParam
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A vanishing pattern on the sheet of a side flow

Let a side flow cross a sheet so that at every saddle of a flow along the sheet one orbit from a
zero of index one to one of index two passes upwards, its two discs holding the separatrices of
the saddle.  A domain of the side flow is then one of the sheet, with corner at a saddle the
difference of the two states on that orbit.  With a vanishing pattern, a non-negative domain
between states one of which avoids all these orbits is zero on the sheet, and both avoid them.

## Main results

* `Canon.Sutured.SheetFlow.isDomain_of_sideFlow`
* `Canon.Sutured.SheetFlow.HasVanishingPattern.pattern`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A coordinate that vanishes on an axis has off it the sign of its derivative times that of the
other coordinate. -/
theorem eventually_sign_eq {ψ : E3 → E3} {U : Set E3} (hU : IsOpen U) (h0 : (0 : E3) ∈ U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (i : Fin 3) (hi : i ≠ 2)
    (hne : fderiv ℝ ψ 0 (EuclideanSpace.single i (1 : ℝ)) i ≠ 0)
    (hz : ∀ᶠ y : E3 in 𝓝 0, y i = 0 → y 2 = 0 → ψ y i = 0) :
    ∀ᶠ y : E3 in 𝓝 0, y 2 = 0 → y i ≠ 0 →
      (0 < ψ y i ↔ 0 < fderiv ℝ ψ 0 (EuclideanSpace.single i (1 : ℝ)) i * y i) := by
  set u : E3 := EuclideanSpace.single i (1 : ℝ)
  set a := fderiv ℝ ψ 0 u i
  have hc : ContinuousAt (fun y => fderiv ℝ ψ y u i) 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const))).continuousAt
      (hU.mem_nhds h0)
  have hpos : ∀ᶠ y in 𝓝 (0 : E3), 0 < a * fderiv ℝ ψ y u i :=
    (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.2 hne))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (hU.mem_nhds h0) hpos) hz)
  refine eventually_of_mem (Metric.ball_mem_nhds 0 (half_pos hr)) fun y hy hy2 hyi => ?_
  rw [mem_ball_zero_iff] at hy
  set y0 : E3 := y - y i • u with hy0
  have hyn : ‖y i • u‖ ≤ ‖y‖ := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    exact PiLp.norm_apply_le y i
  have hy0n : y0 ∈ Metric.ball (0 : E3) r := by
    rw [mem_ball_zero_iff]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hyr : y ∈ Metric.ball (0 : E3) r := by rw [mem_ball_zero_iff]; linarith
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y0 + t • (y i • u) ∈ Metric.ball (0 : E3) r := fun t ht => by
    have := (convex_ball (0 : E3) r).add_smul_sub_mem hy0n hyr ht
    rwa [hy0, sub_sub_cancel] at this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ψ (y0 + t • (y i • u)) i)
      (y i * fderiv ℝ ψ (y0 + t • (y i • u)) u i) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => y0 + t • (y i • u)) (y i • u) t := by
      simpa using ((hasDerivAt_id t).smul_const (y i • u)).const_add y0
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (((hψ.contDiffAt (hU.mem_nhds (hball (hseg t ht)).1.1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t h1)
    refine h2.congr_deriv ?_
    simp [map_smul]
  obtain ⟨t, ht, hval⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ψ (y0 + t • (y i • u)) i) _
    zero_lt_one (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hzero : ψ y0 i = 0 := (hball hy0n).2 (by simp [hy0, u])
    (by simp [hy0, u, hy2, hi.symm])
  simp only [zero_smul, add_zero, one_smul, hzero, sub_zero, div_one] at hval
  rw [show y0 + y i • u = y by rw [hy0, sub_add_cancel]] at hval
  have hk : 0 < a * fderiv ℝ ψ (y0 + t • (y i • u)) u i :=
    (hball (hseg t (Ioo_subset_Icc_self ht))).1.2
  rw [← hval]
  rcases lt_or_gt_of_ne hne with ha | ha
  · have hk' := neg_of_mul_pos_right hk ha.le
    rcases lt_or_gt_of_ne hyi with h1 | h1
    · exact iff_of_true (mul_pos_of_neg_of_neg h1 hk') (mul_pos_of_neg_of_neg ha h1)
    · exact iff_of_false (mul_neg_of_pos_of_neg h1 hk').not_gt
        (mul_neg_of_neg_of_pos ha h1).not_gt
  · have hk' := (pos_iff_pos_of_mul_pos hk).1 ha
    rcases lt_or_gt_of_ne hyi with h1 | h1
    · exact iff_of_false (mul_neg_of_neg_of_pos h1 hk').not_gt
        (mul_neg_of_pos_of_neg ha h1).not_gt
    · exact iff_of_true (mul_pos h1 hk') (mul_pos ha h1)

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {φ : N → ℂ} (G : SheetFlow o h s φ)

namespace SheetFlow

/-- Next to a saddle the two axes of the chart on the sheet are its separatrices. -/
theorem eventually_axes (z : Fin G.size) : ∀ᶠ q in 𝓝 (G.saddle z), φ q = 1 →
    (G.chart z q 1 = 0 → q ∈ unstableIn h G.field (G.saddle z)) ∧
      (G.chart z q 0 = 0 → q ∈ stableIn h G.field (G.saddle z)) := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  set e := G.chart z
  obtain ⟨hat, hpe, he0⟩ := G.chart_mem z
  obtain ⟨R, hR0, hR⟩ := exists_coordBox_subset (U := e.target) (e.open_target.mem_nhds
    (by have := e.map_source hpe; rwa [he0] at this))
  have hsmall : ∀ l, ∀ᶠ q in 𝓝 (G.saddle z), |e q l| ≤ R := fun l => by
    have hc : ContinuousAt (fun q => |e q l|) (G.saddle z) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.continuousAt.comp (e.continuousAt hpe)).abs
    refine (hc.eventually (gt_mem_nhds (show |e (G.saddle z) l| < R by simp [e, he0, hR0]))).mono
      fun q hq => hq.le
  filter_upwards [e.open_source.mem_nhds hpe, hsmall 0, hsmall 1] with q hq h0 h1 hq1
  have hq2 : e q 2 = 0 := (G.chart_sheet z q hq).2.1.1 hq1
  have hval : q = e.symm (point (e q 0) (e q 1) 0) := by
    conv_rhs => rw [← hq2, point_eta, e.left_inv hq]
  have hlim : ∀ {l : Filter ℝ} {f g : ℝ → ℝ}, Tendsto f l (𝓝 0) → Tendsto g l (𝓝 0) →
      Tendsto (fun t => e.symm (point (f t) (g t) 0)) l (𝓝 (G.saddle z)) := fun hf hg => by
    have hc : Continuous fun c : ℝ × ℝ => point c.1 c.2 0 :=
      (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
    have h3 : e.symm (point 0 0 0) = G.saddle z := by
      rw [show point 0 0 0 = e (G.saddle z) by rw [he0]; ext i; fin_cases i <;> rfl,
        e.left_inv hpe]
    have h00 : point 0 0 0 ∈ e.target := hR fun l => by fin_cases l <;> simp [hR0.le]
    rw [← h3]
    exact (e.continuousAt_symm h00).tendsto.comp ((hc.tendsto (0, 0)).comp (hf.prodMk_nhds hg))
  constructor <;> intro h0'
  · have hflow : ∀ t ≤ (0 : ℝ), θ t q = e.symm (point (e q 0 * Real.exp t) 0 0) := fun t ht => by
      have := G.flow_chart_symm hθ z hR (a := e q 0) (b := 0) (t := t) h0 (by simpa using hR0.le)
        (by rw [abs_mul, Real.abs_exp]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ht)).trans h0)
        (by simpa using hR0.le)
      conv_lhs => rw [hval, h0']
      simpa [e] using this
    refine (mem_unstableIn_iff G.contMDiff_field hθ).2 ⟨fun t ht => ?_, ?_⟩
    · rw [hflow t ht]
      refine (G.chart_sheet z _ (e.map_target (hR fun l => ?_))).1
      have : |e q 0 * Real.exp t| ≤ R := by
        rw [abs_mul, Real.abs_exp]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ht)).trans h0
      fin_cases l
      exacts [this, by simpa using hR0.le, by simpa using hR0.le]
    · refine (hlim ?_ tendsto_const_nhds).congr'
        ((eventually_le_atBot 0).mono fun t ht => (hflow t ht).symm)
      simpa using Real.tendsto_exp_atBot.const_mul (e q 0)
  · have hexp : ∀ t : ℝ, 0 ≤ t → |e q 1 * Real.exp (-t)| ≤ R := fun t ht => by
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans h1
    have hflow : ∀ t ≥ (0 : ℝ), θ t q = e.symm (point 0 (e q 1 * Real.exp (-t)) 0) := fun t ht => by
      have := G.flow_chart_symm hθ z hR (a := 0) (b := e q 1) (t := t) (by simpa using hR0.le) h1
        (by simpa using hR0.le) (hexp t ht)
      conv_lhs => rw [hval, h0']
      simpa [e] using this
    refine (mem_stableIn_iff G.contMDiff_field hθ).2 ⟨fun t ht => ?_, ?_⟩
    · rw [hflow t ht]
      refine (G.chart_sheet z _ (e.map_target (hR fun l => ?_))).1
      fin_cases l
      exacts [by simpa using hR0.le, hexp t ht, by simpa using hR0.le]
    · refine (hlim tendsto_const_nhds ?_).congr'
        ((eventually_ge_atTop 0).mono fun t ht => (hflow t ht).symm)
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (e q 1)

variable (F : SideFlow o h s) (a b : Fin G.size → Fin F.size)
  (hlow : ∀ z q, φ q = 1 → q ∈ unstableIn h G.field (G.saddle z) →
    q ∈ unstableIn h F.field (F.low (a z)))
  (hhigh : ∀ z q, φ q = 1 → q ∈ stableIn h G.field (G.saddle z) →
    q ∈ stableIn h F.field (F.high (b z)))

omit [T2Space N] [CompactSpace N] in
include hlow hhigh in
/-- The orbit through a saddle joins the two zeros. -/
theorem saddle_mem_connection (z : Fin G.size) : G.saddle z ∈ F.connection (a z) (b z) :=
  have hs := mem_unstableIn_self (G.saddle_mem z).1 (G.saddle_mem z).2.2
  ⟨hlow z _ (G.saddle_mem z).2.1 hs.1, hhigh z _ (G.saddle_mem z).2.1 hs.2⟩

include hlow hhigh in
/-- A domain of a side flow that crosses the sheet upwards at the saddles is one of the sheet. -/
theorem isDomain_of_sideFlow (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hreg : G.regular ⊆ F.regular)
    (hrise : ∀ z, 0 < rateAlong F.field (fun y => (φ y).im) (G.saddle z))
    {x y : Set N} {D : N → ℤ} (hD : F.IsDomain x y D) [DecidablePred (· ∈ x)]
    [DecidablePred (· ∈ y)] :
    G.IsDomain D fun z =>
      (if G.saddle z ∈ x then 1 else 0) - (if G.saddle z ∈ y then 1 else 0) := by
  obtain ⟨hloc, hsut, hcor⟩ := hD
  have hmono : ∀ q, 𝓝[G.regular] q ≤ 𝓝[F.regular] q := fun q => nhdsWithin_mono q hreg
  refine ⟨fun q hq => (hloc q (hreg hq)).filter_mono (hmono q),
    fun q hq _ hsq => (hsut q hq hsq).filter_mono (hmono q), fun z => ?_⟩
  obtain ⟨e, he, hpe, he0, ⟨be, hbe, hbo⟩, hfl, v, hv, hsum⟩ :=
    hcor (a z) (b z) _ (G.saddle_mem_connection F a b hlow hhigh z)
  obtain ⟨hat, hpc, hc0⟩ := G.chart_mem z
  obtain ⟨bc, hbc, hbco⟩ := G.chart_positive z
  let p := G.saddle z
  let c := G.chart z
  -- the change of coordinates
  set ψ : E3 → E3 := e ∘ c.symm with hψdef
  set U := c.target ∩ c.symm ⁻¹' e.source
  have hUo : IsOpen U := c.symm.continuousOn.isOpen_inter_preimage c.open_target e.open_source
  have h0t : (0 : E3) ∈ c.target := hc0 ▸ c.map_source hpc
  have hs0 : c.symm 0 = p := by rw [← hc0, c.left_inv hpc]
  have h0U : (0 : E3) ∈ U := ⟨h0t, by rw [mem_preimage, hs0]; exact hpe⟩
  have hψ : ContDiffOn ℝ ∞ ψ U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas he).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hat).mono inter_subset_left) inter_subset_right)
  let D' : E3 →L[ℝ] E3 := fderiv ℝ ψ 0
  let de : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) e p
  let dc : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) c p
  have hchain : ∀ w : E3, D' (dc w) = de w := fun w => by
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) ψ (c p) D' := by
      rw [hc0]
      exact ((hψ.contDiffAt (hUo.mem_nhds h0U)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    have h2 := ((contMDiffOn_of_mem_maximalAtlas hat).contMDiffAt
      (c.open_source.mem_nhds hpc)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hev : e =ᶠ[𝓝 p] ψ ∘ c := by
      filter_upwards [c.open_source.mem_nhds hpc] with q hq
      simp [hψdef, c.left_inv hq]
    exact (DFunLike.congr_fun ((h1.comp p h2).congr_of_eventuallyEq hev).mfderiv w).symm
  -- both frames are positive
  let B : Basis (Fin 3) ℝ E3 := be.reindex (finCongr finrank_euclideanSpace_fin)
  let C : Basis (Fin 3) ℝ E3 := bc.reindex (finCongr finrank_euclideanSpace_fin)
  have hB : ∀ k, de (B k) = EuclideanSpace.single k (1 : ℝ) := fun k => by
    rw [show B k = be ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))).symm k) from
      Basis.reindex_apply be _ k]
    exact (hbe _).trans rfl
  have hC : ∀ k, dc (C k) = EuclideanSpace.single k (1 : ℝ) := fun k => by
    rw [show C k = bc ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))).symm k) from
      Basis.reindex_apply bc _ k]
    exact (hbc _).trans rfl
  have hrepr : ∀ w i, B.repr w i = de w i := fun w i => by
    have hw : de w = ∑ k, B.repr w k • de (B k) := by
      conv_lhs => rw [← B.sum_repr w]
      rw [map_sum]
      simp only [map_smul]
    rw [hw]
    simp [hB, Fin.sum_univ_three]
    fin_cases i <;> simp
  have hdet : 0 < B.det C := by
    refine (B.orientation_eq_iff_det_pos C).1 ?_
    exact (Basis.orientation_reindex be _).trans
      ((congrArg _ (hbo.trans hbco.symm)).trans (Basis.orientation_reindex bc _).symm)
  rw [Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Basis.toMatrix_apply, hrepr] at hdet
  have hcol : ∀ k, de (C k) = D' (EuclideanSpace.single k 1) := fun k => by
    rw [← hC k, hchain]
  simp only [hcol] at hdet
  -- the field points up
  set X : E3 := dc (F.field p)
  have hX : D' X = EuclideanSpace.single 2 (1 : ℝ) := (hchain _).trans (hfl p hpe).1
  have hX2 : 0 < X 2 := by
    let u : E3 → ℝ := fun w => (φ (c.symm w)).im
    have hus : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u c.target :=
      (Complex.imCLM.contMDiff.comp hφ).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hat)
    have hud : HasFDerivAt u (fderiv ℝ u 0) 0 :=
      ((contMDiffOn_iff_contDiffOn.1 hus).contDiffAt
        (c.open_target.mem_nhds h0t)).differentiableAt (by simp) |>.hasFDerivAt
    have hu0 : u 0 = 0 := by simp [u, hs0, p, (G.saddle_mem z).2.1]
    have hrate : fderiv ℝ u 0 X = rateAlong F.field (fun y => (φ y).im) p := by
      have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u (c p) (fderiv ℝ u 0) := by
        rw [hc0]
        exact hud.hasMFDerivAt
      have h2 := ((contMDiffOn_of_mem_maximalAtlas hat).contMDiffAt
        (c.open_source.mem_nhds hpc)).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have hev : (fun y => (φ y).im) =ᶠ[𝓝 p] u ∘ c := by
        filter_upwards [c.open_source.mem_nhds hpc] with q hq
        simp [u, c.left_inv hq]
      exact (DFunLike.congr_fun ((h1.comp p h2).congr_of_eventuallyEq hev).mfderiv
        (F.field p)).symm
    have hline : HasDerivAt (fun t : ℝ => u (t • X)) (fderiv ℝ u 0 X) 0 :=
      hud.comp_hasDerivAt_of_eq (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const X)
        (by simp)
    obtain ⟨t, ht, htpos, htt⟩ := ((hline.tendsto_slope_zero_right.eventually
      (lt_mem_nhds (hrate.symm ▸ hrise z : 0 < fderiv ℝ u 0 X))).and
      (Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      (eventually_nhdsWithin_of_eventually_nhds
        (((continuous_id.smul continuous_const).tendsto'
          (0 : ℝ) (0 : E3) (zero_smul ℝ X)).eventually
          (c.open_target.mem_nhds h0t))))).exists
    simp only [zero_add, zero_smul, hu0, sub_zero, smul_eq_mul] at ht htt
    have hpu : 0 < u (t • X) := pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt htpos))
    have h3 := ((G.chart_sheet z _ (c.map_target htt)).2.2).1 hpu
    rw [c.right_inv htt] at h3
    exact (pos_iff_pos_of_mul_pos (by simpa using h3)).1 htpos
  -- the axes are kept
  have hsymm : Tendsto c.symm (𝓝 (0 : E3)) (𝓝 p) := hs0 ▸ (c.continuousAt_symm h0t).tendsto
  have haxes : ∀ᶠ w : E3 in 𝓝 0, w 2 = 0 →
      (w 1 = 0 → ψ w 1 = 0) ∧ (w 0 = 0 → ψ w 0 = 0) := by
    filter_upwards [hUo.mem_nhds h0U, hsymm.eventually (G.eventually_axes z)] with w hw hax hw2
    have h1 : φ (c.symm w) = 1 :=
      (G.chart_sheet z _ (c.map_target hw.1)).2.1.2 (by rw [c.right_inv hw.1]; exact hw2)
    have h2 := hax h1
    rw [c.right_inv hw.1] at h2
    obtain ⟨-, he1, he2⟩ := hfl _ hw.2
    exact ⟨fun h => he1.1 (hlow z _ h1 (h2.1 h)), fun h => he2.1 (hhigh z _ h1 (h2.2 h))⟩
  have haxis : ∀ i j : Fin 3, i ≠ 2 → j ≠ i → (∀ᶠ w : E3 in 𝓝 0, w 2 = 0 → w j = 0 → ψ w j = 0) →
      j ≠ 2 → D' (EuclideanSpace.single i (1 : ℝ)) j = 0 := fun i j hi hji hzero hj => by
    have hd : HasDerivAt (fun t : ℝ => ψ (t • EuclideanSpace.single i (1 : ℝ)) j)
        (D' (EuclideanSpace.single i (1 : ℝ)) j) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hψ.contDiffAt (hUo.mem_nhds h0U)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
          (by simp))
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : E3)
      (zero_smul ℝ (EuclideanSpace.single i (1 : ℝ)))).eventually hzero] with t ht
    exact ht (by simp [hi.symm]) (by simp [hji])
  have h10 := haxis 0 1 (by decide) (by decide) (haxes.mono fun w h a b => (h a).1 b) (by decide)
  have h01 := haxis 1 0 (by decide) (by decide) (haxes.mono fun w h a b => (h a).2 b) (by decide)
  set m : Fin 3 → Fin 3 → ℝ := fun i j => D' (EuclideanSpace.single j (1 : ℝ)) i with hm
  have hrow : ∀ i, m i 0 * X 0 + m i 1 * X 1 + m i 2 * X 2 = if i = 2 then 1 else 0 := fun i => by
    have h := congrArg (fun w : E3 => w i) hX
    conv_lhs at h => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr X]
    simp [map_smul, Fin.sum_univ_three, PiLp.single_apply] at h
    simp only [m]
    linear_combination h
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  simp only [m, h10, h01, Fin.reduceEq, if_false, if_true] at r0 r1 r2
  simp only [h10, h01] at hdet
  have hprod : 0 < m 0 0 * m 1 1 := by
    refine (pos_iff_pos_of_mul_pos (show 0 < m 0 0 * m 1 1 * 1 from ?_)).2 one_pos
    refine lt_of_lt_of_eq (mul_pos hdet hX2) ?_
    simp only [m]
    linear_combination (D' (EuclideanSpace.single 0 1) 0 * D' (EuclideanSpace.single 1 1) 1) * r2 -
      (D' (EuclideanSpace.single 1 1) 1 * D' (EuclideanSpace.single 0 1) 2) * r0 -
      (D' (EuclideanSpace.single 0 1) 0 * D' (EuclideanSpace.single 1 1) 2) * r1
  -- the quadrants
  have hs₀ := eventually_sign_eq hUo h0U hψ 0 (by decide) (left_ne_zero_of_mul hprod.ne')
    (haxes.mono fun w h a b => (h b).2 a)
  have hs₁ := eventually_sign_eq hUo h0U hψ 1 (by decide) (right_ne_zero_of_mul hprod.ne')
    (haxes.mono fun w h a b => (h b).1 a)
  have hct : Tendsto c (𝓝 p) (𝓝 (0 : E3)) := hc0 ▸ (c.continuousAt hpc).tendsto
  refine ⟨fun i j => if 0 < m 0 0 then v i j else v (!i) (!j), ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (c.open_source.mem_nhds hpc),
      nhdsWithin_le_nhds (e.open_source.mem_nhds hpe), nhdsWithin_le_nhds (hct.eventually hs₀),
      nhdsWithin_le_nhds (hct.eventually hs₁), self_mem_nhdsWithin]
      with q hqc hqe hq0 hq1 hqG hc0' hc1'
    have hqF := hreg hqG
    obtain ⟨-, hu, hst⟩ := hfl q hqe
    have hn1 : e q 1 ≠ 0 := fun h => hqF.2 (.inl (mem_iUnion.2 ⟨a z, .inl (hu.2 h)⟩))
    have hn0 : e q 0 ≠ 0 := fun h => hqF.2 (.inr (mem_iUnion.2 ⟨b z, .inr (hst.2 h)⟩))
    have hq2 : c q 2 = 0 := (G.chart_sheet z q hqc).2.1.1 hqG.1.2
    have he' : ψ (c q) = e q := by simp [hψdef, c.left_inv hqc]
    have i0 := hq0 hq2 hc0'
    have i1 := hq1 hq2 hc1'
    rw [he'] at i0 i1
    rw [hv q ⟨hqe, hqF⟩ hn0 hn1]
    change v (decide (0 < e q 0)) (decide (0 < e q 1)) = if 0 < m 0 0 then _ else _
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne') with hneg | hpos
    · have hneg1 : m 1 1 < 0 := neg_of_mul_pos_right hprod hneg.le
      have k0 : 0 < e q 0 ↔ ¬ 0 < c q 0 := i0.trans
        ⟨fun h h' => (mul_neg_of_neg_of_pos hneg h').not_gt h, fun h =>
          mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne (not_lt.1 h) hc0')⟩
      have k1 : 0 < e q 1 ↔ ¬ 0 < c q 1 := i1.trans
        ⟨fun h h' => (mul_neg_of_neg_of_pos hneg1 h').not_gt h, fun h =>
          mul_pos_of_neg_of_neg hneg1 (lt_of_le_of_ne (not_lt.1 h) hc1')⟩
      simp only [if_neg hneg.not_gt, k0, k1, decide_not]; rfl
    · have hpos1 : 0 < m 1 1 := (pos_iff_pos_of_mul_pos hprod).1 hpos
      have k0 : 0 < e q 0 ↔ 0 < c q 0 := i0.trans (mul_pos_iff_of_pos_left hpos)
      have k1 : 0 < e q 1 ↔ 0 < c q 1 := i1.trans (mul_pos_iff_of_pos_left hpos1)
      simp only [if_pos hpos, k0, k1]; rfl
  · split_ifs with hpos
    · convert hsum using 2 <;> congr 1
    · simp only [Bool.not_true, Bool.not_false]
      calc v false false - v true false - v false true + v true true
          = v true true - v false true - v true false + v false false := by ring
        _ = _ := by convert hsum using 2 <;> congr 1

include hlow hhigh in
/-- A state meets the orbit through a saddle only if it holds the saddle. -/
theorem saddle_mem_of_not_disjoint {z : Fin G.size}
    (hmid : IsConnected (F.connection (a z) (b z))) {x : Set N} (hx : F.IsState x)
    (hne : ¬Disjoint x (F.connection (a z) (b z))) : G.saddle z ∈ x := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F.contMDiff_field
  obtain ⟨σ, p, hp, rfl⟩ := hx
  obtain ⟨q, hq, hqM⟩ := not_disjoint_iff.1 hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  have hqi := connectedComponentIn_subset _ _ hi
  have h1 : F.low i = F.low (a z) := tendsto_nhds_unique
    ((mem_unstableIn_iff F.contMDiff_field hθ).1 hqi.1).2
    ((mem_unstableIn_iff F.contMDiff_field hθ).1 hqM.1).2
  have h2 : F.high (σ i) = F.high (b z) := tendsto_nhds_unique
    ((mem_stableIn_iff F.contMDiff_field hθ).1 hqi.2).2
    ((mem_stableIn_iff F.contMDiff_field hθ).1 hqM.2).2
  have hia : i = a z := Sum.inl.inj (F.injective (a₁ := .inl i) (a₂ := .inl (a z)) h1)
  have hib : σ i = b z := Sum.inr.inj (F.injective (a₁ := .inr (σ i)) (a₂ := .inr (b z)) h2)
  refine mem_iUnion.2 ⟨i, ?_⟩
  have hpi := hp i
  rw [hia] at hib hi hpi ⊢
  rw [hib] at hi hpi ⊢
  exact hmid.isPreconnected.subset_connectedComponentIn hpi subset_rfl
    (G.saddle_mem_connection F a b hlow hhigh z)

end SheetFlow

open SheetFlow in
/-- With a vanishing pattern a non-negative domain between states one of which avoids the orbits
through the saddles is zero on the sheet, and both avoid them. -/
theorem SheetFlow.HasVanishingPattern.pattern (hG : G.HasVanishingPattern)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (F : SideFlow o h s) (a b : Fin G.size → Fin F.size)
    {S : Set N} (hreg : G.regular = F.regular ∩ S)
    (hlow : ∀ z q, φ q = 1 → q ∈ unstableIn h G.field (G.saddle z) →
      q ∈ unstableIn h F.field (F.low (a z)))
    (hhigh : ∀ z q, φ q = 1 → q ∈ stableIn h G.field (G.saddle z) →
      q ∈ stableIn h F.field (F.high (b z)))
    (hrise : ∀ z, 0 < rateAlong F.field (fun y => (φ y).im) (G.saddle z))
    (hmid : ∀ z, IsConnected (F.connection (a z) (b z)))
    (x y : Set N) (D : N → ℤ) (hx : F.IsState x) (hy : F.IsState y) (hD : F.IsDomain x y D)
    (hpos : ∀ q ∈ F.regular, 0 ≤ D q)
    (hxy : (∀ z, Disjoint x (F.connection (a z) (b z))) ∨
      ∀ z, Disjoint y (F.connection (a z) (b z))) :
    (∀ q ∈ F.regular ∩ S, D q = 0) ∧
      ∀ z, Disjoint x (F.connection (a z) (b z)) ∧ Disjoint y (F.connection (a z) (b z)) := by
  classical
  have hsub : G.regular ⊆ F.regular := hreg ▸ inter_subset_left
  have hnot : ∀ {w : Set N} {z}, Disjoint w (F.connection (a z) (b z)) → G.saddle z ∉ w :=
    fun hd hw => disjoint_left.1 hd hw (G.saddle_mem_connection F a b hlow hhigh _)
  obtain ⟨hk, hd⟩ := hG D _ (G.isDomain_of_sideFlow F a b hlow hhigh hφ hsub hrise hD)
    (fun q hq => hpos q (hsub hq)) <| by
      rcases hxy with h | h
      · refine .inl fun z => ?_
        simp only [if_neg (hnot (h z))]
        split_ifs <;> omega
      · refine .inr fun z => ?_
        simp only [if_neg (hnot (h z))]
        split_ifs <;> omega
  refine ⟨fun q hq => hd q (hreg ▸ hq), fun z => ?_⟩
  have hiff : G.saddle z ∈ x ↔ G.saddle z ∈ y := by
    have := hk z
    split_ifs at this <;> tauto
  have hboth : G.saddle z ∉ x ∧ G.saddle z ∉ y := by
    rcases hxy with h | h
    · exact ⟨hnot (h z), hiff.not.1 (hnot (h z))⟩
    · exact ⟨hiff.not.2 (hnot (h z)), hnot (h z)⟩
  exact ⟨by_contra fun hne => hboth.1
      (G.saddle_mem_of_not_disjoint F a b hlow hhigh (hmid z) hx hne),
    by_contra fun hne => hboth.2 (G.saddle_mem_of_not_disjoint F a b hlow hhigh (hmid z) hy hne)⟩

end Canon.Sutured
