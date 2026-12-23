/-
A model of a lune gives an immersed lens.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LuneModel
import Canon.Lemmas.BorderedFloer.CurveFloer.LensChart
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep

/-!
# Immersed lenses from models of lunes

The arc of a model of a lune is straightened to a semicircle.  The region of the model then
contains the half disc, and the chart from the lens to the half disc, followed by the immersion of
the model, is an immersed lens: its lower side runs along the axis and its upper side along the
line.

## Main results

* `BorderedFloer.CurveFloer.exists_timeFunction`: smooth left inverses of embedded arcs.
* `BorderedFloer.CurveFloer.IsLuneModel.exists_immersedLens`: the immersed lens of a model.
-/

open Complex Set Filter FloerAnalysis.CPT
open scoped Topology ContDiff Manifold

noncomputable section

namespace BorderedFloer.CurveFloer

/-- An arc embedded on an interval has a smooth left inverse there. -/
theorem exists_timeFunction {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {a b : ℝ}
    (hinj : InjOn u (uIcc a b)) (hd : ∀ τ ∈ uIcc a b, deriv u τ ≠ 0) :
    ∃ L : ℂ → ℝ, ContDiff ℝ ∞ L ∧ ∀ τ ∈ uIcc a b, L (u τ) = τ := by
  set I := uIcc a b with hI
  let T : ℂ → Set ℝ := fun y => {w | ∀ τ ∈ I, u τ = y → w = τ}
  have hT : ∀ y, Convex ℝ (T y) := fun y w hw w' hw' p q _ _ hpq τ hτ hy => by
    rw [hw τ hτ hy, hw' τ hτ hy, ← add_smul, hpq, one_smul]
  obtain ⟨L, hL⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞)) hT
    fun y => by
      by_cases hy : y ∈ u '' I
      · obtain ⟨τ₀, hτ₀, rfl⟩ := hy
        -- the coordinate along the velocity at this time
        set q : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
          (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (deriv u τ₀))) with hq
        have hqd : q (deriv u τ₀) ≠ 0 := by
          have h0 := (normSq_pos.2 (hd τ₀ hτ₀)).ne'
          simpa [hq, normSq_apply] using h0
        have hg : ContDiff ℝ ∞ (q ∘ u) := q.contDiff.comp hu
        have hgd : HasDerivAt (q ∘ u) (q (deriv u τ₀)) τ₀ :=
          q.hasFDerivAt.comp_hasDerivAt τ₀ (hu.differentiable (by simp) τ₀).hasDerivAt
        have hgf := hgd.hasFDerivAt_equiv hqd
        set e := hg.contDiffAt.toOpenPartialHomeomorph (q ∘ u) hgf (by simp) with he
        have hsrc : τ₀ ∈ e.source :=
          hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgf (by simp)
        set V : Set ℝ := e.target ∩ e.symm ⁻¹' {σ | deriv (q ∘ u) σ ≠ 0} with hV
        have hVo : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target
          (isOpen_ne_fun (hg.continuous_deriv (by simp)) continuous_const)
        have hVs : ContDiffOn ℝ ∞ e.symm V := fun y hy => by
          have hσ := (hg.differentiable (by simp) (e.symm y)).hasDerivAt
          exact (e.contDiffAt_symm hy.1 (hσ.hasFDerivAt_equiv hy.2)
            hg.contDiffAt).contDiffWithinAt
        have hcl : IsClosed (u '' (I \ e.source)) :=
          ((isCompact_uIcc.diff e.open_source).image hu.continuous).isClosed
        have hmemV : q (u τ₀) ∈ V := by
          refine ⟨e.map_source hsrc, ?_⟩
          show deriv (q ∘ u) (e.symm (e τ₀)) ≠ 0
          rw [e.left_inv hsrc, hgd.deriv]
          exact hqd
        refine ⟨q ⁻¹' V ∩ (u '' (I \ e.source))ᶜ,
          inter_mem (q.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmemV))
            (hcl.isOpen_compl.mem_nhds fun ⟨σ, hσ, hσu⟩ => hσ.2 (hinj hσ.1 hτ₀ hσu ▸ hsrc)),
          fun y => e.symm (q y),
          (hVs.comp q.contDiff.contDiffOn fun y hy => hy.1).contMDiffOn, ?_⟩
        rintro z ⟨-, hz⟩ τ hτ rfl
        by_cases hτ' : τ ∈ e.source
        · exact e.left_inv hτ'
        · exact absurd ⟨τ, ⟨hτ, hτ'⟩, rfl⟩ hz
      · exact ⟨(u '' I)ᶜ, ((isCompact_uIcc.image hu.continuous).isClosed.isOpen_compl).mem_nhds hy,
          fun _ => 0, contMDiffOn_const, fun z hz τ hτ hτz => absurd ⟨τ, hτ, hτz⟩ hz⟩
  exact ⟨L, contMDiff_iff_contDiff.1 L.contMDiff, fun τ hτ => hL _ τ hτ rfl⟩

/-- A smooth inverse pair keeping the half plane and fixing the axis keeps the orientation. -/
theorem planeDet_pos_of_halfPlane {F G : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hFG : Function.RightInverse G F) (hfix : ∀ z : ℂ, z.im = 0 → G z = z)
    (hup : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (G z).im) (w : ℂ) : 0 < planeDet (fderiv ℝ G w) := by
  have hne : ∀ z, planeDet (fderiv ℝ G z) ≠ 0 := fun z h0 => by
    have h := planeDet_fderiv_comp (F := F) (G := G) (z := z) (hF.differentiable (by simp) _)
      (hG.differentiable (by simp) _)
    rw [show F ∘ G = id from funext hFG, fderiv_id, planeDet_id, h0, mul_zero] at h
    exact one_ne_zero h
  have hd : HasFDerivAt G (fderiv ℝ G 0) 0 := (hG.differentiable (by simp) 0).hasFDerivAt
  have h1 : fderiv ℝ G 0 1 = 1 := by
    have hc : HasDerivAt (fun r : ℝ => G (r : ℂ)) (fderiv ℝ G 0 1) 0 :=
      hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_id (0 : ℝ)).ofReal_comp (by simp)
    exact (hc.congr_of_eventuallyEq (.of_forall fun r => (hfix _ (by simp)).symm)).unique
      (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 : 0 ≤ (fderiv ℝ G 0 I).im := by
    have hline : HasDerivAt (fun r : ℝ => (r : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    have hc : HasDerivAt (fun r : ℝ => (G ((r : ℂ) * I)).im) (fderiv ℝ G 0 I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt_of_eq 0 hline (by simp))
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hc).mono_left
      (nhdsWithin_mono 0 fun r (hr : r ∈ Ioi (0 : ℝ)) => ne_of_gt hr)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
    rw [slope_def_field]
    simp only [ofReal_zero, zero_mul, hfix 0 (by simp), zero_im, sub_zero]
    exact div_nonneg (hup _ (by simp [hr.le])) hr.le
  have h0 : 0 < planeDet (fderiv ℝ G 0) := by
    refine lt_of_le_of_ne ?_ (hne 0).symm
    simp only [planeDet, h1, one_re, one_im, one_mul, zero_mul, sub_zero]
    exact h2
  have hcont : Continuous fun z => planeDet (fderiv ℝ G z) := by
    have h := hG.continuous_fderiv (by simp)
    unfold planeDet
    fun_prop
  by_contra hw
  obtain ⟨z, hz⟩ := intermediate_value_univ w 0 hcont ⟨not_lt.1 hw, h0.le⟩
  exact hne z hz

variable {ℓ : ℝ → ℂ} {s t : ℝ} {u : ℝ → ℂ} {f : ℂ → ℂ} {R : Set ℂ}

/-- A model of a lune gives an immersed lens whose lower side runs along the axis and whose upper
side runs along the line, inside each closed convex set that contains the arc of the line. -/
theorem IsLuneModel.exists_immersedLens (hM : IsLuneModel ℓ s t u f R)
    (hℓ : IsTransverseLine ℓ) :
    ∃ (K : ℂ → ℂ) (φ ψ : ℝ → ℝ), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = (ℓ s).re ∧ φ 1 = (ℓ t).re ∧ ψ (-1) = s ∧ ψ 1 = t ∧
      (∀ z ∈ lensC, 0 < planeDet (fderiv ℝ K z) ∧
        ∀ C : Set ℂ, Convex ℝ C → IsClosed C → ℓ '' uIcc s t ⊆ C → K z ∈ C) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        K (lensBot x) = (φ x : ℂ) ∧ K (lensTop x) = ℓ (ψ x) := by
  have hst : s ≠ t := fun h => hM.re_lt.ne (by rw [h])
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  -- the arc over the unit interval
  have hd : ∀ r, deriv (timeArc u s t) r = (t - s) • deriv u (s + r * (t - s)) := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => s + r * (t - s)) (t - s) r := by
      simpa using ((hasDerivAt_id r).mul_const (t - s)).const_add s
    exact ((hM.contDiff_arc.differentiable (by simp) _).hasDerivAt.scomp r h1).deriv
  have htime : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ uIcc s t := fun r hr => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨r, hr, by simp⟩
  have hus : u s = ((ℓ s).re : ℂ) := by
    rw [hM.arc_eq_start.self_of_nhds]
    exact Complex.ext (by simp) (by simp [hM.start_im])
  have hut : u t = ((ℓ t).re : ℂ) := by
    rw [hM.arc_eq_end.self_of_nhds]
    exact Complex.ext (by simp) (by simp [hM.end_im])
  have harc : Canon.PlaneCurves.IsHalfPlaneArc (timeArc u s t) := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _,
      (hM.contDiff_arc.comp (by fun_prop)).contDiffOn⟩, fun r hr => ?_, fun p hp q hq h => ?_,
      fun r hr => ?_, by simp [hus], by simp [hut], ?_, ?_⟩
    · rw [hd]
      exact smul_ne_zero hts (hM.deriv_arc_ne _ (htime r hr))
    · exact mul_right_cancel₀ hts (add_left_cancel (hM.injOn_arc (htime p hp) (htime q hq) h))
    · apply hM.arc_im_pos
      rcases lt_or_gt_of_ne hst with h | h
      · rw [uIoo_of_lt h]
        constructor <;> nlinarith [hr.1, hr.2]
      · rw [uIoo_of_gt h]
        constructor <;> nlinarith [hr.1, hr.2]
    · rw [hd, zero_mul, add_zero, hM.arc_eq_start.deriv_eq]
      simpa [hts] using hℓ.transverse s hM.start_im
    · rw [hd, one_mul, add_sub_cancel, hM.arc_eq_end.deriv_eq]
      simpa [hts] using hℓ.transverse t hM.end_im
  obtain ⟨F, G, hF, hG, hGF, hFG, hfix, hhalf, himg⟩ := harc.exists_straightening
  rw [timeArc_zero, timeArc_one, hus, hut, ofReal_re, ofReal_re, image_timeArc] at himg
  set m : ℝ := ((ℓ s).re + (ℓ t).re) / 2 with hm
  set c : ℝ := |(ℓ s).re - (ℓ t).re| / 2 with hc
  have hc' : c = ((ℓ t).re - (ℓ s).re) / 2 := by
    rw [hc, abs_of_nonpos (by linarith [hM.re_lt])]
    ring
  have hc0 : 0 < c := by rw [hc']; linarith [hM.re_lt]
  have hGfix : ∀ z : ℂ, z.im = 0 → G z = z := fun z hz => by
    conv_lhs => rw [← hfix z hz, hGF]
  have hGup : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (G z).im := fun z hz => (hhalf _).1 (by rwa [hFG z])
  -- the half disc goes into the region
  set S : Set ℂ := closedUpper ∩ Metric.ball (m : ℂ) c with hSdef
  have hSpre : IsPreconnected (G '' S) :=
    (((convex_halfSpace_ge (f := fun z : ℂ => z.im) ⟨fun _ _ => by simp, fun _ _ => by simp⟩
      0).inter (convex_ball _ _)).isPreconnected).image G hG.continuous.continuousOn
  have hSno : ∀ z ∈ G '' S, z ∉ u '' uIcc s t := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    have h := himg.subset (mem_image_of_mem F hmem)
    rw [hFG z] at h
    exact (mem_ball_iff_norm.1 hz.2).ne h.2
  have hSR : G '' S ⊆ R := fun z hz => by
    by_contra hzR
    obtain ⟨v, hvS, hv1, hv2⟩ := hSpre (interior (R ∪ closedUpperᶜ)) Rᶜ isOpen_interior
      hM.isCompact.isClosed.isOpen_compl
      (fun v hv => by
        by_cases hvR : v ∈ R
        · refine .inl (mem_interior_iff_mem_nhds.2 ?_)
          obtain ⟨O, hOo, hvO, hO⟩ := mem_nhdsWithin.1 (hM.mem_nhds v hvR (hSno v hv))
          refine mem_of_superset (hOo.mem_nhds hvO) fun x hx => ?_
          by_cases hxu : x ∈ closedUpper
          exacts [.inl (hO ⟨hx, hxu⟩), .inr hxu]
        · exact .inr hvR)
      (by
        have hmS : ((m : ℂ)) ∈ G '' S := ⟨m, ⟨show 0 ≤ ((m : ℂ)).im by simp,
          Metric.mem_ball_self hc0⟩, hGfix _ (by simp)⟩
        have hmR : ((m : ℂ)) ∈ R := (hM.mem_axis _ (by simp)).2
          ⟨by simp only [ofReal_re, hm]; linarith [hM.re_lt],
            by simp only [ofReal_re, hm]; linarith [hM.re_lt]⟩
        obtain ⟨O, hOo, hvO, hO⟩ := mem_nhdsWithin.1 (hM.mem_nhds _ hmR (hSno _ hmS))
        refine ⟨m, hmS, mem_interior_iff_mem_nhds.2
          (mem_of_superset (hOo.mem_nhds hvO) fun x hx => ?_)⟩
        by_cases hxu : x ∈ closedUpper
        exacts [.inl (hO ⟨hx, hxu⟩), .inr hxu])
      ⟨z, hz, hzR⟩
    obtain ⟨w, hw, rfl⟩ := hvS
    exact (interior_subset hv1).elim hv2 fun h => h (hGup w hw.1)
  have hdiscR : ∀ w : ℂ, 0 ≤ w.im → ‖w - m‖ ≤ c → G w ∈ R := fun w hwi hwn => by
    rcases hwn.eq_or_lt with he | hlt
    · have hws : w ∈ Canon.PlaneCurves.semicircle m c := ⟨hwi, he⟩
      rw [← himg] at hws
      obtain ⟨v, hv, rfl⟩ := hws
      rw [hGF v]
      exact hM.image_subset hv
    · exact hSR ⟨w, ⟨hwi, mem_ball_iff_norm.2 hlt⟩, rfl⟩
  -- the chart, cut off outside a neighbourhood of the lens
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := Canon.exists_contDiff_bump isCompact_lensC isOpen_lensDomain
    fun z hz => (lensC_bounds hz).1
  set Γ : ℂ → ℂ := fun z => χ z • ((m : ℂ) + (c : ℂ) * lensToHalfDisc z) with hΓ
  have hΓs : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.smul (contDiffAt_const.add (contDiffAt_const.mul
        (contDiffOn_lensToHalfDisc.contDiffAt (isOpen_lensDomain.mem_nhds (hχO hz)))))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with v hv
      simp [hΓ, image_eq_zero_of_notMem_tsupport hv]
  have hΓeq : ∀ z ∈ lensC, Γ =ᶠ[𝓝 z] fun v => (m : ℂ) + (c : ℂ) * lensToHalfDisc v :=
    fun z hz => by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with v hv
      simp [hΓ, hv]
  have hΓmem : ∀ z ∈ lensC, 0 ≤ (Γ z).im ∧ ‖Γ z - m‖ ≤ c := fun z hz => by
    obtain ⟨h1, h2⟩ := lensToHalfDisc_mem hz
    rw [(hΓeq z hz).self_of_nhds]
    refine ⟨by simp [mul_nonneg hc0.le h1], ?_⟩
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hc0.le]
    exact mul_le_of_le_one_right hc0.le h2
  obtain ⟨L, hLs, hL⟩ := exists_timeFunction hM.contDiff_arc hM.injOn_arc hM.deriv_arc_ne
  have hh : ContDiff ℝ ∞ lensHeight := by unfold lensHeight; fun_prop
  have hlows : ContDiff ℝ ∞ lensBot := Complex.ofRealCLM.contDiff.sub
    ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const)
  have hhighs : ContDiff ℝ ∞ lensTop := Complex.ofRealCLM.contDiff.add
    ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const)
  have hK : ContDiff ℝ ∞ (f ∘ G ∘ Γ) := hM.contDiff_map.comp (hG.comp hΓs)
  -- the corners
  have hcorner : Γ (-1) = ((ℓ s).re : ℂ) ∧ Γ 1 = ((ℓ t).re : ℂ) := by
    have hl : (-1 : ℂ) ∈ lensC ∧ (1 : ℂ) ∈ lensC := by
      constructor <;> simp [lensC, lensHeight]
    obtain ⟨h1, h2⟩ := lensToHalfDisc_corners
    rw [(hΓeq _ hl.1).self_of_nhds, (hΓeq _ hl.2).self_of_nhds]
    simp only [h1, h2, hc', hm]
    constructor <;> push_cast <;> ring
  have hidax : ∀ r ∈ Icc (ℓ s).re (ℓ t).re, f (G (r : ℂ)) = (r : ℂ) := fun r hr => by
    rw [hGfix _ (by simp)]
    exact hM.map_eq_self.self_of_nhdsSet _ ⟨by simp, by simpa using hr⟩
  have hlh : lensBot (-1) = -1 ∧ lensBot 1 = 1 ∧ lensTop (-1) = -1 ∧ lensTop 1 = 1 := by
    simp [lensBot, lensTop, lensHeight]
  refine ⟨f ∘ G ∘ Γ, fun x => (f (G (Γ (lensBot x)))).re, fun x => L (G (Γ (lensTop x))),
    hK, Complex.reCLM.contDiff.comp (hK.comp hlows), hLs.comp ((hG.comp hΓs).comp hhighs),
    ?_, ?_, ?_, ?_, fun z hz => ⟨?_, fun C hC hCcl hsub => ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · simp only [hlh.1, hcorner.1, hidax _ (left_mem_Icc.2 hM.re_lt.le), ofReal_re]
  · simp only [hlh.2.1, hcorner.2, hidax _ (right_mem_Icc.2 hM.re_lt.le), ofReal_re]
  · simp only [hlh.2.2.1, hcorner.1]
    rw [hGfix _ (by simp), ← hus]
    exact hL s left_mem_uIcc
  · simp only [hlh.2.2.2, hcorner.2]
    rw [hGfix _ (by simp), ← hut]
    exact hL t right_mem_uIcc
  · have hGR := hdiscR _ (hΓmem z hz).1 (hΓmem z hz).2
    rw [planeDet_fderiv_comp (hM.contDiff_map.differentiable (by simp) _)
        ((hG.comp hΓs).differentiable (by simp) _),
      planeDet_fderiv_comp (hG.differentiable (by simp) _) (hΓs.differentiable (by simp) _),
      (hΓeq z hz).fderiv_eq]
    refine mul_pos (hM.planeDet_pos _ hGR)
      (mul_pos (planeDet_pos_of_halfPlane hF hG hFG hGfix hGup _) ?_)
    have hdiff := (contDiffOn_lensToHalfDisc.contDiffAt
      (isOpen_lensDomain.mem_nhds (lensC_bounds hz).1)).differentiableAt (by simp)
    have hder : HasFDerivAt (fun v => (m : ℂ) + (c : ℂ) * lensToHalfDisc v)
        ((c : ℂ) • fderiv ℝ lensToHalfDisc z) z :=
      (hdiff.hasFDerivAt.const_mul (c : ℂ)).const_add _
    have hp := planeDet_lensToHalfDisc_pos (lensC_bounds hz).1
    rw [hder.fderiv]
    have he : planeDet ((c : ℂ) • fderiv ℝ lensToHalfDisc z) =
        c ^ 2 * planeDet (fderiv ℝ lensToHalfDisc z) := by
      simp [planeDet]
      ring
    rw [he]
    positivity
  · exact hM.map_subset C hC hCcl hsub
      (mem_image_of_mem f (hdiscR _ (hΓmem z hz).1 (hΓmem z hz).2))
  · have h1 := lensBot_mem hx
    have h2 := (hΓmem _ h1).2
    have hreal : Γ (lensBot x) = ((Γ (lensBot x)).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [ofReal_im, (hΓeq _ h1).self_of_nhds]
      simp [lensToHalfDisc_lower hx]
    have hseg : (Γ (lensBot x)).re ∈ Icc (ℓ s).re (ℓ t).re := by
      rw [hreal, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le] at h2
      rw [hm, hc'] at h2
      constructor <;> linarith [h2.1, h2.2]
    simp only [Function.comp_apply]
    rw [hreal, hidax _ hseg, ofReal_re]
  · have h1 := lensTop_mem hx
    have hws : Γ (lensTop x) ∈ Canon.PlaneCurves.semicircle m c := by
      refine ⟨(hΓmem _ h1).1, ?_⟩
      rw [(hΓeq _ h1).self_of_nhds, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hc0.le, lensToHalfDisc_upper hx, mul_one]
    rw [← himg] at hws
    obtain ⟨v, ⟨τ, hτ, rfl⟩, hv⟩ := hws
    simp only [Function.comp_apply]
    rw [← hv, hGF (u τ), hL τ hτ, hM.map_arc τ hτ]

end BorderedFloer.CurveFloer
