/-
Fields of readings as sections of the system of a cover; a curve along a centre.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Centre
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers

/-!
# Fields as sections

Fields in the charts of a cover that differ by the changes of frame, are smooth and real on the
edges and decay exponentially with their differentials at the ends form, cut off, a section of the
system of the cover, and the field patched from this section is the given one.  So do the readings
of a curve along a centre.

## Main results

* `BorderedFloer.Strips.SourceCover.exists_end_side`: how a chart runs to an end.
* `BorderedFloer.Strips.SourceCover.exists_section_of_fields`: sections from fields.
* `BorderedFloer.Strips.IsCentre.exists_curveSection`: the section of the curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace SourceCover

variable {d : ℕ} (C : SourceCover H u v Pm Pp E r) [BorderedRiemannSurface X]

/-- A field that decays exponentially with its differential at the ends keeps doing so when it is
cut off, and the cut-off field is smooth on the strip. -/
theorem exists_cutoff_decay [CompactSpace X] (hv : IsStripMap v Pm Pp) (i : Fin C.size)
    {g : X → Fin d → ℂ}
    (hsm : ContDiffOn ℝ ∞ (fun a => g ((C.chart i).invFun (toC a))) (toC ⁻¹' (C.chart i).target))
    (hdec : ∀ q ∈ Pm ∪ Pp, q ∈ C.nbhd i → ∃ δ > 0, ∃ R D : ℝ, ∀ a ∈ strip, R < |a.2| →
      toC a ∈ (C.chart i).target →
        ‖g ((C.chart i).invFun (toC a))‖ ≤ D * Real.exp (-δ * |a.2|) ∧
          ‖fderivWithin ℝ (fun a => g ((C.chart i).invFun (toC a))) strip a‖ ≤
            D * Real.exp (-δ * |a.2|)) :
    let f := chartField (C.chart i) (fun q => C.psi i q • g q)
    ContDiffOn ℝ ∞ f strip ∧ ∃ δ > 0, ∃ K : ℝ, ∀ a ∈ strip,
      ‖f a‖ ≤ K * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ f strip a‖ ≤ K * Real.exp (-δ * |a.2|) := by
  intro f
  set c := C.chart i
  have hc : Disjoint c.source (Pm ∪ Pp) := C.disjoint_source i
  set ξ := fun a : ℝ × ℝ => g (c.invFun (toC a))
  have hsrc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => C.psi i q • g q) c.source := by
    have hto : MapsTo (fun q => Complex.equivRealProdCLM (c.toFun q)) c.source
        (toC ⁻¹' c.target) := fun q hq => by
      rw [mem_preimage, toC, ContinuousLinearEquiv.symm_apply_apply]
      exact c.map_source' hq
    refine ((C.psi i).contMDiff.contMDiffOn.smul (hsm.contMDiffOn.comp
      (Complex.equivRealProdCLM.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_stripChart hv c hc)) hto)).congr fun q hq => ?_
    simp only [Pi.smul_apply', Function.comp_apply, ξ, toC, ContinuousLinearEquiv.symm_apply_apply]
    rw [show c.invFun (c.toFun q) = q from c.left_inv' hq]
  have hf : ContDiffOn ℝ ∞ f strip := contDiffOn_chartField hv c hc
    (C.isClosed_image hv i (isClosed_tsupport (C.psi i)) (C.psi_subset i))
    (fun q hq => by rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]) hsrc
  have hu : UniqueDiffOn ℝ strip := TR.uniqueDiffOn_stripSet
  have him : ∀ a : ℝ × ℝ, (toC a).im = a.2 := fun a => by
    simp [Complex.equivRealProdCLM_symm_apply]
  -- beyond some height the field vanishes or is the given one at an end
  have hfar : ∃ δ > 0, ∃ R D : ℝ, ∀ a ∈ strip, R < |a.2| →
      ‖f a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ f strip a‖ ≤ D * Real.exp (-δ * |a.2|) := by
    have hzero : ∀ s : Set (ℝ × ℝ), IsOpen s → (∀ a ∈ s, toC a ∉ c.region) →
        ∀ a ∈ strip ∩ s, f a = 0 ∧ fderivWithin ℝ f strip a = 0 := fun s hs hsr a ha => by
      have h0 : ∀ b ∈ s, f b = 0 := fun b hb =>
        chartField_of_notMem _ _ fun h => hsr b hb (c.target_eq.subset h).1
      refine ⟨h0 a ha.2, ?_⟩
      have hev : f =ᶠ[𝓝[strip] a] fun _ => 0 :=
        eventually_of_mem (nhdsWithin_le_nhds (hs.mem_nhds ha.2)) h0
      rw [hev.fderivWithin_eq_of_mem ha.1, fderivWithin_const_apply]
    by_cases hd : Disjoint (C.nbhd i) (Pm ∪ Pp)
    · obtain ⟨R, hR⟩ := (C.region_bounded i hd).subset_closedBall 0
      refine ⟨1, one_pos, R, 0, fun a ha haR => ?_⟩
      obtain ⟨h1, h2⟩ := hzero {a | R < |a.2|} (isOpen_lt continuous_const (by fun_prop))
        (fun b hb hr => (lt_irrefl R) (hb.trans_le (by
          simpa [him] using (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hr)))))
        a ⟨ha, haR⟩
      simp [h1, h2]
    obtain ⟨q, hqi, hq⟩ := not_disjoint_iff.1 hd
    obtain ⟨δ, hδ, R₁, D, hD⟩ := hdec q hq hqi
    have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → (∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
        w ∈ c.target ∧ c.invFun w ∈ N) → (∃ R₀, ∀ w ∈ c.region, R₀ < ε * w.im) →
        ∃ δ > 0, ∃ R D : ℝ, ∀ a ∈ strip, R < |a.2| →
          ‖f a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
            ‖fderivWithin ℝ f strip a‖ ≤ D * Real.exp (-δ * |a.2|) := by
      rintro ε hε hhigh ⟨R₀, hR₀⟩
      obtain ⟨R₂, hR₂⟩ := hhigh _ (C.eventually_psi_eq_one (.inl hq) hqi)
      refine ⟨δ, hδ, |R₀| + |R₁| + |R₂|, max D 0, fun a ha haR => ?_⟩
      have hR₁a : R₁ < |a.2| := by linarith [le_abs_self R₁, abs_nonneg R₀, abs_nonneg R₂]
      have habs : |a.2| = ε * a.2 ∨ |a.2| = -(ε * a.2) := by
        rcases hε with rfl | rfl <;> simpa [eq_comm, or_comm] using abs_choice a.2
      rcases habs with habs | habs
      · have hone : ∀ b ∈ strip, R₂ < ε * b.2 → toC b ∈ c.target ∧ f b = ξ b := fun b hb hbR => by
          obtain ⟨hT, h1⟩ := hR₂ (toC b)
            (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hb.1)
            (by rw [him]; exact hbR)
          rw [mem_ofPred_eq] at h1
          refine ⟨hT, ?_⟩
          show chartField c _ b = _
          rw [chartField_of_mem _ _ hT]
          show C.psi i (c.invFun (toC b)) • ξ b = ξ b
          rw [h1, one_smul]
        have hlt : R₂ < ε * a.2 := by linarith [le_abs_self R₂, abs_nonneg R₀, abs_nonneg R₁]
        obtain ⟨h1, h2⟩ := hD a ha hR₁a (hone a ha hlt).1
        have hev : f =ᶠ[𝓝[strip] a] ξ := eventually_of_mem (inter_mem_nhdsWithin strip
          ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hlt :
            {b : ℝ × ℝ | R₂ < ε * b.2} ∈ 𝓝 a)) fun b hb => (hone b hb.1 hb.2).2
        rw [(hone a ha hlt).2, hev.fderivWithin_eq_of_mem ha]
        exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
      · have hlt : ε * a.2 < R₀ := by
          linarith [neg_abs_le R₀, abs_nonneg R₁, abs_nonneg R₂]
        obtain ⟨h1, h2⟩ := hzero {b | ε * b.2 < R₀} (isOpen_lt (by fun_prop) continuous_const)
          (fun b hb hr => (lt_irrefl R₀) ((hR₀ _ hr).trans (by rw [him]; exact hb))) a ⟨ha, hlt⟩
        rw [h1, h2, norm_zero, norm_zero]
        exact ⟨mul_nonneg (le_max_right _ _) (Real.exp_pos _).le,
          mul_nonneg (le_max_right _ _) (Real.exp_pos _).le⟩
    have hnb := C.insert_source_mem_nhds hq hqi
    have hcv := C.coord_eq i ⟨q, hqi, hv.subset_boundary hq⟩
    rcases hq with hm | hp
    · obtain ⟨R, hR⟩ := C.region_bot i ⟨q, hqi, hm⟩
      refine key (-1) (.inr rfl) (fun N hN => ?_) ⟨-R, fun w hw => ?_⟩
      · obtain ⟨R', hR'⟩ := exists_high_bot hv hm c hnb hcv hN
        exact ⟨-R', fun w hw hlt => hR' w hw (by linarith)⟩
      · rw [hR] at hw
        linarith [show w.im < R from hw]
    · obtain ⟨R, hR⟩ := C.region_top i ⟨q, hqi, hp⟩
      refine key 1 (.inl rfl) (fun N hN => ?_) ⟨R, fun w hw => ?_⟩
      · obtain ⟨R', hR'⟩ := exists_high_top hv hp c hnb hcv hN
        exact ⟨R', fun w hw hlt => hR' w hw (by linarith)⟩
      · rw [hR] at hw
        linarith [show R < w.im from hw]
  refine ⟨hf, ?_⟩
  obtain ⟨δ, hδ, R, D, hD⟩ := hfar
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|))).exists_bound_of_continuousOn
    ((hf.continuousOn.prodMk (hf.continuousOn_fderivWithin hu (by simp))).mono
      (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨δ, hδ, max D (|B| * Real.exp (δ * |R|)), fun a ha => ?_⟩
  by_cases haR : R < |a.2|
  · exact ⟨(hD a ha haR).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
      (hD a ha haR).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  · have habs : |a.2| ≤ |R| := (not_lt.1 haR).trans (le_abs_self R)
    have h1 := (hB a ⟨ha.1, abs_le.1 habs⟩).trans (le_abs_self B)
    have h2 : |B| ≤ max D (|B| * Real.exp (δ * |R|)) * Real.exp (-δ * |a.2|) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp ?_)
      nlinarith
    exact ⟨((norm_fst_le _).trans h1).trans h2, ((norm_snd_le _).trans h1).trans h2⟩

omit [BorderedRiemannSurface X] in
/-- A point of a chart above a height, for a side, is there in absolute value. -/
private theorem lt_side {ε R₀ R₁ t : ℝ} (hε : ε = 1 ∨ ε = -1) (h0 : R₀ < ε * t)
    (h : |R₀| + |R₁| < |t|) : R₁ < ε * t := by
  rcases hε with rfl | rfl <;> rcases abs_choice t with e | e <;>
    linarith [neg_abs_le R₀, le_abs_self R₁, abs_nonneg R₁, abs_nonneg R₀]

/-- **The side of an end.**  A chart at a puncture at an end runs to it upwards, for `ε = 1`, or
downwards, for `ε = -1`, and only so. -/
theorem exists_end_side (hv : IsStripMap v Pm Pp) {i : Fin C.size} {q : X} (hq : q ∈ Pm ∪ Pp)
    (hqi : q ∈ C.nbhd i) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ((ε = 1 → q ∈ Pp) ∧ (ε = -1 → q ∈ Pm)) ∧
      (∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
        w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N) ∧
      ∀ R₁ : ℝ, ∃ R : ℝ, ∀ a : ℝ × ℝ, toC a ∈ (C.chart i).target → R < |a.2| →
        R₁ < ε * a.2 := by
  have hnb := C.insert_source_mem_nhds hq hqi
  have hcv := C.coord_eq i ⟨q, hqi, hv.subset_boundary hq⟩
  have him : ∀ a : ℝ × ℝ, (toC a).im = a.2 := fun a => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hfar : ∀ ε R₀ : ℝ, (ε = 1 ∨ ε = -1) → (∀ w ∈ (C.chart i).region, R₀ < ε * w.im) →
      ∀ R₁ : ℝ, ∃ R : ℝ, ∀ a : ℝ × ℝ, toC a ∈ (C.chart i).target → R < |a.2| →
        R₁ < ε * a.2 := fun ε R₀ hε hR R₁ => ⟨|R₀| + |R₁|, fun a ha =>
    lt_side hε (him a ▸ hR _ ((C.chart i).target_eq.subset ha).1)⟩
  rcases hq with hm | hp
  · obtain ⟨R, hR⟩ := C.region_bot i ⟨q, hqi, hm⟩
    refine ⟨-1, .inr rfl, ⟨fun h => by norm_num at h, fun _ => hm⟩, fun N hN => ?_,
      hfar _ (-R) (.inr rfl) fun w hw => ?_⟩
    · obtain ⟨R', hR'⟩ := exists_high_bot hv hm _ hnb hcv hN
      exact ⟨-R', fun w hw hlt => hR' w hw (by linarith)⟩
    · linarith [show w.im < R from hR.subset hw]
  · obtain ⟨R, hR⟩ := C.region_top i ⟨q, hqi, hp⟩
    refine ⟨1, .inl rfl, ⟨fun _ => hp, fun h => by norm_num at h⟩, fun N hN => ?_,
      hfar _ R (.inl rfl) fun w hw => ?_⟩
    · obtain ⟨R', hR'⟩ := exists_high_top hv hp _ hnb hcv hN
      exact ⟨R', fun w hw hlt => hR' w hw (by linarith)⟩
    · linarith [show R < w.im from hR.subset hw]

variable {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Sections from fields.**  Fields in the charts that differ by the changes of frame, are smooth,
real on the edges and decay exponentially at the ends are the patched field of a section. -/
theorem exists_section_of_fields [CompactSpace X] (hv : IsStripMap v Pm Pp) (hL : C.IsFrame L)
    {g : Fin C.size → X → Fin d → ℂ}
    (hcomp : ∀ i j q, q ∈ (C.chart i).source → q ∈ (C.chart j).source → L i j q (g j q) = g i q)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (fun a => g i ((C.chart i).invFun (toC a)))
      (toC ⁻¹' (C.chart i).target))
    (hreal : ∀ i, ∀ q ∈ (C.chart i).source, q ∈ (𝓡∂ 2).boundary X → g i q ∈ CR.realSubspace d)
    (hdec : ∀ i, ∀ q ∈ Pm ∪ Pp, q ∈ C.nbhd i → ∃ δ > 0, ∃ R D : ℝ, ∀ a ∈ strip, R < |a.2| →
      toC a ∈ (C.chart i).target →
        ‖g i ((C.chart i).invFun (toC a))‖ ≤ D * Real.exp (-δ * |a.2|) ∧
          ‖fderivWithin ℝ (fun a => g i ((C.chart i).invFun (toC a))) strip a‖ ≤
            D * Real.exp (-δ * |a.2|))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (C.system hv hL).sections p, ∀ i, ∀ q ∈ (C.chart i).source,
      CR.rep (η.1 i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) = C.psi i q • g i q ∧
        C.patch L η.1 i q = g i q := by
  set f := fun i => chartField (C.chart i) (fun q => C.psi i q • g i q)
  choose hf δ hδ K hK using fun i => C.exists_cutoff_decay hv i (hsm i) (hdec i)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i :=
    ((eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδ i)))).exists
        (f := 𝓝[>] (0 : ℝ)))
  have hedge : ∀ i a, a.1 = 0 ∨ a.1 = 1 → f i a ∈ CR.realSubspace d := fun i a ha => by
    by_cases hT : toC a ∈ (C.chart i).target
    · simp only [f, chartField_of_mem _ _ hT]
      refine Submodule.smul_mem _ _ (hreal i _ ((C.chart i).map_target' hT)
        (((C.chart i).symm_mem_boundary_iff hT).2 fun h' => ?_))
      rcases ha with h'' | h'' <;>
        simp [openStrip, Complex.equivRealProdCLM_symm_apply, h''] at h'
    · simp [f, chartField_of_notMem _ _ hT]
  obtain ⟨η, hη⟩ := (C.system hv hL).exists_section_of_decay hp2 hp (f := f)
    (fun i => (hf i).of_le (by simp))
    (fun i t => ⟨hedge i _ (.inl rfl), hedge i _ (.inr rfl)⟩) (K := ∑ i, |K i|) hδ₀
    (fun i a ha => by
      have hle : K i * Real.exp (-δ i * |a.2|) ≤ (∑ i, |K i|) * Real.exp (-δ₀ * |a.2|) :=
        mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (K j))
          (Finset.mem_univ i))) (Real.exp_le_exp.2 (by nlinarith [hδ₀' i, abs_nonneg a.2]))
          (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => abs_nonneg (K j))
      exact ⟨(hK i a ha).1.trans hle, (hK i a ha).2.trans hle⟩)
    fun j a ha => by
      have hmult : ∀ i, ((C.system hv hL).glue j i).mult a =
          chartField (C.chart j) (C.field L (fun i => ⇑(C.psi i))
            (fun i => ⇑(C.plateau i)) j i) a :=
        fun i => C.transfer_mult hv hL C.isWeight_psi C.isWeight_plateau j i ha
      simp only [hmult]
      by_cases hT : toC a ∈ (C.chart j).target
      · set q := (C.chart j).invFun (toC a)
        have hq : q ∈ (C.chart j).source := (C.chart j).map_target' hT
        have hqa : Complex.equivRealProdCLM ((C.chart j).toFun q) = a := by
          rw [(C.chart j).right_inv' hT]
          simp
        calc _ = ∑ i, (C.psi j q * (C.plateau i q * C.psi i q)) • g j q :=
              Finset.sum_congr rfl fun i _ => by
                rw [chartField_of_mem _ _ hT]
                show (C.psi j q * C.plateau i q) • L j i q _ = _
                rcases eq_or_ne (C.plateau i q) 0 with h0 | h0
                · simp [h0]
                · have hqi := C.mem_source hq (C.plateau_subset i (subset_tsupport _ h0))
                  rw [← hqa, show ((C.system hv hL).glue j i).map =
                      (C.transfer hv hL C.isWeight_psi C.isWeight_plateau j i).map from rfl,
                    C.holoMap_transfer hv hL C.isWeight_psi C.isWeight_plateau hq hqi]
                  simp only [f, chartField_coord _ _ hqi, map_smul, hcomp j i q hq hqi,
                    smul_smul, mul_assoc]
          _ = f j a := by
              rw [← Finset.sum_smul, ← Finset.mul_sum, C.sum_plateau_mul_psi, mul_one,
                show f j a = _ from chartField_of_mem _ _ hT]
      · simp [f, chartField_of_notMem _ _ hT]
  have hrep : ∀ i, ∀ q ∈ (C.chart i).source,
      CR.rep (η.1 i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) = C.psi i q • g i q :=
    fun i q hq => by
      rw [hη i (show _ ∈ strip by
        simpa [strip, closedStrip] using ((C.chart i).mem_region hq).2)]
      exact chartField_coord _ _ hq
  refine ⟨η, fun i q hq => ⟨hrep i q hq, ?_⟩⟩
  rw [SourceCover.patch]
  calc _ = ∑ j, (C.plateau j q * C.psi j q) • g i q := Finset.sum_congr rfl fun j _ => by
        rcases eq_or_ne (C.plateau j q) 0 with h0 | h0
        · simp [h0]
        · have hqj := C.mem_source hq (C.plateau_subset j (subset_tsupport _ h0))
          rw [hrep j q hqj, map_smul, hcomp i j q hq hqj, smul_smul]
    _ = _ := by rw [← Finset.sum_smul, C.sum_plateau_mul_psi, one_smul]

end SourceCover

namespace IsCentre

variable {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} [BorderedRiemannSurface X]
  {C : SourceCover H u v Pm Pp E r} {u₀ : X → H.Surface} {e : FlatSystem H}
  (hu₀ : IsCentre C u₀) (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hnear : ∀ i, Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
    u₀ p ∈ (C.readingChart i).source ∧ (u₀ p, u p) ∈ e.domain)
include hu₀ h hJ hnear

/-- **The curve is a section along a centre.**  Its field is the reading of the curve. -/
theorem exists_curveSection [CompactSpace X] (hv : IsStripMap v Pm Pp)
    (hL : C.IsFrame (C.frameChange u₀)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (C.system hv hL).sections p, ∀ i, ∀ q ∈ (C.chart i).source,
      CR.rep (η.1 i) (Complex.equivRealProdCLM ((C.chart i).toFun q)) =
          C.psi i q • C.fibreReading e u₀ i q (u q) ∧
        C.patch (C.frameChange u₀) η.1 i q = C.fibreReading e u₀ i q (u q) := by
  have hmem : ∀ i, ∀ q ∈ (C.chart i).source, u₀ q ∈ (C.readingChart i).source := fun i q hq => by
    by_cases hi : Disjoint (C.nbhd i) E
    · exact (hnear i hi q (C.mem_nbhd hq)).1
    · rw [hu₀.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi) (C.mem_nbhd hq)]
      exact C.mapsTo_readingChart i (C.mem_nbhd hq)
  refine C.exists_section_of_fields hv hL (g := fun i q => C.fibreReading e u₀ i q (u q))
    (fun i j q hi hj => ?_) (fun i => hu₀.contDiffOn_reading h (hnear i) hJ)
    (fun i q hq hb => hu₀.reading_real h (hnear i) hq hb) (fun i q hq hqi => ?_) hp2 hp
  · by_cases hE : q ∈ E
    · obtain rfl := C.puncture_unique q (.inr hE) i j (C.mem_nbhd hi) (C.mem_nbhd hj)
      simp
    · exact SourceCover.frameChange_fibreReading (hmem i q hi) (hmem j q hj)
        (fun he => hE ((hu₀.eq_puncture_iff q).1 he)) (u q)
  obtain ⟨ε, hε, -, hhigh, hfar⟩ := C.exists_end_side hv hq hqi
  obtain ⟨R₁, δ, hδ, D, hD⟩ := hu₀.exists_reading_bounds (e := e) h hJ hq hqi hε hhigh
  obtain ⟨R, hR⟩ := hfar R₁
  exact ⟨δ, hδ, R, D, fun a ha haR hT =>
    ⟨(hD a ha (hR a hT haR)).2.2.1, (hD a ha (hR a hT haR)).2.2.2⟩⟩

end IsCentre

end BorderedFloer.Strips
