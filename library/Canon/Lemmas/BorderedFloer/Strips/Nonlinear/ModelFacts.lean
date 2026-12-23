/-
The deformed projections and cut-offs in the charts of an adapted cover.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model

/-!
# The facts asked of the models of a curve

In the charts of a cover adapted to deformation discs the deformed projection is, for small
parameters, a smooth model over the strip that is holomorphic at the zero parameter, at the heights
of the given points, and far up and down.  The coefficients are cut off by functions that are one
on the plateaus and static far up and down.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_chartModel_facts`: the models.
* `BorderedFloer.Strips.IsSimpleCurve.exists_chartCutoffs`: the cut-offs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {r : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The models.**  For small parameters the deformed projections in the charts of an adapted
cover are smooth models over the strip, holomorphic at the zero parameter; far up and down
nothing is deformed, and near the punctures at east infinity the deformation is holomorphic. -/
theorem IsSimpleCurve.exists_chartModel_facts (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (C : SourceCover H u v Pm Pp E r) (D : DeformationData v ι κ) {f : ι → Fin C.size} {s : ι → ℝ}
    (hf : Function.Injective f)
    (hdisc : ∀ l, D.core l ⊆ (C.chart (f l)).source ∧ C.nbhd (f l) ⊆ (D.disc l).source ∧
      0 < s l ∧ EqOn (C.chart (f l)).toFun (fun p => 1 / 2 + D.disc l p / (4 * s l))
        (C.chart (f l)).source)
    (hother : ∀ i ∉ range f, EqOn (C.chart i).toFun v (C.chart i).source ∧
      ∀ l, Disjoint (C.nbhd i) (D.core l))
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, D.centre l = v q) :
    ∃ (U : Set D.Parameter) (R : ℝ), IsOpen U ∧ 0 ∈ U ∧ 0 ≤ R ∧ ∀ i,
      let F := chartModel D f s i
      let W := chartPart (C.chart i)
      ContDiff ℝ ∞ (fun q : D.Parameter × ℂ => F q.1 q.2) ∧
        (∀ b ∈ U, ∀ a ∈ HeegaardFloer.strip ∩ W,
          ContDiffAt ℝ ∞ (fun q : D.Parameter × ℂ => pulledStructure (F q.1) q.2) (b, toC a)) ∧
        (∀ b ∈ U, ∀ a ∈ HeegaardFloer.strip ∩ W, (F b (toC a)).re ∈ Icc (0 : ℝ) 1) ∧
        (∀ a ∈ HeegaardFloer.strip ∩ W, wirtingerBar (F 0) (toC a) = 0) ∧
        (∀ a ∈ HeegaardFloer.strip ∩ W, R < |a.2| → ∀ b ∈ U,
          wirtingerBar (F b) (toC a) = 0 ∧ (F b (toC a)).re = a.1) ∧
        ∀ a ∈ HeegaardFloer.strip ∩ W, chartPoint (C.chart i) a ∈ E →
          ∀ᶠ a' in 𝓝[HeegaardFloer.strip ∩ W] a, ∀ b ∈ U, wirtingerBar (F b) (toC a') = 0 := by
  have := h.source.2
  have hv := h.isStripMap
  have hbd : ∀ {l : ι} {q : X}, q ∈ C.nbhd (f l) → q ∉ (𝓡∂ 2).boundary X := fun {l q} hq =>
    D.inside l q ((hdisc l).2.1 hq)
  obtain ⟨U, hUo, h0, hU⟩ := D.exists_isOpen_models hv
  obtain ⟨R₁, hR₁0, hR₁⟩ := D.exists_shiftModel_eventuallyEq
  -- the coordinates about the discs are bounded
  choose T hT using fun l => (C.region_bounded (f l) (disjoint_left.2 fun q hq hq' =>
    hbd hq (hv.subset_boundary hq'))).subset_closedBall 0
  refine ⟨U, R₁ + ∑ l, |T l|, hUo, h0,
    add_nonneg hR₁0 (Finset.sum_nonneg fun l _ => abs_nonneg _), fun i => ?_⟩
  by_cases hex : ∃ l, f l = i
  · obtain ⟨l, rfl⟩ := hex
    have hF : chartModel D f s (f l) = D.discModel l (s l) := by
      have hex : ∃ l', f l' = f l := ⟨l, rfl⟩
      rw [chartModel, dif_pos hex, hf hex.choose_spec]
    obtain ⟨-, hsub, hs, heq⟩ := hdisc l
    intro F W
    simp only [F, W, hF]
    refine ⟨D.contDiff_discModel l (s l), fun b hb a _ =>
      D.contDiffAt_pulledStructure_discModel hs.ne' (hU b hb).1 _, fun b hb a ha => ?_,
      fun a _ => D.wirtingerBar_discModel_zero l (s l) _, fun a ha haR => ?_, fun a ha haE => ?_⟩
    · have hT' := mem_target_of_mem_chartPart _ ha
      set p := (C.chart (f l)).invFun (toC a)
      have hp : p ∈ (C.chart (f l)).source := (C.chart (f l)).map_target' hT'
      have hpd : p ∈ (D.disc l).source := hsub ((C.source_eq (f l)).subset hp).1
      have hval : toC a = 1 / 2 + D.disc l p / (4 * s l) :=
        ((C.chart (f l)).right_inv' hT').symm.trans (heq hp)
      refine (hU b hb).2.2 l (s l) _ ?_
      rw [hval, add_sub_cancel_left, mul_div_cancel₀ _
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hs.ne'))]
      exact (D.disc l).map_source hpd
    · refine absurd haR (not_lt.2 ?_)
      have h1 : |a.2| ≤ T l := by
        simpa [Complex.equivRealProdCLM_symm_apply] using
          (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hT l ha.2))
      have h2 : |T l| ≤ ∑ l, |T l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (T l)) (Finset.mem_univ l)
      linarith [le_abs_self (T l)]
    · exact absurd (h.punctures.2.1 (Or.inr haE)) (hbd ((C.source_eq (f l)).subset
        ((C.chart (f l)).map_target' (mem_target_of_mem_chartPart _ ha))).1)
  have hF : chartModel D f s i = D.shiftModel := by rw [chartModel, dif_neg hex]
  obtain ⟨hvi, -⟩ := hother i fun ⟨l, hl⟩ => hex ⟨l, hl⟩
  intro F W
  simp only [F, W, hF]
  refine ⟨D.contDiff_shiftModel, fun b hb a _ =>
    D.contDiffAt_pulledStructure_shiftModel (hU b hb).1 _, fun b hb a ha => ?_,
    fun a _ => D.wirtingerBar_shiftModel_zero _, fun a ha haR b _ => ?_, fun a ha haE => ?_⟩
  · exact (hU b hb).2.1 _ (by simpa [Complex.equivRealProdCLM_symm_apply] using ha.1.1)
  · have hev := hR₁ (toC a) (by
      have : R₁ ≤ R₁ + ∑ l, |T l| :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => abs_nonneg _)
      simpa [Complex.equivRealProdCLM_symm_apply] using (this.trans_lt haR).le) b
    refine ⟨?_, by rw [hev.self_of_nhds]; simp [Complex.equivRealProdCLM_symm_apply]⟩
    rw [(wirtinger_congr hev).2]
    exact (wirtinger_of_differentiableAt differentiableAt_id).2
  · obtain ⟨l, hl⟩ := hE _ haE
    have hT' := mem_target_of_mem_chartPart _ ha
    have hval : toC a = D.centre l := by
      rw [hl, chartPoint, ← hvi ((C.chart i).map_target' hT')]
      exact ((C.chart i).right_inv' hT').symm
    have hne : ∀ l', ∀ᶠ w in 𝓝 (toC a), l' ≠ l → (D.bump l').rOut < dist w (D.centre l') :=
      fun l' => by
      by_cases hll : l' = l
      · exact Eventually.of_forall fun w h' => absurd hll h'
      · refine ((continuous_id.dist continuous_const).continuousAt.eventually
          (lt_mem_nhds ?_)).mono fun w hw _ => hw
        simp only [id_eq, hval]
        refine not_le.1 fun hle => disjoint_left.1 (hsep (Ne.symm hll))
          (mem_closedBall_self (D.bump l).rOut_pos.le) (mem_closedBall.2 hle)
    have hev : ∀ᶠ w in 𝓝 (toC a), ∀ b : D.Parameter, wirtingerBar (D.shiftModel b) w = 0 := by
      filter_upwards [eventually_eventually_nhds.2 ((eventually_all.2 hne).and
        (eventually_of_mem (closedBall_mem_nhds _ (D.bump l).rIn_pos) fun w hw => hw))] with w hw b
      have heq : D.shiftModel b =ᶠ[𝓝 w] fun z => z + Complex.I * b.2 l :=
        hw.mono fun z hz => heightShift_of_dist_le D.bump b.2
          ((congrArg (dist z) hval).symm.trans_le (mem_closedBall.1 hz.2)) fun l' hl' =>
            (hz.1 l' hl').le
      rw [(wirtinger_congr heq).2]
      exact (wirtinger_of_differentiableAt (differentiableAt_id.add_const _)).2
    exact nhdsWithin_le_nhds ((toC.continuous.continuousAt.eventually hev).mono
      fun a' ha' b _ => ha' b)

omit [Fintype ι] [Fintype κ] in
/-- **The cut-offs.**  Each chart of a cover has a smooth cut-off, carried by it and one on the
coordinates of its plateau, that is static far up and down and vanishes there unless the chart
reaches a puncture at the ends. -/
theorem IsSimpleCurve.exists_chartCutoffs (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (C : SourceCover H u v Pm Pp E r) :
    ∃ (χ : Fin C.size → ℝ × ℝ → ℝ) (R : ℝ), 0 ≤ R ∧ ∀ i,
      (ContDiff ℝ ∞ (χ i) ∧ (∀ a, χ i a ∈ Icc (0 : ℝ) 1) ∧
        tsupport (χ i) ∩ HeegaardFloer.strip ⊆ chartPart (C.chart i)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (∀ t, R < t → χ i (s, t) = χ i (s, R + 1)) ∧
        ∀ t, t < -R → χ i (s, t) = χ i (s, -(R + 1))) ∧
      (Disjoint (C.nbhd i) (Pm ∪ Pp) → ∀ a : ℝ × ℝ, R ≤ |a.2| → χ i a = 0) ∧
      ∀ q ∈ (C.chart i).source, q ∈ tsupport (C.plateau i) →
        χ i (Complex.equivRealProdCLM ((C.chart i).toFun q)) = 1 := by
  have := h.source.1
  have hv := h.isStripMap
  have key : ∀ i, ∃ (χ : ℝ × ℝ → ℝ) (R : ℝ), 0 ≤ R ∧
      (ContDiff ℝ ∞ χ ∧ (∀ a, χ a ∈ Icc (0 : ℝ) 1) ∧
        tsupport χ ∩ HeegaardFloer.strip ⊆ chartPart (C.chart i)) ∧
      (∃ top bot, ∀ a : ℝ × ℝ, (R < a.2 → χ a = top) ∧ (a.2 < -R → χ a = bot)) ∧
      (Disjoint (C.nbhd i) (Pm ∪ Pp) → ∀ a : ℝ × ℝ, R ≤ |a.2| → χ a = 0) ∧
      ∀ q ∈ (C.chart i).source, q ∈ tsupport (C.plateau i) →
        χ (Complex.equivRealProdCLM ((C.chart i).toFun q)) = 1 := by
    intro i
    by_cases hd : Disjoint (C.nbhd i) (Pm ∪ Pp)
    · obtain ⟨hK, hKt⟩ := C.isCompact_image_tsupport hd
      have hK' := hK.image Complex.equivRealProdCLM.continuous
      obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK'
        ((C.chart i).open_region.preimage toC.continuous) (by
          rintro _ ⟨w, hw, rfl⟩
          rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
          exact ((C.chart i).target_eq.subset (hKt hw)).1)
      obtain ⟨χ, hone, hzero, hmem⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
        (I := 𝓘(ℝ, ℝ × ℝ)) (n := (⊤ : ℕ∞)) hK'.isClosed hKL
      have hsupp : tsupport χ ⊆ L :=
        closure_minimal (fun a ha => by_contra fun h' => ha (hzero a h')) hL.isClosed
      obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
      have hfar : ∀ a : ℝ × ℝ, |R| < |a.2| → χ a = 0 := fun a ha => hzero a fun haL => by
        have h1 : |a.2| ≤ R := (norm_snd_le a).trans (mem_closedBall_zero_iff.1 (hR haL))
        linarith [le_abs_self R]
      refine ⟨χ, |R| + 1, by positivity, ⟨χ.contMDiff.contDiff, hmem,
        fun a ha => hLW (hsupp ha.1)⟩, ⟨0, 0, fun a => ⟨fun ha => hfar a ?_, fun ha => hfar a ?_⟩⟩,
        fun _ a ha => hfar a (by linarith), fun q _ hqt =>
          hone.self_of_nhdsSet _ (mem_image_of_mem _ (mem_image_of_mem _ hqt))⟩
      · linarith [le_abs_self a.2]
      · linarith [neg_le_abs a.2]
    -- a half HeegaardFloer.strip at one of the ends
    obtain ⟨q, hqi, hq⟩ := not_disjoint_iff.1 hd
    have hreg : ∃ σ R₀ : ℝ, (σ = 1 ∨ σ = -1) ∧ (C.chart i).region = {w | R₀ < σ * w.im} ∧
        Tendsto (fun r => σ * (v r).im) (𝓝[≠] q) atTop := by
      rcases hq with hq | hq
      · obtain ⟨R₀, hR₀⟩ := C.region_bot i ⟨q, hqi, hq⟩
        refine ⟨-1, -R₀, Or.inr rfl, by simp [hR₀], ?_⟩
        simpa only [Function.comp_def, neg_one_mul] using
          tendsto_neg_atBot_atTop.comp (h.tendsto.1 q hq)
      · obtain ⟨R₀, hR₀⟩ := C.region_top i ⟨q, hqi, hq⟩
        exact ⟨1, R₀, Or.inl rfl, by simp [hR₀], by simpa using h.tendsto.2 q hq⟩
    obtain ⟨σ, R₀, hσ, hregion, htend⟩ := hreg
    have hvi := C.coord_eq i ⟨q, hqi, h.punctures.2.1 (Or.inl hq)⟩
    obtain ⟨O, hO, hOq, hOv⟩ : ∃ O, IsOpen O ∧ q ∈ O ∧ ∀ p ∈ O, p ≠ q → R₀ + 1 < σ * (v p).im := by
      obtain ⟨O, hOsub, hO, hOq⟩ := _root_.mem_nhds_iff.1
        (eventually_nhdsWithin_iff.1 (htend.eventually (eventually_gt_atTop (R₀ + 1))))
      exact ⟨O, hO, hOq, hOsub⟩
    have hsrc : tsupport (C.plateau i) \ O ⊆ (C.chart i).source := fun p hp => by
      refine (C.source_eq i).symm.subset ⟨C.plateau_subset i hp.1, fun hp' => hp.2 ?_⟩
      rw [C.puncture_single i ⟨Or.inl hp', C.plateau_subset i hp.1⟩ ⟨Or.inl hq, hqi⟩]
      exact hOq
    have hlow : ∀ p ∈ (C.chart i).source, R₀ < σ * ((C.chart i).toFun p).im := fun p hp => by
      have := ((C.chart i).target_eq.subset ((C.chart i).map_source' hp)).1
      rwa [hregion] at this
    obtain ⟨R₁, hR₁, hR₁p⟩ : ∃ R₁ > R₀, ∀ p ∈ tsupport (C.plateau i) ∩ (C.chart i).source,
        R₁ ≤ σ * ((C.chart i).toFun p).im := by
      have hc : IsCompact (tsupport (C.plateau i) \ O) :=
        ((isClosed_tsupport _).inter hO.isClosed_compl).isCompact
      have hcont : ContinuousOn (fun p => σ * ((C.chart i).toFun p).im)
          (tsupport (C.plateau i) \ O) := continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn ((C.chart i).continuousOn_toFun.mono hsrc))
      rcases (tsupport (C.plateau i) \ O).eq_empty_or_nonempty with he | hne
      · refine ⟨R₀ + 1, by linarith, fun p hp => ?_⟩
        have hpO : p ∈ O := by_contra fun h' => (he.subset ⟨hp.1, h'⟩)
        rw [hvi hp.2]
        exact (hOv p hpO fun h' => ((C.source_eq i).subset hp.2).2 (h' ▸ hq)).le
      obtain ⟨p₀, hp₀, hmin⟩ := hc.exists_isMinOn hne hcont
      refine ⟨min (R₀ + 1) (σ * ((C.chart i).toFun p₀).im),
        lt_min (by linarith) (hlow p₀ (hsrc hp₀)), fun p hp => ?_⟩
      by_cases hpO : p ∈ O
      · rw [hvi hp.2]
        exact (min_le_left _ _).trans
          (hOv p hpO fun h' => ((C.source_eq i).subset hp.2).2 (h' ▸ hq)).le
      · exact (min_le_right _ _).trans (hmin ⟨hp.1, hpO⟩)
    set M := (R₀ + R₁) / 2 with hM
    have hRM : R₀ < M ∧ M < R₁ := ⟨by rw [hM]; linarith, by rw [hM]; linarith⟩
    set φ : ℝ × ℝ → ℝ := fun a => Real.smoothTransition ((σ * a.2 - M) / (R₁ - M))
    have hone : ∀ a : ℝ × ℝ, R₁ ≤ σ * a.2 → φ a = 1 := fun a ha =>
      Real.smoothTransition.one_of_one_le (by
        rw [one_le_div (sub_pos.2 hRM.2)]
        linarith)
    have hzero : ∀ a : ℝ × ℝ, σ * a.2 ≤ M → φ a = 0 := fun a ha =>
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hRM.2).le)
    have hsupp : tsupport φ ⊆ {a | M ≤ σ * a.2} :=
      closure_minimal (fun a ha => le_of_not_gt fun h' => ha (hzero a h'.le))
        (isClosed_le continuous_const (continuous_const.mul continuous_snd))
    refine ⟨φ, |M| + |R₁|, by positivity,
      ⟨Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const _),
        fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        fun a ha => ?_⟩,
      ⟨if σ = 1 then 1 else 0, if σ = 1 then 0 else 1, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩,
      fun h' => absurd h' hd, fun p hp hpt => hone _ (by simpa using hR₁p p ⟨hpt, hp⟩)⟩
    · show toC a ∈ (C.chart i).region
      rw [hregion]
      simpa [Complex.equivRealProdCLM_symm_apply] using hRM.1.trans_le (hsupp ha.1)
    · rcases hσ with rfl | rfl
      · rw [if_pos rfl]
        exact hone a (by linarith [le_abs_self R₁, abs_nonneg M])
      · rw [if_neg (by norm_num)]
        exact hzero a (by linarith [neg_le_abs M, abs_nonneg R₁])
    · rcases hσ with rfl | rfl
      · rw [if_pos rfl]
        exact hzero a (by linarith [neg_le_abs M, abs_nonneg R₁])
      · rw [if_neg (by norm_num)]
        exact hone a (by linarith [le_abs_self R₁, abs_nonneg M])
  choose χ R hR0 hχ hstat hbound hone using key
  refine ⟨χ, ∑ i, R i, Finset.sum_nonneg fun i _ => hR0 i, fun i => ?_⟩
  have hle : R i ≤ ∑ i, R i := Finset.single_le_sum (fun i _ => hR0 i) (Finset.mem_univ i)
  obtain ⟨top, bot, htb⟩ := hstat i
  refine ⟨hχ i, fun s _ => ⟨fun t ht => ?_, fun t ht => ?_⟩,
    fun hd a ha => hbound i hd a (hle.trans ha), hone i⟩
  · rw [(htb (s, t)).1 (hle.trans_lt ht), (htb (s, _)).1 (by linarith)]
  · rw [(htb (s, t)).2 (by linarith), (htb (s, _)).2 (by linarith)]

end BorderedFloer.Strips
