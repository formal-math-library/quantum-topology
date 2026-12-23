/-
Orbits of the translations in limits of sequences of maps of the disk.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.HeegaardFloer.BigonModuli

/-!
# Orbits of translations and limits

The translations act properly on the non-constant maps of the closed disk: when maps tend to one
map and translates of them to a non-constant map, the second limit is a translate of the first.
A set of maps that is compact up to translation and in which every orbit is isolated has finitely
many orbits; so has a set of isolated orbits that persist along a family compact up to translation.

## Main results

* `FloerAnalysis.Persistence.exists_translate_eq_of_tendsto`: limits of translates are translates.
* `FloerAnalysis.Persistence.tendsto_translate`: translates tend to the translate of the limit.
* `FloerAnalysis.Persistence.eventually_exists_translate_eq`: a small translate has a given value.
* `FloerAnalysis.Persistence.finite_image_of_seq_compact`,
  `FloerAnalysis.Persistence.finite_orbits_of_persistence`: finitely many isolated orbits.
-/

open Filter Set Metric Topology HeegaardFloer

namespace FloerAnalysis.Persistence

variable {X : Type*} [TopologicalSpace X] {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- The translations by converging numbers of converging maps converge. -/
theorem tendsto_translate {ι : Type*} {l : Filter ι} {w : ι → C(closedBall (0 : ℂ) 1, X)}
    {τ : ι → ℝ} {σ : ℝ} (hw : Tendsto w l (𝓝 u)) (hτ : Tendsto τ l (𝓝 σ)) :
    Tendsto (fun i => translate (τ i) (w i)) l (𝓝 (translate σ u)) :=
  (continuous_comp_diskShift.tendsto (σ, u)).comp (hτ.prodMk_nhds hw)

/-- If maps tend to `u` and translates of them to a non-constant `u'`, then `u'` is a translate
of `u`. -/
theorem exists_translate_eq_of_tendsto [T2Space X] (hu' : ∃ z z', u' z ≠ u' z')
    {w : ℕ → C(closedBall (0 : ℂ) 1, X)} {τ : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 u))
    (hw' : Tendsto (fun n => translate (τ n) (w n)) atTop (𝓝 u')) :
    ∃ σ, translate σ u = u' := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    fun n => (abs_le.1 (abs_shiftParam_lt (τ n)).le : shiftParam (τ n) ∈ Icc (-1 : ℝ) 1)
  obtain ⟨z, z', hzz⟩ := hu'
  have hne : a ≠ 1 ∧ a ≠ -1 := by
    constructor <;> rintro rfl <;>
      refine hzz (eq_const_of_tendsto_comp (fun n => abs_shiftParam_lt _) (by simp) hlim
        (hw.comp hφ.tendsto_atTop) (hw'.comp hφ.tendsto_atTop) z z')
  have hmem : a ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ha.1 hne.2.symm, lt_of_le_of_ne ha.2 hne.1⟩
  have hA : ContinuousAt Real.artanh a := Real.strictMonoOn_artanh.continuousAt_of_image_mem_nhds
    (Ioo_mem_nhds hmem.1 hmem.2) (by rw [Real.artanh_bijOn.image_eq]; exact univ_mem)
  refine ⟨-(2 / Real.pi) * Real.artanh a, tendsto_nhds_unique (tendsto_translate
    (hw.comp hφ.tendsto_atTop) ?_) (hw'.comp hφ.tendsto_atTop)⟩
  exact ((hA.tendsto.comp hlim).const_mul _).congr fun n => artanh_shiftParam _

/-- The orbits of two limits are one when those of the terms are. -/
theorem setOf_isTranslate_eq_of_tendsto [T2Space X] (hu' : ∃ z z', u' z ≠ u' z')
    {w w' : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hπ : ∀ n, {v | IsTranslate (w n) v} = {v | IsTranslate (w' n) v})
    (hw : Tendsto w atTop (𝓝 u)) (hw' : Tendsto w' atTop (𝓝 u')) :
    {v | IsTranslate u v} = {v | IsTranslate u' v} := by
  choose τ hτ using fun n => GLUB.exists_translate_eq (u := w n) (v := w' n)
    ((hπ n).symm ▸ IsTranslate.refl (w' n) : w' n ∈ {v | IsTranslate (w n) v})
  obtain ⟨σ, hσ⟩ := exists_translate_eq_of_tendsto hu' hw (hw'.congr fun n => (hτ n).symm)
  exact (hσ ▸ GLUB.isTranslate_translate σ u : IsTranslate u u').setOf_eq.symm

/-- If a function is injective along small translates of `u` and continuous at them and at those
of maps tending to `u`, then eventually a small translate of each map has the value of `u`. -/
theorem eventually_exists_translate_eq {ι : Type*} {l : Filter ι}
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {a : ℝ} (ha : 0 < a)
    (hinj : InjOn (fun τ => f (translate τ u)) (Icc (-a) a))
    (hcont : ∀ τ ∈ Icc (-a) a, ContinuousAt f (translate τ u))
    {w : ι → C(closedBall (0 : ℂ) 1, X)} (hw : Tendsto w l (𝓝 u))
    (hw' : ∀ᶠ i in l, ∀ τ ∈ Icc (-a) a, ContinuousAt f (translate τ (w i))) :
    ∀ᶠ i in l, ∃ τ ∈ Icc (-a) a, f (translate τ (w i)) = f u := by
  have hna : -a ≤ a := by linarith
  have hu0 : translate 0 u = u := by
    rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  have hc : ∀ {v : C(closedBall (0 : ℂ) 1, X)}, (∀ τ ∈ Icc (-a) a, ContinuousAt f (translate τ v)) →
      ContinuousOn (fun τ => f (translate τ v)) (Icc (-a) a) := fun hv τ hτ =>
    ((hv τ hτ).tendsto.comp ((tendsto_translate tendsto_const_nhds tendsto_id))).mono_left
      nhdsWithin_le_nhds
  have hl := (hcont (-a) (left_mem_Icc.2 hna)).tendsto.comp
    (tendsto_translate hw tendsto_const_nhds)
  have hr := (hcont a (right_mem_Icc.2 hna)).tendsto.comp (tendsto_translate hw tendsto_const_nhds)
  have hbetween : ∀ᶠ i in l, f u ∈ uIcc (f (translate (-a) (w i))) (f (translate a (w i))) := by
    rcases (hc hcont).strictMonoOn_of_injOn_Icc' hna hinj with hm | hm
    · have h₁ := hm (left_mem_Icc.2 hna) h0 (by linarith)
      have h₂ := hm h0 (right_mem_Icc.2 hna) ha
      simp only [hu0] at h₁ h₂
      filter_upwards [hl.eventually_le_const h₁, hr.eventually_const_le h₂] with i hi hi'
      exact Icc_subset_uIcc ⟨hi, hi'⟩
    · have h₁ := hm (left_mem_Icc.2 hna) h0 (by linarith)
      have h₂ := hm h0 (right_mem_Icc.2 hna) ha
      simp only [hu0] at h₁ h₂
      filter_upwards [hr.eventually_le_const h₂, hl.eventually_const_le h₁] with i hi hi'
      exact Icc_subset_uIcc' ⟨hi, hi'⟩
  filter_upwards [hbetween, hw'] with i hi hi'
  exact intermediate_value_uIcc (f := fun τ => f (translate τ (w i)))
    ((uIcc_of_le hna).symm ▸ hc hi') hi |>.imp fun τ h => ⟨uIcc_of_le hna ▸ h.1, h.2⟩

/-- A set that is compact up to a relation `π` and in which the points near each point are
related to it has finitely many classes. -/
theorem finite_image_of_seq_compact {Ω Q : Type*} [TopologicalSpace Ω] {π : Ω → Q} {M : Set Ω}
    (hloc : ∀ u ∈ M, ∃ U ∈ 𝓝 u, ∀ v ∈ M ∩ U, π v = π u)
    (hseq : ∀ v : ℕ → Ω, (∀ n, v n ∈ M) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M, ∃ w : ℕ → Ω,
      (∀ n, w n ∈ M ∧ π (w n) = π (v (φ n))) ∧ Tendsto w atTop (𝓝 u)) :
    (π '' M).Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  choose v hv hπv using fun n => (e n).2
  obtain ⟨φ, hφ, u, hu, w, hw, hwu⟩ := hseq v hv
  obtain ⟨U, hU, hUπ⟩ := hloc u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hwu.eventually hU)
  have h : ∀ n ≥ N, ((e (φ n)) : Q) = π u := fun n hn => by
    rw [← hπv, ← (hw n).2, hUπ _ ⟨(hw n).1, hN n hn⟩]
  exact (hφ N.lt_succ_self).ne (e.injective
    (Subtype.ext ((h N le_rfl).trans (h (N + 1) N.le_succ).symm)))

/-- Solutions that are isolated up to translation and persist along a family which is compact up
to translation form finitely many orbits: translating moves two maps no further apart. -/
theorem finite_orbits_of_persistence {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e)
    {P : Type*} {l : Filter P} [l.NeBot] [l.IsCountablyGenerated]
    {M : P → Set C(closedBall (0 : ℂ) 1, X)} {M₀ : Set C(closedBall (0 : ℂ) 1, X)}
    (hinv : ∀ u ∈ M₀, ∀ τ, translate τ u ∈ M₀)
    (hloc : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ v ∈ M₀ ∩ U, IsTranslate v u)
    (hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ i in l, (M i ∩ U).Nonempty)
    (hcompact : ∀ (q : ℕ → P) (v : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto q atTop l →
      (∀ n, v n ∈ M (q n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u ∈ M₀,
        ∃ w : ℕ → C(closedBall (0 : ℂ) 1, X),
          (∀ n, IsTranslate (v (σ n)) (w n)) ∧ Tendsto w atTop (𝓝 u)) :
    {O | ∃ u ∈ M₀, O = {v | IsTranslate u v}}.Finite := by
  have himage : {O | ∃ u ∈ M₀, O = {v | IsTranslate u v}} =
      (fun u => {v | IsTranslate u v}) '' M₀ :=
    Set.ext fun O => ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
  rw [himage]
  refine finite_image_of_seq_compact (fun u hu => ?_) fun v hv => ?_
  · obtain ⟨U, hU, hUt⟩ := hloc u hu
    exact ⟨U, hU, fun w hw => ((hUt w hw).setOf_eq).symm⟩
  let g : C(X, W) := ⟨e, he.continuous⟩
  have hg : IsInducing fun f : C(closedBall (0 : ℂ) 1, X) => g.comp f :=
    (ContinuousMap.isEmbedding_postcomp g he).isInducing
  obtain ⟨L, hL⟩ := l.exists_antitone_basis
  have hpick : ∀ n : ℕ, ∃ q ∈ L n, ∃ a ∈ M q,
      dist (g.comp a) (g.comp (v n)) < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨q, ⟨a, ha, ha'⟩, hq⟩ := ((hexists (v n) (hv n) _
      (hg.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))).and (hL.mem n : ∀ᶠ q in l, q ∈ L n)).exists
    exact ⟨q, hq, a, ha, ha'⟩
  choose q hq a ha had using hpick
  obtain ⟨σ, hσ, u, hu, w, hw, hlim⟩ := hcompact q a (hL.tendsto hq) ha
  choose τ hτ using fun n => GLUB.exists_translate_eq (hw n)
  refine ⟨σ, hσ, u, hu, fun n => translate (τ n) (v (σ n)),
    fun n => ⟨hinv _ (hv _) _, (GLUB.isTranslate_translate _ _).setOf_eq⟩, ?_⟩
  refine hg.tendsto_nhds_iff.2 (Tendsto.congr_dist ((hg.continuous.tendsto u).comp hlim) ?_)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
  refine (ContinuousMap.dist_le (by simp only [Function.comp_apply]; positivity)).2 fun z => ?_
  rw [Function.comp_apply, ← hτ n]
  exact (ContinuousMap.dist_apply_le_dist (f := g.comp (a (σ n))) (g := g.comp (v (σ n)))
    (diskShift (τ n) z)).trans (had (σ n)).le

end FloerAnalysis.Persistence
