/-
The completed deformed maps to the disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The deformed maps completed by the ends

Completed by the ends of the strip and read in the disc the deformed maps depend continuously on
the parameter and the point; they stay in the disc, and near a point where the map is injective,
other than a centre, they are injective for all small parameters at once.

## Main results

* `BorderedFloer.Strips.DeformationData.tendsto_completion_deform`.
* `BorderedFloer.Strips.DeformationData.exists_injOn_completion_deform`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BorderedFloer.Strips.DeformationData

open StripCover StripCover.IsStripMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {P Q : Set X}

/-- For small parameters the completed maps stay in the disc. -/
theorem eventually_norm_completion_deform_le (hv : IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ r, ‖completion (D.deform b) P Q r‖ ≤ 1 := by
  filter_upwards [D.eventually_re_deform_mem hv] with b hb r
  rw [completion]
  split_ifs with hP hQ
  · simp
  · simp
  · exact norm_toDisc_le (hb r fun h => h.elim hP hQ)

/-- Near a puncture nothing changes. -/
theorem eventually_completion_deform_eq (hv : IsStripMap v P Q) {r₀ : X} (hr : r₀ ∈ P ∪ Q) :
    ∀ᶠ r in 𝓝 r₀, ∀ b, completion (D.deform b) P Q r = completion v P Q r := by
  set B : Set X := (⋃ i, D.core i) ∪
    {p | p ∉ P ∪ Q ∧ v p ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut}
  have hB : IsClosed B := D.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
    (isCompact_iUnion fun l => isCompact_closedBall _ _))
  have hrB : r₀ ∈ Bᶜ := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact D.inside i r₀ (D.core_subset i hi) (hv.subset_boundary hr)
    · exact h.1 hr
  filter_upwards [hB.isOpen_compl.mem_nhds hrB] with r hrB' b
  rw [completion, completion]
  split_ifs with hP hQ
  · rfl
  · rfl
  · refine congrArg toDisc (D.deform_eq_self b (fun i h => hrB' (.inl (mem_iUnion.2 ⟨i, h⟩)))
      fun l => ?_)
    by_contra hlt
    exact hrB' (.inr ⟨fun h => h.elim hP hQ,
      mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)

/-- **Continuity** at every parameter with values over the strip. -/
theorem tendsto_completion_deform_at (hv : IsStripMap v P Q) {b₁ : D.Parameter}
    (hb₁ : ∀ q ∉ P ∪ Q, (D.deform b₁ q).re ∈ Icc (0 : ℝ) 1) (r₀ : X) :
    Tendsto (fun a : D.Parameter × X => completion (D.deform a.1) P Q a.2) (𝓝 (b₁, r₀))
      (𝓝 (completion (D.deform b₁) P Q r₀)) := by
  by_cases hr : r₀ ∈ P ∪ Q
  · rw [(D.eventually_completion_deform_eq hv hr).self_of_nhds b₁]
    refine ((hv.continuous_completion.comp continuous_snd).tendsto (b₁, r₀)).congr' ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (D.eventually_completion_deform_eq hv hr)] with a ha using (ha a.1).symm
  have hdef : ContinuousAt (fun a : D.Parameter × X => D.deform a.1 a.2) (b₁, r₀) := by
    by_cases hex : ∃ i, r₀ ∈ (D.disc i).source
    · obtain ⟨i, hi⟩ := hex
      refine ContinuousAt.congr (f := fun a : D.Parameter × X =>
        D.value i + unfolding (D.cut i) (D.order i) (a.1.1 i) (D.disc i a.2)) ?_ ?_
      · exact continuousAt_const.add ((contDiff_unfolding (D.cut i)).continuous.continuousAt.comp
          (f := fun a : D.Parameter × X => (a.1.1 i, D.disc i a.2))
          ((((continuous_apply i).comp continuous_fst).comp continuous_fst).continuousAt.prodMk
            (((D.disc i).continuousAt hi).comp_of_eq continuous_snd.continuousAt rfl)))
      · filter_upwards [continuous_snd.continuousAt.eventually
          ((D.disc i).open_source.mem_nhds hi)] with a ha using (D.deform_of_mem a.1 ha).symm
    · have hr' : r₀ ∈ (⋃ i, D.core i)ᶜ := by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun i h => hex ⟨i, D.core_subset i h⟩
      refine ContinuousAt.congr (f := fun a : D.Parameter × X =>
        heightShift D.bump a.1.2 (v a.2)) ?_ ?_
      · exact (contDiff_heightShift D.bump).continuous.continuousAt.comp
          (f := fun a : D.Parameter × X => (a.1.2, v a.2))
          ((continuous_snd.comp continuous_fst).continuousAt.prodMk
            ((hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hr)).comp_of_eq
              continuous_snd.continuousAt rfl))
      · filter_upwards [continuous_snd.continuousAt.eventually
          (D.isClosed_iUnion_core.isOpen_compl.mem_nhds hr')] with a ha
        exact (D.deform_of_notMem_core a.1 fun i h => ha (mem_iUnion.2 ⟨i, h⟩)).symm
  have htd : ContinuousAt toDisc (D.deform b₁ r₀) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (exp_add_I_ne_zero (hb₁ r₀ hr))
  rw [completion_of_notMem hr]
  refine (htd.tendsto.comp hdef).congr' ?_
  filter_upwards [continuous_snd.continuousAt.eventually
    (hv.finite.isClosed.isOpen_compl.mem_nhds hr)] with a ha
  exact (completion_of_notMem ha).symm

/-- Continuity at the reference. -/
theorem tendsto_completion_deform (hv : IsStripMap v P Q) (r₀ : X) :
    Tendsto (fun a : D.Parameter × X => completion (D.deform a.1) P Q a.2) (𝓝 (0, r₀))
      (𝓝 (completion v P Q r₀)) := by
  simpa using D.tendsto_completion_deform_at hv (b₁ := 0)
    (by simpa using fun q hq => hv.strip q hq) r₀

/-- **Injectivity.** Near a point where the map is injective, not a centre, all small deformations
are injective. -/
theorem exists_injOn_completion_deform (hv : IsStripMap v P Q) {r₀ : X}
    (hsimple : DiscBranchedCover.IsSimplePoint (completion v P Q) r₀)
    (hc : ∀ i, r₀ ∈ (D.disc i).source → D.disc i r₀ ≠ 0) :
    ∃ U ∈ 𝓝 r₀, ∀ᶠ b in 𝓝 (0 : D.Parameter), InjOn (completion (D.deform b) P Q) U := by
  obtain ⟨U₀, hU₀, hinj⟩ := hsimple
  by_cases hr : r₀ ∈ P ∪ Q
  · refine ⟨_, inter_mem hU₀ (D.eventually_completion_deform_eq hv hr),
      .of_forall fun b a ha c hc h => ?_⟩
    rw [ha.2 b, hc.2 b] at h
    exact hinj ha.1 hc.1 h
  have hfree : (P ∪ Q)ᶜ ∈ 𝓝 r₀ := hv.finite.isClosed.isOpen_compl.mem_nhds hr
  by_cases hex : ∃ i, r₀ ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    set z₀ := D.disc i r₀
    set G : (Fin (D.order i - 1) → ℂ) × ℂ → (Fin (D.order i - 1) → ℂ) × ℂ :=
      fun a => (a.1, unfolding (D.cut i) (D.order i) a.1 a.2)
    have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_unfolding (D.cut i))
    set L := fderiv ℝ G (0, z₀)
    have hL : HasStrictFDerivAt G L (0, z₀) :=
      hG.contDiffAt.hasStrictFDerivAt (by simp)
    have hker : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have hd := hL.hasFDerivAt
      have h1 : a.1 = 0 := by
        have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := G (0, z₀))).comp
          ((0 : Fin (D.order i - 1) → ℂ), z₀) hd).unique
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Fin (D.order i - 1) → ℂ), z₀)))
        have := congrArg (fun M : _ →L[ℝ] (Fin (D.order i - 1) → ℂ) => M a) this
        simpa [ha] using this.symm
      obtain ⟨a1, a2⟩ := a
      obtain rfl : a1 = 0 := h1
      have h2 : HasFDerivAt (fun z => unfolding (D.cut i) (D.order i) 0 z)
          (((ContinuousLinearMap.snd ℝ (Fin (D.order i - 1) → ℂ) ℂ).comp L).comp
            (ContinuousLinearMap.inr ℝ _ ℂ)) z₀ :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := G (0, z₀))).comp ((0 : Fin (D.order i - 1) → ℂ),
          z₀) hd).comp z₀
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 z₀)
      rw [unfolding_zero] at h2
      have h3 := h2.unique ((hasDerivAt_pow (D.order i) z₀).hasFDerivAt.restrictScalars ℝ)
      have h4 := congrArg (fun M : ℂ →L[ℝ] ℂ => M a2) h3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ha,
        map_zero] at h4
      have hne : (D.order i : ℂ) * z₀ ^ (D.order i - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (D.order_pos i).ne') (pow_ne_zero _ (hc i hi))
      simp at h4
      rcases h4 with h4 | h4
      · simp [h4]
      · exact absurd (by rcases h4 with h4 | h4 <;> simp [h4]) hne
    set L' := (LinearEquiv.ofInjectiveEndo L.toLinearMap hker).toContinuousLinearEquiv
    have hL' : HasStrictFDerivAt G
        (L' : ((Fin (D.order i - 1) → ℂ) × ℂ) →L[ℝ] _) ((0 : Fin (D.order i - 1) → ℂ), z₀) :=
      hL.congr_fderiv (ContinuousLinearMap.ext fun a => rfl)
    set T := hL'.toOpenPartialHomeomorph G
    have hTcoe : (T : _ → _) = G := hL'.toOpenPartialHomeomorph_coe
    obtain ⟨s, hs, t, ht, hst⟩ :=
      mem_nhds_prod_iff.1 (T.open_source.mem_nhds hL'.mem_toOpenPartialHomeomorph_source)
    refine ⟨(D.disc i).source ∩ D.disc i ⁻¹' t ∩ (P ∪ Q)ᶜ, inter_mem (inter_mem
      ((D.disc i).open_source.mem_nhds hi) (((D.disc i).continuousAt hi).preimage_mem_nhds ht))
      hfree, ?_⟩
    filter_upwards [D.eventually_re_deform_mem hv,
      ((continuous_apply i).comp continuous_fst).tendsto' (0 : D.Parameter) 0 rfl
        |>.eventually hs] with b hb hbs a ha c hc' h
    rw [completion_of_notMem ha.2, completion_of_notMem hc'.2] at h
    have h1 := toDisc_inj (hb a ha.2) (hb c hc'.2) h
    rw [D.deform_of_mem b ha.1.1, D.deform_of_mem b hc'.1.1] at h1
    have h2 : T (b.1 i, D.disc i a) = T (b.1 i, D.disc i c) := by
      rw [hTcoe]
      exact Prod.ext rfl (add_left_cancel h1)
    exact (D.disc i).injOn ha.1.1 hc'.1.1
      (Prod.ext_iff.1 (T.injOn (hst (mk_mem_prod hbs ha.1.2))
        (hst (mk_mem_prod hbs hc'.1.2)) h2)).2
  · have hr' : r₀ ∈ (⋃ i, D.core i)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => hex ⟨i, D.core_subset i h⟩
    refine ⟨U₀ ∩ ((P ∪ Q)ᶜ ∩ (⋃ i, D.core i)ᶜ),
      inter_mem hU₀ (inter_mem hfree (D.isClosed_iUnion_core.isOpen_compl.mem_nhds hr')), ?_⟩
    filter_upwards [D.eventually_re_deform_mem hv, continuous_snd.tendsto' (0 : D.Parameter) 0 rfl
      |>.eventually (eventually_isHomeomorph_heightShift D.bump)] with b hb hh a ha c hc' h
    rw [completion_of_notMem ha.2.1, completion_of_notMem hc'.2.1] at h
    have h1 := toDisc_inj (hb a ha.2.1) (hb c hc'.2.1) h
    rw [D.deform_of_notMem_core b fun i hi => ha.2.2 (mem_iUnion.2 ⟨i, hi⟩),
      D.deform_of_notMem_core b fun i hi => hc'.2.2 (mem_iUnion.2 ⟨i, hi⟩)] at h1
    refine hinj ha.1 hc'.1 ?_
    rw [completion_of_notMem ha.2.1, completion_of_notMem hc'.2.1, hh.injective h1]

end BorderedFloer.Strips.DeformationData
