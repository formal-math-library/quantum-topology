import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.PL.AffineGerm

/-!
# Piecewise-linear paths leave a point along straight segments

A continuous path that is near a time a selection among finitely many affine maps is affine on a
short interval to either side of that time.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

/-- A selection among finitely many affine maps of the line, continuous to the right of `t`, is a
single affine map on a short interval to the right of `t`. -/
theorem exists_affine_germ_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t b : ℝ} (hb : t < b) (hf : ContinuousOn f (Icc t b)) (A : Finset (ℝ →ᵃ[ℝ] F))
    (hsel : ∀ s ∈ Icc t b, ∃ a ∈ A, f s = a s) :
    ∃ b' ∈ Ioc t b, ∃ u : F, ∀ s ∈ Icc t b', f s = f t + (s - t) • u := by
  classical
  have hfin : {y : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a y = a' y}.Finite := by
    have : {y : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a y = a' y} ⊆
        ⋃ p ∈ A.offDiag, {y : ℝ | p.1 y = p.2 y} := by
      rintro y ⟨a, ha, a', ha', hne, hy⟩
      exact mem_biUnion (show (a, a') ∈ A.offDiag from
        Finset.mem_offDiag.2 ⟨ha, ha', hne⟩) hy
    refine (Set.Finite.biUnion A.offDiag.finite_toSet fun p hp => ?_).subset this
    refine Set.Subsingleton.finite fun y hy z hz => ?_
    by_contra hyz
    refine (Finset.mem_offDiag.1 hp).2.2 ?_
    have hlin : p.1.linear = p.2.linear := by
      refine LinearMap.ext_ring ?_
      have h1 := p.1.linearMap_vsub y z
      have h2 := p.2.linearMap_vsub y z
      simp only [vsub_eq_sub] at h1 h2
      have h3 : (y - z) • p.1.linear 1 = (y - z) • p.2.linear 1 := by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, h1, h2,
          show p.1 y = p.2 y from hy, show p.1 z = p.2 z from hz]
      exact smul_right_injective F (sub_ne_zero.2 hyz) h3
    exact AffineMap.ext_linear hlin (p := y) hy
  obtain ⟨b', hb', hgen⟩ : ∃ b' ∈ Ioc t b,
      ∀ s ∈ Ioo t b', ∀ a ∈ A, ∀ a' ∈ A, a s = a' s → a = a' := by
    have h : ∀ᶠ s in 𝓝[>] t, s ∉ {y : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a y = a' y} := by
      have := (hfin.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
        (show t ∈ (({y : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ a y = a' y}) \ {t})ᶜ by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hts h
      exact hs ⟨h, ne_of_gt hts⟩
    obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    refine ⟨min c b, ⟨lt_min hc hb, min_le_right _ _⟩, fun s hs a ha a' ha' he => ?_⟩
    by_contra hne
    exact hcs ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ ⟨a, ha, a', ha', hne, he⟩
  obtain ⟨a, ha, hfa⟩ := hsel ((t + b') / 2) ⟨by linarith [hb'.1], by linarith [hb'.1, hb'.2]⟩
  have heq : EqOn f a (Ioo t b') :=
    PL.eqOn_of_selection_of_isPreconnected isPreconnected_Ioo
      (hf.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb'.2))) A
      (fun s hs => hsel s ⟨hs.1.le, hs.2.le.trans hb'.2⟩) hgen ha
      (⟨by linarith [hb'.1], by linarith [hb'.1]⟩ : (t + b') / 2 ∈ Ioo t b') hfa
  have hclo : EqOn f a (Icc t b') :=
    heq.of_subset_closure (hf.mono (Icc_subset_Icc_right hb'.2))
      a.continuous_of_finiteDimensional.continuousOn Ioo_subset_Icc_self
      (closure_Ioo hb'.1.ne).ge
  refine ⟨b', hb', a.linear 1, fun s hs => ?_⟩
  rw [hclo hs, hclo ⟨le_rfl, hb'.1.le⟩, add_comm, ← map_smul, smul_eq_mul, mul_one]
  simpa using (a.map_vadd t (s - t))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Read in a chart, a piecewise-linear path leaves each of its points forwards along a segment. -/
theorem exists_segment_germ {γ : ℝ → S} (hγ : IsPLPath γ) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hte : γ t ∈ e.source) :
    ∃ δ > 0, t + δ ≤ 1 ∧ ∃ u : ℂ, ∀ s ∈ Icc (0 : ℝ) δ,
      γ (t + s) ∈ e.source ∧ e (γ (t + s)) = e (γ t) + s • u := by
  have hp : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨w, hw, A, hA⟩ := hγ.2 e he ⟨t, hp⟩ hte
  have hγc : ContinuousOn γ (Icc 0 1) := continuousOn_iff_continuous_domRestrict.2 hγ.1
  rw [nhds_subtype_eq_comap, mem_comap] at hw
  obtain ⟨W, hW, hWw⟩ := hw
  have h1 : ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ e.source :=
    (hγc t hp).eventually (e.open_source.mem_nhds hte)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨b, hb, hbW⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (mem_nhdsWithin_of_mem_nhds (inter_mem hW h1) : W ∩ _ ∈ 𝓝[≥] t)
  have hbm : t < min b 1 := lt_min hb ht.2
  have hI : ∀ s ∈ Icc t (min b 1), s ∈ Icc (0 : ℝ) 1 ∧ s ∈ W ∧ γ s ∈ e.source := fun s hs => by
    have h01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2.trans (min_le_right _ _)⟩
    have h := hbW ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    exact ⟨h01, h.1, h.2 h01⟩
  obtain ⟨b', hb', u, hu⟩ := exists_affine_germ_right (f := e ∘ γ) hbm
    (e.continuousOn.comp (hγc.mono fun s hs => (hI s hs).1) fun s hs => (hI s hs).2.2) A
    fun s hs => hA ⟨s, (hI s hs).1⟩ (hWw (hI s hs).2.1)
  refine ⟨b' - t, sub_pos.2 hb'.1, by linarith [hb'.2, min_le_right b (1 : ℝ)], u, fun s hs => ?_⟩
  have hs' : t + s ∈ Icc t b' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(hI _ ⟨hs'.1, hs'.2.trans hb'.2⟩).2.2, ?_⟩
  simpa using hu _ hs'

/-- A piecewise-linear path run backwards is one. -/
theorem isPLPath_reverse {γ : ℝ → S} (hγ : IsPLPath γ) : IsPLPath fun t => γ (1 - t) := by
  classical
  have hm : ∀ q : Icc (0 : ℝ) 1, 1 - (q : ℝ) ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨by linarith [q.2.2], by linarith [q.2.1]⟩
  let τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun q => ⟨1 - q.1, hm q⟩
  have hτ : Continuous τ := (continuous_const.sub continuous_subtype_val).subtype_mk hm
  refine ⟨hγ.1.comp hτ, fun e he q hq => ?_⟩
  refine PL.IsAffineSelectionAt.comp (κ := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (hγ.2 e he (τ q) hq) ?_ hτ.continuousAt
  exact PL.isAffineSelectionAt_of_eventually_eq_affine
    (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) (Eventually.of_forall fun y => by simp [τ])

/-- Read in a chart, a piecewise-linear path reaches each of its points along a segment. -/
theorem exists_segment_germ_left {γ : ℝ → S} (hγ : IsPLPath γ) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hte : γ t ∈ e.source) :
    ∃ δ > 0, 0 ≤ t - δ ∧ ∃ u : ℂ, ∀ s ∈ Icc (0 : ℝ) δ,
      γ (t - s) ∈ e.source ∧ e (γ (t - s)) = e (γ t) + s • u := by
  obtain ⟨δ, hδ, h1, u, hu⟩ := exists_segment_germ (isPLPath_reverse hγ) he
    (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using hte)
  refine ⟨δ, hδ, by linarith, u, fun s hs => ?_⟩
  simpa [sub_add_eq_sub_sub] using hu s hs

end BordismPresentation.StringNets
