/-
Isotopies of systems of circles can be run one after the other.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Composites of isotopies of circles

Two smooth embeddings of the circle with the same image differ by a diffeomorphism of the circle.
So an isotopy that starts at the circles at which another ends can follow it.

## Main results

* `FloerAnalysis.MOV.exists_diffeomorph_comp_eq`, `FloerAnalysis.MOV.isSmoothCircleIsotopy_trans`.
-/

noncomputable section

open Set Topology Function Filter
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E' X] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E'' N]

/-- A map into a manifold without boundary is smooth when its composite with a smooth
embedding is. -/
theorem contMDiff_of_smoothEmbedding_comp {f : X → N}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ f) {Φ : A → X}
    (hg : ContMDiff I 𝓘(ℝ, E'') ∞ (f ∘ Φ)) : ContMDiff I 𝓘(ℝ, E') ∞ Φ := by
  intro x
  have hΦ : Continuous Φ := hf.isEmbedding.continuous_iff.2 hg.continuous
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  have h := hF (Φ x)
  have hsrc : ∀ᶠ y in 𝓝 x, Φ y ∈ h.domChart.source :=
    hΦ.continuousAt.preimage_mem_nhds (h.domChart.open_source.mem_nhds h.mem_domChart_source)
  have key : ∀ᶠ y in 𝓝 x, h.domChart.symm (h.equiv.symm (h.codChart (f (Φ y)))).1 = Φ y := by
    filter_upwards [hsrc] with y hy
    have := h.writtenInCharts (show h.domChart (Φ y) ∈ (h.domChart.extend 𝓘(ℝ, E')).target by
      simpa using h.domChart.map_source hy)
    simp only [Function.comp_apply] at this
    simp [h.domChart.left_inv hy] at this
    simp [this, h.domChart.left_inv hy]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (key.mono fun y hy => hy.symm)
  have h1 : ContMDiffAt I 𝓘(ℝ, E'') ∞ (fun y => h.codChart (f (Φ y))) x :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).comp x
      (hg x)
  have h2 : ContMDiffAt I 𝓘(ℝ, E') ∞
      (fun y => (h.equiv.symm (h.codChart (f (Φ y)))).1) x :=
    ((ContinuousLinearMap.fst ℝ E' F).comp
      (h.equiv.symm : E'' →L[ℝ] E' × F)).contMDiff.contMDiffAt.comp x h1
  refine ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
    (h.domChart.open_target.mem_nhds ?_)).comp x h2
  have hy := hsrc.self_of_nhds
  have := h.writtenInCharts (show h.domChart (Φ x) ∈ (h.domChart.extend 𝓘(ℝ, E')).target by
    simpa using h.domChart.map_source hy)
  simp only [Function.comp_apply] at this
  simp [h.domChart.left_inv hy] at this
  simpa [this] using h.domChart.map_source hy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Two smooth embeddings of the circle with one image differ by a diffeomorphism of the
circle. -/
theorem exists_diffeomorph_comp_eq {f g : Circle → S}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ g) (h : range f = range g) :
    ∃ φ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, f ∘ φ = g := by
  have h1 : ∀ u, ∃ v, f v = g u := fun u => h.symm.subset (mem_range_self u)
  have h2 : ∀ v, ∃ u, g u = f v := fun v => h.subset (mem_range_self v)
  choose p hp using h1
  choose q hq using h2
  have hps : ContMDiff (𝓡 1) (𝓡 1) ∞ p := contMDiff_of_smoothEmbedding_comp hf
    ((funext hp : f ∘ p = g).symm ▸ hg.contMDiff)
  have hqs : ContMDiff (𝓡 1) (𝓡 1) ∞ q := contMDiff_of_smoothEmbedding_comp hg
    ((funext hq : g ∘ q = f).symm ▸ hf.contMDiff)
  exact ⟨{
    toFun := p
    invFun := q
    left_inv := fun u => hg.isEmbedding.injective (by rw [hq, hp])
    right_inv := fun v => hf.isEmbedding.injective (by rw [hp, hq])
    contMDiff_toFun := hps
    contMDiff_invFun := hqs }, funext hp⟩

/-- The concatenation in time of two smooth families, each of whose members is a member of one
of them. -/
theorem contMDiff_concat {K L : ℝ × Circle → S}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ K)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ L) (h : ∀ u, K (1, u) = L (0, u)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Circle =>
      if q.1 ≤ 1 / 2 then K (Real.smoothTransition (3 * q.1), q.2)
      else L (Real.smoothTransition (3 * q.1 - 2), q.2)) := by
  have hKa : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × Circle => K (Real.smoothTransition (3 * q.1), q.2) :=
    hK.comp (((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hLb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × Circle => L (Real.smoothTransition (3 * q.1 - 2), q.2) :=
    hL.comp (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  intro q
  by_cases hq : q.1 < 2 / 3
  · refine (hKa q).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hq] with r hr
    split_ifs with h'
    · rfl
    · have hr' : r.1 < 2 / 3 := hr
      rw [Real.smoothTransition.one_of_one_le (x := 3 * r.1) (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 3 * r.1 - 2) (by linarith), h]
  · refine (hLb q).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
      (show q.1 ∈ Ioi (1 / 2 : ℝ) by rw [mem_Ioi]; linarith)] with r hr
    rw [if_neg (not_le.2 (show 1 / 2 < r.1 from hr))]

variable {avoid : Set S} {n : ℕ} {γ γ' γ'' : Fin n → Circle → S}

/-- Isotopies of systems compose. -/
theorem isSmoothCircleIsotopy_trans (h : IsSmoothCircleIsotopy avoid γ γ')
    (h' : IsSmoothCircleIsotopy avoid γ' γ'') : IsSmoothCircleIsotopy avoid γ γ'' := by
  obtain ⟨F, hF, hF0, hF1, hFt⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGt⟩ := h'
  have hσ : ∀ i, ∃ j, (range fun u => F i (1, u)) = range fun u => G j (0, u) := fun i => by
    have h1 : (range fun u => F i (1, u)) ∈ range (range ∘ γ') :=
      hF1 ▸ mem_range_self (f := fun i => range fun u => F i (1, u)) i
    rw [← hG0] at h1
    obtain ⟨j, hj⟩ := h1
    exact ⟨j, hj.symm⟩
  choose σ hσ using hσ
  have hσinj : Injective σ := fun i i' hii => by
    by_contra hne
    have hd : Disjoint (range fun u => F i (1, u)) (range fun u => F i' (1, u)) :=
      (hFt 1 (by simp)).2 hne
    rw [hσ i, hσ i', hii, disjoint_self, bot_eq_empty, range_eq_empty_iff] at hd
    exact hd.false (1 : Circle)
  have hσsurj : Surjective σ := Finite.injective_iff_surjective.1 hσinj
  have hφ : ∀ i, ∃ φ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
      (fun u => G (σ i) (0, u)) ∘ φ = fun u => F i (1, u) := fun i =>
    exists_diffeomorph_comp_eq ((hGt 0 (by simp)).1 (σ i)).1 ((hFt 1 (by simp)).1 i).1 (hσ i).symm
  choose φ hφ using hφ
  let L : Fin n → ℝ × Circle → S := fun i p => G (σ i) (p.1, φ i p.2)
  have hL : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (L i) := fun i =>
    (hG (σ i)).comp (contMDiff_fst.prodMk ((φ i).contMDiff.comp contMDiff_snd))
  have hLr : ∀ i t, (range fun u => L i (t, u)) = range fun u => G (σ i) (t, u) := fun i t =>
    (φ i).surjective.range_comp fun u => G (σ i) (t, u)
  refine ⟨fun i q => if q.1 ≤ 1 / 2 then F i (Real.smoothTransition (3 * q.1), q.2)
      else L i (Real.smoothTransition (3 * q.1 - 2), q.2),
    fun i => contMDiff_concat (hF i) (hL i) fun u => (congrFun (hφ i) u).symm, ?_, ?_,
    fun t _ => ?_⟩
  · have : ∀ i u, (if (0 : ℝ) ≤ 1 / 2 then F i (Real.smoothTransition (3 * 0), u)
        else L i (Real.smoothTransition (3 * 0 - 2), u)) = F i (0, u) := fun i u => by
      rw [if_pos (by norm_num), mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]
    simpa only [this] using hF0
  · have : ∀ i u, (if (1 : ℝ) ≤ 1 / 2 then F i (Real.smoothTransition (3 * 1), u)
        else L i (Real.smoothTransition (3 * 1 - 2), u)) = L i (1, u) := fun i u => by
      rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]
    simp only [this, hLr]
    rw [← hG1]
    exact hσsurj.range_comp fun j => range fun u => G j (1, u)
  · by_cases ht : t ≤ 1 / 2
    · simp only [if_pos ht]
      exact hFt _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [if_neg ht]
      have hmem : Real.smoothTransition (3 * t - 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      refine ⟨fun i => ⟨((hGt _ hmem).1 (σ i)).1.comp_diffeomorph (φ i), ?_⟩, fun i j hij => ?_⟩
      · rw [hLr]; exact ((hGt _ hmem).1 (σ i)).2
      · change Disjoint (range fun u => L i (_, u)) (range fun u => L j (_, u))
        rw [hLr, hLr]
        exact (hGt _ hmem).2 (hσinj.ne hij)

end FloerAnalysis.MOV

end
