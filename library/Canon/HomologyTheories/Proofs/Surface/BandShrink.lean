/-
Thinning a band until its closed strip is closed in the ambient space.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Thinning bands

A band in a space is an open embedding of the plane `ℝ × ℝ`; its core is the image of the line
`ℝ × {0}`.  When the core is closed, the band can be thinned, keeping the core pointwise, until
its closed strip, the image of `ℝ × [-1, 1]`, is closed too.

## Main results

* `HomologyTheories.exists_band_isClosed_strip`
-/

open Set Topology Filter Metric TopologicalSpace

namespace HomologyTheories

/-- A band with closed core in a metrisable space contains a band with the same core in which
every closed set inside the closed strip `ℝ × [-1, 1]` has a closed image in the whole space. -/
theorem exists_band_isClosed_strip {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {β : ℝ × ℝ → X} (hβ : IsOpenEmbedding β) (hcore : IsClosed (β '' (univ ×ˢ {0}))) :
    ∃ γ : ℝ × ℝ → X, IsOpenEmbedding γ ∧ (∀ s, γ (s, 0) = β (s, 0)) ∧
      range γ ⊆ range β ∧
      ∀ C : Set (ℝ × ℝ), IsClosed C → C ⊆ univ ×ˢ Icc (-1) 1 → IsClosed (γ '' C) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  -- the thickness allowed at `s` tends to zero at both ends of the core
  let O : Set (ℝ × ℝ) := {p | dist (β p) (β (p.1, 0)) < Real.exp (-|p.1|)}
  have hO : IsOpen O := by
    have := hβ.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  let K : Set (ℝ × ℝ) := Oᶜ ∪ {(0, 1)}
  have hK : IsClosed K := hO.isClosed_compl.union isClosed_singleton
  have hKne : K.Nonempty := ⟨(0, 1), Or.inr rfl⟩
  let δ : ℝ → ℝ := fun s => infDist (s, 0) K / 2
  have hδc : Continuous δ := ((continuous_infDist_pt K).comp (by fun_prop)).div_const 2
  have hδ : ∀ s, 0 < δ s := fun s => half_pos ((hK.notMem_iff_infDist_pos hKne).1 (by
    rintro (h | h)
    · exact h (show dist (β (s, 0)) (β (s, 0)) < _ by simpa using Real.exp_pos _)
    · simp at h))
  have hδO : ∀ s t, |t| ≤ δ s → (s, t) ∈ O := fun s t ht => by
    by_contra h
    have h1 : infDist (s, 0) K ≤ |t| := by
      simpa [Prod.dist_eq, Real.dist_eq] using
        infDist_le_dist_of_mem (x := ((s, 0) : ℝ × ℝ)) (show (s, t) ∈ K from Or.inl h)
    have h2 := hδ s
    simp only [δ] at ht h2
    linarith
  let φ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (p.1, δ p.1 * p.2)
      invFun := fun p => (p.1, p.2 / δ p.1)
      left_inv := fun p => by simp [(hδ p.1).ne']
      right_inv := fun p => Prod.ext rfl (mul_div_cancel₀ _ (hδ p.1).ne')
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.div (hδc.comp continuous_fst) fun p => (hδ p.1).ne') }
  have hγ : IsOpenEmbedding (β ∘ φ) := hβ.comp φ.isOpenEmbedding
  refine ⟨β ∘ φ, hγ, fun s => congrArg β (show φ (s, 0) = (s, 0) by simp [φ]),
    range_comp_subset_range _ _, fun C hC hCI => IsSeqClosed.isClosed ?_⟩
  intro x l hx hl
  choose p hpC hp using hx
  by_cases hb : ∃ R, ∃ᶠ n in atTop, |(p n).1| ≤ R
  · -- a bounded stretch of the strip is compact
    obtain ⟨R, hR⟩ := hb
    have hcpt : IsCompact (C ∩ (Icc (-R) R ×ˢ Icc (-1) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).inter_left hC
    have hmem : l ∈ (β ∘ φ) '' (C ∩ (Icc (-R) R ×ˢ Icc (-1) 1)) :=
      (hcpt.image hγ.continuous).isClosed.mem_of_frequently_of_tendsto
        (hR.mono fun n hn =>
          ⟨p n, ⟨hpC n, abs_le.1 hn, (hCI (hpC n)).2⟩, hp n⟩) hl
    exact image_mono inter_subset_left hmem
  -- otherwise the points approach the core, which is closed
  have hs : Tendsto (fun n => |(p n).1|) atTop atTop := by
    simp only [not_exists, not_frequently, not_le] at hb
    exact tendsto_atTop.2 fun b => (hb b).mono fun n hn => hn.le
  have hd : Tendsto (fun n => dist (x n) (β ((p n).1, 0))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => by
      have hn := abs_le.2 (hCI (hpC n)).2
      rw [← hp n]
      exact le_of_lt (hδO (p n).1 (δ (p n).1 * (p n).2) (by
        rw [abs_mul, abs_of_pos (hδ _)]
        exact mul_le_of_le_one_right (hδ _).le hn)))
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs)
  have hl' : Tendsto (fun n => β ((p n).1, 0)) atTop (𝓝 l) := hl.congr_dist hd
  obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ : l ∈ β '' (univ ×ˢ {0}) :=
    hcore.mem_of_tendsto hl' (Eventually.of_forall fun n =>
      ⟨((p n).1, 0), ⟨trivial, mem_singleton _⟩, rfl⟩)
  obtain rfl : t = 0 := ht
  have hps : Tendsto (fun n => ((p n).1, (0 : ℝ))) atTop (𝓝 (s, 0)) :=
    hβ.toIsInducing.tendsto_nhds_iff.2 hl'
  have hs' : Tendsto (fun n => |(p n).1|) atTop (𝓝 |s|) :=
    ((continuous_abs.comp continuous_fst).tendsto (s, (0 : ℝ))).comp
      (f := fun n => ((p n).1, (0 : ℝ))) hps
  exact absurd hs (not_tendsto_atTop_of_tendsto_nhds hs')

end HomologyTheories
