/-
An isotopy of the middle level carried out on one side of it, by a height flow alone.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.SlabPush

/-!
# Pushing the middle level to one side

An isotopy of compact support of the level zero of a height flow is carried out by a field changed
over the support in a slab above the level.  The trajectories that come to the level from points
below keep, and those that go from the level to points above the slab move with the isotopy.  No
gradient-like field is needed, so the same holds for the opposite flow and height.

## Main results

* `Sutured.Nice.exists_pushedAbove`: the field, the set where it changes and the traces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {Θ : ℝ → M → M}

/-- **The level pushed through a slab above it, with the traces.** -/
theorem exists_pushedAbove (h : IsHeightFlow v f Θ)
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {s ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s) (hvw : ∀ q, |f q| ≤ s → v q = w q)
    (hne : ∀ q, f q ∈ Icc (-ε) ε → v q ≠ 0)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (C : Set M) (u : ∀ q : M, TangentSpace (𝓡∂ 3) q), IsCompact C ∧
      C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ f q ∈ Ioo 0 ε} ∧ (∀ q ∈ C, ∃ t, Θ t q ∈ ι '' L) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∉ C, u q = w q) ∧
      (∀ q ∈ C, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (u q)) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      ∀ (v' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v' f Ξ →
        (∀ q, |f q| ≤ s → v' q = u q) →
        (∀ y ∈ ({w, u} : Set (∀ q : M, TangentSpace (𝓡∂ 3) q)), ∀ (c : ℝ → M) (t : ℝ),
          (IsMIntegralCurveAt c y t →
            0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (y (c t)))) ∧
          (IsMIntegralCurveAt c (fun q => -y q) t →
            0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -f q) (c t) (-y (c t))))) →
        (∀ p, -s ≤ f p → f p ≤ 0 → ascendingTrace u f p = ascendingTrace w f p) ∧
        ∀ p, ε ≤ f p → f p ≤ s →
          ascendingTrace (fun q => -u q) (fun q => -f q) p =
            ι '' (Φ.map 1 '' (ι ⁻¹' ascendingTrace (fun q => -w q) (fun q => -f q) p)) := by
  obtain ⟨C, u, hC, hCsub, hCL, hus, huoff, hrate, hfwd⟩ :=
    h.exists_pushedField hw hε hεs hvw hne hι hιe hιr hπ hL Φ
  refine ⟨C, u, hC, fun q hq => ⟨(hCsub hq).1, by linarith [(hCsub hq).2.1],
    by linarith [(hCsub hq).2.2]⟩, hCL, hus, huoff, hrate, fun v' Ξ h' hv' hmono => ?_⟩
  have hs0 : 0 ≤ s := hε.le.trans hεs
  have hw1 := fun c t => (hmono w (mem_insert _ _) c t)
  have hu1 := fun c t => (hmono u (mem_insert_of_mem _ rfl) c t)
  refine ⟨fun p hps hp0 => ?_, fun p hεp hps => ?_⟩
  · -- below the level nothing changes
    have hps' : |f p| ≤ s := abs_le.2 ⟨hps, hp0.trans hs0⟩
    rw [h.ascendingTrace_eq hs0 hvw (fun c t => (hw1 c t).1) hps',
      h'.ascendingTrace_eq hs0 hv' (fun c t => (hu1 c t).1) hps']
    ext q
    refine and_congr_right fun _ => and_congr_right fun hq0 => ?_
    have hkey := h.neg.tendsto_congr_above h'.neg (q := q) (p := p) fun x h1 h2 => by
      have h1' : f x ≤ 0 := by linarith
      have hxs : |f x| ≤ s := abs_le.2 ⟨by linarith, h1'.trans hs0⟩
      rw [hv' x hxs, hvw x hxs, huoff x fun hx => by linarith [(hCsub hx).2.1]]
    have hrev : ∀ A : ℝ → M → M, Tendsto (fun t => A t q) atBot (𝓝 p) ↔
        Tendsto (fun t => A (-t) q) atTop (𝓝 p) := fun A =>
      ⟨fun ht => ht.comp tendsto_neg_atTop_atBot, fun ht => by
        simpa [comp_def] using ht.comp (tendsto_neg_atBot_atTop (G := ℝ))⟩
    rw [hrev, hrev]
    exact hkey
  · -- above the slab the traces move
    have hps' : |f p| ≤ s := abs_le.2 ⟨by linarith, hps⟩
    have hdesc : ∀ {w₀ v₀ : ∀ q : M, TangentSpace (𝓡∂ 3) q} {A : ℝ → M → M},
        IsHeightFlow v₀ f A → (∀ q, |f q| ≤ s → v₀ q = w₀ q) →
        (∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c (fun q => -w₀ q) t →
          0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -f q) (c t) (-w₀ (c t)))) →
        ascendingTrace (fun q => -w₀ q) (fun q => -f q) p =
          {q | q ∈ range ι ∧ Tendsto (fun t => A t q) atTop (𝓝 p)} := by
      intro w₀ v₀ A hA hvw₀ hm
      rw [hA.neg.ascendingTrace_eq (w := fun q => -w₀ q) hs0
        (fun q hq => congrArg Neg.neg (hvw₀ q (by simpa using hq))) hm (by simpa using hps'), hιr]
      ext q
      refine ⟨fun ⟨hq, hq0, ht⟩ => ⟨⟨hq, neg_eq_zero.1 hq0⟩, ?_⟩,
        fun ⟨⟨hq, hq0⟩, ht⟩ => ⟨hq, neg_eq_zero.2 hq0, ht.comp tendsto_neg_atBot_atTop⟩⟩
      simpa [comp_def] using ht.comp (tendsto_neg_atTop_atBot (G := ℝ))
    rw [hdesc h hvw fun c t => (hw1 c t).2, hdesc h' hv' fun c t => (hu1 c t).2]
    have hiff := fun x => hfwd v' Ξ h' hv' p hεp hps x
    ext q
    constructor
    · rintro ⟨⟨y, rfl⟩, ht⟩
      obtain ⟨x, rfl⟩ := (Φ.map 1).surjective y
      exact ⟨_, ⟨x, ⟨mem_range_self x, (hiff x).1 ht⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, ⟨-, ht⟩, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, (hiff x).2 ht⟩

end Sutured.Nice
