/-
A slab turned upside down.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Reach

/-!
# Turning a slab upside down

With the opposite function and the opposite field a slab is a slab from its top face to its
bottom face, and its flow lines are those of the slab run backwards.

## Main results

* `BordismPresentation.Handle.FlowLine.neg`: flow lines run backwards.
* `BordismPresentation.Handle.IsSlab.reverse`: the reversed slab.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}

/-- A flow line of the field is, run backwards, a flow line of the opposite field. -/
theorem FlowLine.neg {τ : ℝ} {x y : W} (h : FlowLine I X p τ x y) :
    FlowLine I (fun z => -X z) p τ y x := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hc⟩ := h
  refine ⟨hτ, fun t => γ (τ - t), by simp, by simp, ?_, fun s hs =>
    hc (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have e : ((-1 : ℝ) • X) = fun z => -X z := funext fun z => neg_one_smul ℝ (X z)
  exact e ▸ hγ.reverse

variable [IsManifold I ∞ W]

/-- A slab turned upside down is a slab. -/
theorem IsSlab.reverse (h : IsSlab I J f X p a b e₀ e₁) :
    IsSlab I J (fun x => -f x) (fun x => -X x) p (-b) (-a) e₁ e₀ where
  contMDiff := h.contMDiff.neg
  mem_Icc x := ⟨neg_le_neg (h.mem_Icc x).2, neg_le_neg (h.mem_Icc x).1⟩
  lt_apply := neg_lt_neg h.apply_lt
  apply_lt := neg_lt_neg h.lt_apply
  contMDiffAt x hx := (h.contMDiffAt x hx).neg_section
  mfderiv_apply x hx := by
    have e : mfderiv I 𝓘(ℝ, ℝ) (fun z => -f z) x = -mfderiv I 𝓘(ℝ, ℝ) f x := mfderiv_neg
    rw [e]
    show -(mfderiv I 𝓘(ℝ, ℝ) f x (-X x)) = (1 : ℝ)
    rw [map_neg, neg_neg]
    exact h.mfderiv_apply x hx
  bottom := by
    obtain ⟨ε, hε, hinj, hval, hcov, hfl⟩ := h.top
    refine ⟨ε, hε, hinj, fun q hq => ⟨(hval q hq).1, ?_⟩, fun x hx => ?_,
      fun s₁ s₂ y h₁ h₁₂ h₂ => (hfl s₂ s₁ y h₁ h₁₂ h₂).neg⟩
    · show -f (e₁ q) = _
      rw [(hval q hq).2]; ring
    · obtain ⟨y, hy⟩ := hcov x (by linarith)
      exact ⟨y, by rw [show -f x - -b = b - f x by ring]; exact hy⟩
  top := by
    obtain ⟨ε, hε, hinj, hval, hcov, hfl⟩ := h.bottom
    refine ⟨ε, hε, hinj, fun q hq => ⟨(hval q hq).1, ?_⟩, fun x hx => ?_,
      fun s₁ s₂ y h₂ h₁₂ h₁ => (hfl s₂ s₁ y h₂ h₁₂ h₁).neg⟩
    · show -f (e₀ q) = _
      rw [(hval q hq).2]; ring
    · obtain ⟨y, hy⟩ := hcov x (by linarith)
      exact ⟨y, by rw [show -a - -f x = f x - a by ring]; exact hy⟩
  cutoff K hK hK' := by
    obtain ⟨Θ, V, hΘ, h0, hgroup, hV, hKV, hflow⟩ := h.cutoff K hK fun x hx =>
      ⟨(hK' x hx).1, by linarith [(hK' x hx).2.2], by linarith [(hK' x hx).2.1]⟩
    refine ⟨fun t x => Θ (-t) x, V,
      hΘ.comp ((contMDiff_fst.neg).prodMk contMDiff_snd), fun x => by simp [h0],
      fun s t x => by simp only [← hgroup, neg_add], hV, hKV, fun x t₁ t₂ ht hmem => ?_⟩
    have := hflow x (-t₂) (-t₁) (neg_le_neg ht) fun r hr => by
      have := hmem (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simpa only [neg_neg] using this
    exact (this.congr_time (by ring)).neg

end BordismPresentation.Handle
