/-
Propagators that match near a seam.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReflectedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts

/-!
# Propagators that match near a seam

Whether a propagator is near a seam, up to smooth forms, the pullback of a given one less its image
under a reflection depends on the reflection near the seam alone, and not on smooth changes.

## Main results

* `StatementNotions.BVBFV.exists_smooth_sub_congr`
* `StatementNotions.BVBFV.exists_smooth_sub_add`
* `StatementNotions.BVBFV.exists_mem_nhdsSet_pullPair`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Seam

variable {n : ℕ} {A B P : PolarisedManifold n} (G : BoundaryGluing A B P)

/-- The points of the first piece over the seam. -/
theorem preimage_seam_fst :
    (G.fold ∘ Sum.inl) ⁻¹' range G.seam = range (seamPointFst G) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · by_contra h
    exact inl_notMem_preimage_seam G h hx
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, (fold_seamPointFst G s).symm⟩

/-- The points of the second piece over the seam. -/
theorem preimage_seam_snd :
    (G.fold ∘ Sum.inr) ⁻¹' range G.seam = range (seamPointSnd G) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · by_contra h
    exact inr_notMem_preimage_seam G h hx
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, (fold_seamPointSnd G s).symm⟩

end Seam

section Near

variable {n : ℕ} {Q P : PolarisedManifold n} {s : Set Q.M}

/-- Whether a form agrees with another one near a set depends on the latter near the set. -/
theorem exists_smooth_sub_congr {θ κ κ' : Q.PairForm n} {W : Set Q.M} (hW : W ∈ 𝓝ˢ s)
    (hκ : ∀ x ∈ W ×ˢ W, κ x = κ' x)
    (h : ∃ U ∈ 𝓝ˢ s, ∃ γ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x) :
    ∃ U ∈ 𝓝ˢ s, ∃ γ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ' x + γ x := by
  obtain ⟨U, hU, γ, hγ, he⟩ := h
  exact ⟨U ∩ W, inter_mem hU hW, γ, hγ, fun x hx hne => by
    rw [he x ⟨hx.1.1, hx.2.1⟩ hne, hκ x ⟨hx.1.2, hx.2.2⟩]⟩

/-- A smooth change of a form keeps that it agrees with another one near a set. -/
theorem exists_smooth_sub_add {θ θ' κ : Q.PairForm n}
    (hθ : ∃ γ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ θ' = θ + γ)
    (h : ∃ U ∈ 𝓝ˢ s, ∃ γ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x) :
    ∃ U ∈ 𝓝ˢ s, ∃ γ : Q.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
      ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ' x = κ x + γ x := by
  obtain ⟨γ', hγ', rfl⟩ := hθ
  obtain ⟨U, hU, γ, hγ, he⟩ := h
  exact ⟨U, hU, γ + γ', hγ.add hγ', fun x hx hne => by
    rw [Pi.add_apply, he x hx hne, Pi.add_apply, add_assoc]⟩

/-- **The pullback by a product of maps** that are differentiable near a set is the pullback by each
of them. -/
theorem exists_mem_nhdsSet_pullPair {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {σ : Set P.M} {a b : P.M → P.M}
    (ha : ∀ᶠ x in 𝓝ˢ σ, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a x)
    (hb : ∀ᶠ x in 𝓝ˢ σ, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ b x) (κ : P.PairForm n) :
    ∃ W ∈ 𝓝ˢ (f ⁻¹' σ), ∀ x ∈ W ×ˢ W,
      (fun x => (κ (Prod.map f f x)).compContinuousLinearMap
          (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f f) x) : Q.PairForm n) x -
        (fun x => (κ (Prod.map (a ∘ f) (b ∘ f) x)).compContinuousLinearMap
          (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map (a ∘ f) (b ∘ f)) x) : Q.PairForm n) x =
        (pullPair f f κ - pullPair (a ∘ f) (b ∘ f) κ) x := by
  refine ⟨f ⁻¹' {x | ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a x ∧
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ b x}, ?_, fun x hx => ?_⟩
  · exact hf.continuous.tendsto_nhdsSet (mapsTo_preimage f σ) (ha.and hb)
  · rw [Pi.sub_apply, pullPair_apply (hf.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), pullPair_apply
        ((hx.1.1.comp _ (hf _)).mdifferentiableAt (by simp))
        ((hx.2.2.comp _ (hf _)).mdifferentiableAt (by simp))]
    rfl

end Near

end StatementNotions.BVBFV
