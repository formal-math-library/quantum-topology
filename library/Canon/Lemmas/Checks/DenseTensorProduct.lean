import Canon.Lemmas.QuantisationTheory.BVBFV.WeakDensity
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Completed tensor products of spaces of states

The notion `FieldTheoryResults.BVBFV.IsDenseTensorProduct` states with finite families of elements that a
bilinear map `μ` embeds a tensor product densely in a space of functions. In the usual words: the
linear map that `μ` gives on the algebraic tensor product over the Laurent series is injective, and
on each finite set of points every function of the space agrees with one in its image.

## Main results

* `Checks.isDenseTensorProduct_iff`
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

open FieldTheoryResults.BVBFV
open scoped TensorProduct

variable {X₁ X₂ X : Type} {H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ)}
  {H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ)}
  {H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ)}
  {μ : (X₁ → LaurentSeries ℂ) → (X₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ}

/-- **A dense tensor product in the usual words.** -/
theorem isDenseTensorProduct_iff : IsDenseTensorProduct H₁ H₂ H μ ↔
    ∃ Φ : H₁ ⊗[LaurentSeries ℂ] H₂ →ₗ[LaurentSeries ℂ] H, Function.Injective Φ ∧
      (∀ (f : H₁) (g : H₂), (Φ (f ⊗ₜ g) : X → LaurentSeries ℂ) = μ f g) ∧
      ∀ (F : H) (T : Finset X), ∃ t, ∀ x ∈ T, (Φ t : X → LaurentSeries ℂ) x = F.1 x := by
  classical
  refine ⟨fun h => ?_, fun ⟨Φ, hΦ, hμ, hd⟩ => ⟨fun f hf g hg => ⟨?_, fun f' hf' a => ?_,
    fun g' hg' a => ?_⟩, fun k f g hf hg hind h₀ j => ?_, fun F hF S ε hε => ?_⟩⟩
  · have hl (g : H₂) : μ 0 g = 0 := by
      have h := (h.1 0 H₁.zero_mem g g.2).2.1 0 H₁.zero_mem 1
      rwa [one_smul, add_zero, one_smul, left_eq_add] at h
    have hr (f : H₁) : μ f 0 = 0 := by
      have h := (h.1 f f.2 0 H₂.zero_mem).2.2 0 H₂.zero_mem 1
      rwa [one_smul, add_zero, one_smul, left_eq_add] at h
    let b : H₁ →ₗ[LaurentSeries ℂ] H₂ →ₗ[LaurentSeries ℂ] H :=
      LinearMap.mk₂ _ (fun f g => ⟨μ f g, (h.1 f f.2 g g.2).1⟩)
        (fun f f' g => Subtype.ext (by simpa using (h.1 f f.2 g g.2).2.1 f' f'.2 1))
        (fun c f g => Subtype.ext (by simpa [hl] using (h.1 f f.2 g g.2).2.1 0 H₁.zero_mem c))
        (fun f g g' => Subtype.ext (by simpa using (h.1 f f.2 g g.2).2.2 g' g'.2 1))
        (fun c f g => Subtype.ext (by simpa [hr] using (h.1 f f.2 g g.2).2.2 0 H₂.zero_mem c))
    refine ⟨TensorProduct.lift b, ?_, fun f g => by rw [TensorProduct.lift.tmul]; rfl,
      fun F T => ?_⟩
    · let B := Module.Basis.ofVectorSpace (LaurentSeries ℂ) H₁
      let e := TensorProduct.equivFinsuppOfBasisLeft (N := H₂) B
      have hi : Function.Injective (TensorProduct.lift b ∘ₗ e.symm.toLinearMap) :=
        (injective_iff_map_eq_zero _).2 fun c hc => by
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum] at hc
          by_contra hne
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hne
          let q := c.support.equivFin
          have h := h.2.1 _ (fun j => B (q.symm j)) (fun j => c (q.symm j)) (fun j => (B _).2)
            (fun j => (c _).2) ((B.linearIndependent.comp _
              (Subtype.val_injective.comp q.symm.injective)).map' H₁.subtype H₁.ker_subtype) ?_
            (q ⟨i, hi⟩)
          · exact Finsupp.mem_support_iff.1 hi (Subtype.ext (by simpa using h))
          · rw [q.symm.sum_comp fun i => μ (B i) (c i), Finset.sum_coe_sort c.support
              fun i => μ (B i) (c i)]
            simpa [b] using congrArg Subtype.val hc
      simpa [Function.comp_def] using hi.comp e.injective
    · obtain ⟨k, f, g, hf, hg, he⟩ :=
        QuantisationTheory.BVBFV.WeakDensity.exists_eq_on_of_isDense h F.2 T
      refine ⟨∑ i, (⟨f i, hf i⟩ : H₁) ⊗ₜ (⟨g i, hg i⟩ : H₂), fun x hx => ?_⟩
      rw [← he x hx]
      simp [b]
  · exact hμ ⟨f, hf⟩ ⟨g, hg⟩ ▸ (Φ _).2
  · have h := congrArg Subtype.val (Φ.map_add (a • ((⟨f, hf⟩ : H₁) ⊗ₜ (⟨g, hg⟩ : H₂)))
      ((⟨f', hf'⟩ : H₁) ⊗ₜ (⟨g, hg⟩ : H₂)))
    rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      map_smul] at h
    simpa [hμ] using h
  · have h := congrArg Subtype.val (Φ.map_add (a • ((⟨f, hf⟩ : H₁) ⊗ₜ (⟨g, hg⟩ : H₂)))
      ((⟨f, hf⟩ : H₁) ⊗ₜ (⟨g', hg'⟩ : H₂)))
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_add, TensorProduct.tmul_smul, map_smul] at h
    simpa [hμ] using h
  · have ht : ∑ i, (⟨f i, hf i⟩ : H₁) ⊗ₜ[LaurentSeries ℂ] (⟨g i, hg i⟩ : H₂) = 0 :=
      hΦ (Subtype.ext (by simpa [hμ] using h₀))
    have hi : LinearIndependent (LaurentSeries ℂ) fun i => (⟨f i, hf i⟩ : H₁) :=
      .of_comp H₁.subtype hind
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
      (Finsupp.linearCombination (LaurentSeries ℂ) fun i => (⟨f i, hf i⟩ : H₁))
      (LinearMap.ker_eq_bot.2 hi)
    have h := congrArg (TensorProduct.lift
      (LinearMap.lsmul (LaurentSeries ℂ) H₂ ∘ₗ Finsupp.lapply j ∘ₗ p)) ht
    have hq (i : Fin k) : p ⟨f i, hf i⟩ = Finsupp.single i 1 := by
      simpa using LinearMap.congr_fun hp (Finsupp.single i 1)
    simpa [hq, Finsupp.single_apply] using h
  · obtain ⟨t, ht⟩ := hd ⟨F, hF⟩ (S.image Prod.fst)
    obtain ⟨k, f, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
    refine ⟨k, fun i => f i, fun i => g i, fun i => (f i).2, fun i => (g i).2, fun p hp => ?_⟩
    have h := ht p.1 (Finset.mem_image_of_mem _ hp)
    simp only [map_sum, Submodule.coe_sum, hμ] at h
    simpa [h] using hε

end Checks
