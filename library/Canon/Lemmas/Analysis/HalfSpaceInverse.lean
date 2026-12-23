import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Right inverses on one side of a hyperplane

## Main results

* `bijective_fderiv_of_rightInverse`
-/

open Set Filter Topology

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If a map has, on one side of a hyperplane, a differentiable right inverse in the first variable,
then its derivative in this variable is invertible. -/
theorem bijective_fderiv_of_rightInverse {Φ T : A × V → A} {w₀ : A × V} {ℓ : A →ₗ[ℝ] ℝ}
    (h0 : ℓ w₀.1 = 0) (hΦ : DifferentiableAt ℝ Φ (T w₀, w₀.2))
    (hT : DifferentiableWithinAt ℝ T {w | 0 ≤ ℓ w.1} w₀)
    (h : ∀ᶠ w in 𝓝[{w | 0 ≤ ℓ w.1}] w₀, Φ (T w, w.2) = w.1) :
    Function.Bijective fun a => fderiv ℝ Φ (T w₀, w₀.2) (a, 0) := by
  let L : A →ₗ[ℝ] A := (fderiv ℝ Φ (T w₀, w₀.2)).toLinearMap ∘ₗ LinearMap.inl ℝ A V
  have key (u : A) (hu : 0 ≤ ℓ u) : ∃ a, L a = u := by
    let γ (r : ℝ) : A × V := (w₀.1 + r • u, w₀.2)
    have hγ₁ : HasDerivWithinAt (fun r : ℝ => w₀.1 + r • u) u (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w₀.1).hasDerivWithinAt
    have hγ : HasDerivWithinAt γ (u, 0) (Ici 0) 0 := hγ₁.prodMk (hasDerivWithinAt_const _ _ _)
    have hγ0 : γ 0 = w₀ := Prod.ext (by simp [γ]) rfl
    have hm : MapsTo γ (Ici 0) {w | 0 ≤ ℓ w.1} := fun r hr => by
      simpa [γ, h0] using mul_nonneg hr hu
    have h₁ := hT.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hγ hm hγ0.symm
    have h₂ := hΦ.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ)
      (h₁.prodMk (hasDerivWithinAt_const (0 : ℝ) _ w₀.2)) (congrArg (fun w => (T w, w₀.2)) hγ0.symm)
    have h₃ := (hγ0 ▸ hγ.continuousWithinAt.tendsto_nhdsWithin hm).eventually h
    exact ⟨_, (uniqueDiffWithinAt_Ici 0).eq_deriv _ h₂
      (hγ₁.congr_of_eventuallyEq h₃ (h₃.self_of_nhdsWithin self_mem_Ici))⟩
  have hL : Function.Surjective L := fun u => by
    rcases le_total 0 (ℓ u) with hu | hu
    · exact key u hu
    · obtain ⟨a, ha⟩ := key (-u) (by simpa using hu)
      exact ⟨-a, by rw [map_neg, ha, neg_neg]⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hL, hL⟩
