/-
Lemmas only: functions on a surface near their simple pole.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.GenusZero

/-!
# Functions on a surface near their simple pole

## Main result

* `BareCurves.exists_principalPart`: in a coordinate `u` such a function is `α / u + k u`.
-/

open Manifold Metric Topology
open StableMappingClass.Moduli (IsAffineCoordinate)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **The principal part** of a function with one simple pole. -/
theorem exists_principalPart {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → ℂ} {p : X} (hf : IsAffineCoordinate f p) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (ht : c.target = ball 0 1) (hp : c.symm 0 = p) :
    ∃ (α : ℂ) (k : ℂ → ℂ), α ≠ 0 ∧ DifferentiableOn ℂ k (ball 0 1) ∧
      ∀ u ∈ ball (0 : ℂ) 1 \ {0}, f (c.symm u) = α / u + k u := by
  have h0 : (0 : ℂ) ∈ c.target := by simp [ht]
  have hps : p ∈ c.source := hp ▸ c.map_target h0
  have hcp : c p = 0 := by rw [← hp, c.right_inv h0]
  have hs (u : ℂ) (hu : u ∈ c.target) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm u :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (n := ω) (by simp) u
      hu).mdifferentiableAt (c.open_target.mem_nhds hu)
  have hne {u : ℂ} (hu : u ∈ c.target) (h : u ≠ 0) : c.symm u ≠ p := fun h1 =>
    h (by rw [← c.right_inv hu, h1, hcp])
  -- the inverse of the function
  set v : ℂ → ℂ := fun u => (f (c.symm u))⁻¹
  have hv0 : v 0 = 0 := by simp [v, hp, hf.apply_pole]
  have hv : HasDerivAt v (deriv v 0) 0 := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v 0 :=
      MDifferentiableAt.comp_of_eq (g := fun x => (f x)⁻¹) 0 hf.inv_mdifferentiableAt (hs 0 h0) hp
    exact h1.differentiableAt.hasDerivAt
  have hv1 : deriv v 0 ≠ 0 := by
    obtain ⟨w, hw, hwd, hwe⟩ := hf.inv_rightInverse
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => c (w z)) 0 := by
      refine MDifferentiableAt.comp_of_eq (g := c) 0 ?_ hwd hw
      exact ((contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (n := ω) (by simp) p
        hps).mdifferentiableAt (c.open_source.mem_nhds hps)
    have h2 : HasDerivAt (fun z => v (c (w z))) (deriv v 0 * deriv (fun z => c (w z)) 0) 0 :=
      HasDerivAt.comp (h₂ := v) 0 (by rwa [hw, hcp]) h1.differentiableAt.hasDerivAt
    have h3 : (fun z => v (c (w z))) =ᶠ[𝓝 0] id := by
      filter_upwards [hwe, hwd.continuousAt.preimage_mem_nhds (by
        rw [hw]; exact c.open_source.mem_nhds hps)] with z hz hzs
      simp only [v, id]
      rw [c.left_inv hzs, hz]
    have h4 := h2.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h3)
    exact left_ne_zero_of_mul_eq_one h4
  -- the function without its pole
  set g : ℂ → ℂ := Function.update (fun u => u * f (c.symm u)) 0 (deriv v 0)⁻¹
  have hg0 : g 0 = (deriv v 0)⁻¹ := Function.update_self ..
  have hgu (u : ℂ) (hu : u ≠ 0) : g u = u * f (c.symm u) := Function.update_of_ne hu ..
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1 ⟨fun u hu => ?_, ?_⟩
    · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u => f (c.symm u)) u :=
        (hf.mdifferentiableAt _ (hne (ht ▸ hu.1) hu.2)).comp u (hs u (ht ▸ hu.1))
      refine ((differentiableAt_id.mul h1.differentiableAt).congr_of_eventuallyEq
        ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hu.2] with z hz using hgu z hz
    · rw [continuousAt_iff_punctured_nhds, hg0]
      refine ((hasDerivAt_iff_tendsto_slope.1 hv).inv₀ hv1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hgu u hu, slope_def_field, hv0, sub_zero, sub_zero, inv_div, div_eq_mul_inv, inv_inv]
  refine ⟨(deriv v 0)⁻¹, dslope g 0, inv_ne_zero hv1,
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 hg,
      fun u hu => ?_⟩
  have hu0 : u ≠ 0 := hu.2
  rw [dslope_of_ne _ hu0, slope_def_field, hg0, hgu u hu0, sub_zero]
  field_simp
  ring

end BareCurves
