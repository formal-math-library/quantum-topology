import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# A discontinuous character of `ℂˣ`

The Weil group of `ℂ` is `ℂˣ`. It has homomorphisms to `ℂˣ` that are not continuous, so a
homomorphism of L-groups over the Weil group need not be continuous.
-/

noncomputable section

namespace ComplementaryLemmas.WildCharacter

/-- A `ℚ`-linear map `ℝ → ℚ` with value `1` at `1`. -/
theorem exists_linearMap : ∃ r : ℝ →ₗ[ℚ] ℚ, r 1 = 1 := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  exact ⟨r, by simpa using LinearMap.congr_fun hr 1⟩

/-- An additive map `ℝ → ℝ` with rational values that is continuous is zero. -/
theorem eq_zero_of_continuous {r : ℝ →ₗ[ℚ] ℚ} (h : Continuous fun x => (r x : ℝ)) : r = 0 := by
  have hs := Set.Countable.isTotallyDisconnected (Set.countable_range ((↑) : ℚ → ℝ)) _
    (show Set.range (fun x => (r x : ℝ)) ⊆ _ by rintro _ ⟨x, rfl⟩; exact ⟨r x, rfl⟩)
    (isPreconnected_range h)
  refine LinearMap.ext fun x => ?_
  have := hs ⟨x, rfl⟩ ⟨0, rfl⟩
  simpa using this

/-- There is a homomorphism `ℂˣ → ℂˣ` that is not continuous. -/
theorem exists_not_continuous : ∃ χ : ℂˣ →* ℂˣ, ¬ Continuous χ := by
  obtain ⟨r, hr⟩ := exists_linearMap
  refine ⟨{ toFun := fun z => Units.mk0 (Complex.exp (r (Real.log ‖(z : ℂ)‖) : ℝ))
              (Complex.exp_ne_zero _)
            map_one' := Units.ext (by simp)
            map_mul' := fun z w => Units.ext (by
              simp [Real.log_mul, map_add, Complex.exp_add]) }, fun h => ?_⟩
  have hc : Continuous fun x : ℝ => (r x : ℝ) := by
    have he : Continuous fun x : ℝ => Units.mk0 (Complex.exp x) (Complex.exp_ne_zero _) :=
      Units.continuous_iff.2 ⟨Complex.continuous_exp.comp Complex.continuous_ofReal,
        ((Complex.continuous_exp.inv₀ Complex.exp_ne_zero).comp Complex.continuous_ofReal).congr
          fun _ => by simp⟩
    have h1 := Units.continuous_val.comp (h.comp he)
    have h2 : Continuous fun x : ℝ => Real.log ‖Complex.exp ((r x : ℝ) : ℂ)‖ := by
      refine Continuous.log (continuous_norm.comp ?_) fun x => by simp
      refine h1.congr fun x => ?_
      simp [Complex.norm_exp]
    refine h2.congr fun x => ?_
    simp [Complex.norm_exp]
  have := LinearMap.congr_fun (eq_zero_of_continuous hc) 1
  rw [hr] at this
  simp at this

end ComplementaryLemmas.WildCharacter
