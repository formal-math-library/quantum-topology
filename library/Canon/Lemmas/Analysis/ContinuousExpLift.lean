/-
Continuous functions with prescribed exponentials: uniqueness of continuous logarithms.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.Clopen

/-!
# Continuous functions with prescribed exponentials

A continuous complex function on a preconnected space is determined by its exponential and its
value at one point (`Complex.eq_of_forall_exp_eq_exp`).
-/

/-- **Uniqueness of continuous logarithms.** Two continuous complex functions on a preconnected
space that have the same exponential everywhere and agree at one point are equal. -/
theorem Complex.eq_of_forall_exp_eq_exp {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) {x₀ : X} (h₀ : f x₀ = g x₀) : f = g := by
  have hk : ∀ x, ∃ n : ℤ, f x = g x + n * (2 * Real.pi * I) := fun x =>
    Complex.exp_eq_exp_iff_exists_int.1 (h x)
  choose k hk using hk
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ k = fun x => ((f x - g x) / (2 * Real.pi * I)).re := by
      funext x
      have : (f x - g x) / (2 * Real.pi * I) = (k x : ℂ) := by
        rw [hk x]; field_simp; ring
      simp [this]
    rw [this]
    fun_prop
  have hconst : ∀ x, k x = k x₀ := fun x => PreconnectedSpace.constant ‹_› hkc
  have hk0 : k x₀ = 0 := by
    have := hk x₀
    rw [h₀] at this
    have h3 : (k x₀ : ℂ) * (2 * Real.pi * I) = 0 := by linear_combination -this
    simpa [h2] using h3
  funext x
  rw [hk x, hconst x, hk0]
  simp
