/-
Poincaré–Lefschetz duals with integral and with real coefficients.
-/
import Canon.Lemmas.AlgebraicTopology.CapEdge
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.Injective

/-!
# Poincaré–Lefschetz duals with integral and with real coefficients

The cap product with the fundamental class of a compact oriented 3-manifold `N` takes an integral
class `φ` of degree one to a class of `H₂(N, ∂N; ℤ)`.  Its image in `H₂(N, ∂N; ℝ)` is the dual
`Manifold3.IsRealLefschetzDual` of the real class of `φ`, and it determines `φ`.

## Main definition

* `Checks.HomologicalDual.IsIntegralLefschetzDual o φ z`: the class `z` of `H₂(N, ∂N; ℤ)` is
  `φ ∩ [N, ∂N]`.

## Main results

* `Checks.HomologicalDual.IsIntegralLefschetzDual.isRealLefschetzDual`: change of coefficients.
* `Checks.HomologicalDual.eq_of_isRealLefschetzDual`: the dual determines the class.
-/

open AlgebraicTopology Set Manifold3
open scoped Manifold Simplicial

noncomputable section

namespace Checks.HomologicalDual

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The real cap product with an integral cochain is the integral cap product. -/
theorem relativeCap_intCast (α : singularCochain N ℤ 1) (μ : singularChain N 3) :
    relativeCap (fun s => (α s : ℝ)) μ =
      relativeChainComplex.changeCoeff (Int.castRingHom ℝ) univ ((𝓡∂ 3).boundary N) (subset_univ _)
        2 (toRelativeChain ((𝓡∂ 3).boundary N) 2 (frontCapChain 1 2 3 α μ)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [relativeCap]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, ← hf, ← hg]
    exact Finsupp.sum_add_index' (fun σ => by simp)
      fun σ a b => by rw [← add_smul, ← add_mul, ← Int.cast_add]
  | single σ a =>
    have e : ∀ (τ : (TopCat.toSSet.obj (TopCat.of N)) _⦋2⦌) (b : ℤ),
        (singularChainLinearEquivFinsupp ℤ N 2).symm (Finsupp.single τ b) =
          b • singularChainComplexB.ofSimplex ℤ 2 (SingularSimplex.toMap τ) := fun τ b => by
      rw [LinearEquiv.symm_apply_eq, map_zsmul, singularChainLinearEquivFinsupp_ofSimplex,
        Finsupp.smul_single_one]
      exact congrArg (Finsupp.single · b) (SingularSimplex.ofMap_toMap τ).symm
    rw [toRelativeChain_apply, relativeChainComplex.changeCoeff_toRelativeChainComplex,
      singularChainComplexB.changeCoeff_map, frontCapChain, Finsupp.linearCombination_single,
      Finsupp.smul_single, e, map_zsmul,
      singularChainComplexB.changeCoeff_ofSimplex, map_zsmul, map_zsmul,
      singularChainComplexB.map_ofSimplex, relativeCap, Finsupp.sum_single_index (by simp),
      smul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul]
    rfl

variable [IsManifold (𝓡∂ 3) 1 N] {x₀ : N}

/-- The class `z` of `H₂(N, ∂N; ℤ)` is the Poincaré–Lefschetz dual `φ ∩ [N, ∂N]` of the class
`φ ∈ H¹(N; ℤ) = Hom(π₁(N, x₀), ℤ)`: the class of the cap product of a fundamental cycle with an
integral cocycle that has the values of `φ` on the loops at `x₀`. -/
def IsIntegralLefschetzDual (o : Manifold.Orientation (𝓡∂ 3) N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (z : relativeHomology ℤ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _) 2) : Prop :=
  ∃ (μ : singularChain N 3) (α : singularCochain N ℤ 1),
    Manifold.IsFundamentalCycle o μ ∧ singularCoboundary ℤ N ℤ 1 α = 0 ∧
    (∀ γ : Path x₀ x₀, α (SingularSimplex.ofPath γ) =
      (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
    relChainClass ((𝓡∂ 3).boundary N) 2 (frontCapChain 1 2 3 α μ) = z

variable {o : Manifold.Orientation (𝓡∂ 3) N} {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ}
  {z : relativeHomology ℤ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _) 2}

/-- The integral Poincaré–Lefschetz dual of a class is, with real coefficients, the dual of the real
class. -/
theorem IsIntegralLefschetzDual.isRealLefschetzDual [ConnectedSpace N]
    (h : IsIntegralLefschetzDual o φ z) :
    IsRealLefschetzDual o (realClass φ) (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ
      ((𝓡∂ 3).boundary N) (subset_univ _) 2 z) := by
  obtain ⟨μ, α, hμ, hα, hφ, rfl⟩ := h
  have h1 := isCycle_toRelativeChain (n := 2) (S := (𝓡∂ 3).boundary N)
    (singularChainBoundary_frontCapChain_mem (n := 1) hα hμ.2.1)
  refine ⟨μ, fun s => (α s : ℝ), hμ, LinearMap.mem_ker.2 (funext fun s => ?_),
    fun γ => congrArg Int.cast (hφ γ), ?_, ?_⟩
  · have h2 := congrArg (Int.cast : ℤ → ℝ) (congrFun hα s)
    rw [singularCoboundary_apply_eq_sum] at h2 ⊢
    simpa using h2
  · rw [relativeCap_intCast]
    exact h1.map_addMonoidHom _ fun _ x =>
      relativeChainComplex.changeCoeff_d (Int.castRingHom ℝ) (subset_univ _) x
  · rw [relativeCap_intCast]
    exact (homologyAddMap_cycleClass _ _ 2 _ h1).symm

/-- Integral classes with one real Poincaré–Lefschetz dual are equal. -/
theorem eq_of_isRealLefschetzDual [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {w : relativeHomology ℝ (univ : Set N) ((𝓡∂ 3).boundary N) (subset_univ _) 2}
    (h : IsRealLefschetzDual o (realClass φ) w) (h' : IsRealLefschetzDual o (realClass ψ) w) :
    φ = ψ := by
  refine MonoidHom.ext fun p => ?_
  have h1 : ((φ p).toAdd : ℝ) = ((ψ p).toAdd : ℝ) :=
    DFunLike.congr_fun (isRealLefschetzDual_injective h h') (Additive.ofMul p)
  exact Multiplicative.toAdd.injective (Int.cast_injective h1)

end Checks.HomologicalDual
