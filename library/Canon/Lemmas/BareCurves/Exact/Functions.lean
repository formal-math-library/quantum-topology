/-
Continuous functions of maps and one parameter at most separate maps that are not isomorphic.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.Neck.Times
import Canon.Lemmas.BareCurves.Sheets.SeparateCurves

/-!
# Functions of maps with a parameter

Functions that are continuous along nearly holomorphic maps separate maps that are not isomorphic.
This is known for structures that depend on the time.  So it holds for structures with at most one
parameter, which is a linear function of the time.

## Main result

* `BareCurves.IsTamedFamily.exists_isMapContinuous_ne`
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Continuous functions separate maps** that are not isomorphic. -/
theorem IsTamedFamily.exists_isMapContinuous_ne (h : IsTamedFamily w σ J J₀ i) {t : T}
    {u v : BareMap (range i)} (hu : IsNearlyHolomorphic (σ t) (J t) u)
    (hv : IsNearlyHolomorphic (σ t) (J t) v)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    (hv' : ∀ p ∈ (𝓡∂ 2).interior v.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) v.toFun q))
    (huv : ¬u.IsIsomorphic v) :
    ∃ G : T → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) G ∧ G t u ≠ G t v := by
  obtain ⟨τ, hτ⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := T) (M' := ℝ)).1
    (by simpa using h.finrank_le_one)
  obtain ⟨π, hπ⟩ := τ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hτ)
  have hπτ (t) : π (τ t) = t := LinearMap.congr_fun hπ t
  have hc : Continuous π := π.continuous_of_finiteDimensional
  obtain ⟨G, hG, hne⟩ := Sheets.exists_tendsto_ne (σ := fun s => σ (π s)) (J := fun s => J (π s))
    h.isSmoothEmbedding (fun s => IsSmoothFamily.comp (h.isSmoothFamily (π s)) univ_mem
      π.toContinuousLinearMap.contDiff.contDiffOn) (fun s => h.isTamed _)
    (fun s K hK ε hε => (hc.tendsto s).eventually (h.isContinuousFamily _ K hK ε hε))
    (fun s => h.isLagrangianEmbedding _) h.isClosed_range (t := τ t) (by rwa [hπτ]) (by rwa [hπτ])
    hu' hv' huv
  refine ⟨fun t => G (τ t), fun t u P => ?_, hne⟩
  have h1 := hG (τ t) u P
  rw [hπτ] at h1
  exact h1.comp ((τ.continuous_of_finiteDimensional.tendsto t).prodMap tendsto_id)

end BareCurves
