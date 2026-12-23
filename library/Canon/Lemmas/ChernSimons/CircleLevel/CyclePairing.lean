/-
Pairing of cochains with fundamental cycles of closed four-manifolds.
-/
import Canon.ChernSimons.Classical.UniversalData

/-!
# Coboundaries on fundamental cycles

A smooth fundamental cycle of a closed four-manifold is a cycle, so a coboundary pairs to zero
with it.

## Main results

* `CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle`
* `CircleLevel.sum_singularCochainMap_coboundary`
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CircleLevel

/-- The boundary of a smooth cycle that represents the fundamental class of a manifold without
boundary is zero. -/
theorem chainBoundary_eq_zero_of_isFundamentalCycle {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    {o : Manifold.Orientation (𝓡 4) X} {z : SmoothSimplex (𝓡 4) X 4 →₀ ℤ}
    (hz : IsFundamentalCycle o (toSingularChain 4 z)) : chainBoundary 3 z = 0 := by
  refine Finsupp.mapDomain_injective (f := SmoothSimplex.toSingular (I := 𝓡 4) (M := X))
    (fun σ τ h => Subtype.ext (funext fun x => ?_)) ?_
  · rw [← σ.toSingular_apply, ← τ.toSingular_apply, h]
  show toSingularChain 3 (chainBoundary 3 z) = toSingularChain (I := 𝓡 4) (M := X) 3 0
  rw [map_zero, ← singularChainBoundary_toSingularChain]
  have h := hz.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  obtain ⟨c, hc⟩ := h
  have : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.2 rfl
  have hzero : c = 0 := Finsupp.ext fun σ => isEmptyElim
    ((TopCat.of (∅ : Set X)).toSSetObjEquiv (op ⦋3⦌) σ (stdSimplex.vertex 0))
  rw [← hc, hzero, map_zero]

/-- A coboundary pulled back pairs to zero with a smooth cycle. -/
theorem sum_singularCochainMap_coboundary {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X] (γ : C(X, B))
    (β : singularCochain B ℤ 3) {z : SmoothSimplex I X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    (z.sum fun σ m => m * singularCochainMap ℤ ℤ 4 γ (singularCoboundary ℤ B ℤ 3 β) σ.toSingular) =
      0 := by
  rw [singularCochainMap_singularCoboundary]
  generalize singularCochainMap ℤ ℤ 3 γ β = b
  have h : (z.sum fun σ m => m * singularCoboundary ℤ X ℤ 3 b σ.toSingular) =
      Finsupp.linearCombination ℤ b (toSingularChain 3 (chainBoundary 3 z)) := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), hc, hd, map_add, map_add, map_add]
    | single σ n =>
      rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one σ n, map_smul,
        chainBoundary_single, map_smul, map_smul, map_sum, map_sum]
      simp [singularCoboundary, Finset.mul_sum, toSingularChain_single,
        SmoothSimplex.δ_toSingular]
  rw [h, hz, map_zero, map_zero]

end CircleLevel
