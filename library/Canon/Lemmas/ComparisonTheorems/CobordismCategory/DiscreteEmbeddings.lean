import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Embeddings of finite sets

A compact manifold of dimension zero is a finite discrete space.  Its embeddings are the injective
maps, and they depend continuously on a parameter when their values do.

## Main definitions

* `ComparisonTheorems.DimensionZero.embOfInjective`: an injective map as an embedding.

## Main results

* `ComparisonTheorems.DimensionZero.continuous_emb_iff`: continuity of families of embeddings.
-/

open Manifold
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.DimensionZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) W]

/-- Manifolds of dimension zero are discrete. -/
theorem discreteTopology : DiscreteTopology W :=
  ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) W

variable [IsManifold (𝓡 0) ∞ W]

/-- An injective map on a compact manifold of dimension zero as an embedding. -/
def embOfInjective [FiniteDimensional ℝ E] [CompactSpace W] (f : W → E)
    (hf : Function.Injective f) : Emb E (𝓡 0) W :=
  have := discreteTopology (W := W)
  ⟨⟨f, contMDiff_of_discreteTopology⟩, isSmoothEmbedding_of_injective_mfderiv (by simp)
    contMDiff_of_discreteTopology hf fun x ↦
      have : Subsingleton (TangentSpace (𝓡 0) x) :=
        inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
      Function.injective_of_subsingleton _⟩

/-- **Families of embeddings** of a manifold of dimension zero are continuous when their values
are. -/
theorem continuous_emb_iff {T : Type*} [TopologicalSpace T] {f : T → Emb E (𝓡 0) W} :
    Continuous f ↔ ∀ w, Continuous fun t ↦ (f t).1 w := by
  refine ⟨fun h w ↦ (CobordismProgram.Topological.continuous_eval_emb h).comp
    (Continuous.prodMk_left w), fun h ↦ CobordismProgram.Topological.continuous_emb_iff.2
      fun x k ↦ ?_⟩
  cases k with
  | zero =>
    refine (((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 0)) E).symm.continuous.comp
      (h x)).comp continuous_fst).congr fun p ↦ ?_
    have hp : (extChartAt (𝓡 0) x).symm p.2 = x := by
      rw [Subsingleton.elim (p.2 : EuclideanSpace ℝ (Fin 0)) (extChartAt (𝓡 0) x x),
        extChartAt_to_inv]
    ext m
    rw [iteratedFDerivWithin_zero_apply]
    exact (congrArg (f p.1).1 hp).symm
  | succ k =>
    have : Subsingleton (EuclideanSpace ℝ (Fin 0) [×(k + 1)]→L[ℝ] E) := ⟨fun a b ↦ by
      ext m
      rw [a.map_coord_zero (0 : Fin (k + 1)) (Subsingleton.elim _ _),
        b.map_coord_zero (0 : Fin (k + 1)) (Subsingleton.elim _ _)]⟩
    exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _

end ComparisonTheorems.DimensionZero
