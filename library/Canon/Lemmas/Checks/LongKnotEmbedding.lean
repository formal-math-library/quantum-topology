/-
Long knots as smooth embeddings of the line.
-/
import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Long knots as smooth embeddings

A long knot is a smooth embedding of the line into `ℝ³` that coincides with the standard one
outside a compact set, and adding the point at infinity closes it to a knot in the three-sphere
(Goussarov–Polyak–Viro, 1.6).

## Main results

* `Checks.exists_longKnot_iff`: long knots are the smooth embeddings, in the sense of Mathlib,
  that coincide with the standard one outside a compact set.
* `Checks.isClosedEmbedding_onePointMap`: with the point at infinity a long knot is an embedded
  circle in the three-sphere.
-/

open Filter Function Topology
open scoped ContDiff Manifold

namespace Checks

/-- A long knot leaves every compact set. -/
theorem tendsto_cocompact_longKnot (K : Knot.LongKnot) :
    Tendsto K (cocompact ℝ) (cocompact (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨R, hR⟩ := K.eq_line'
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_norm_cobounded_atTop.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with t ht
  rw [hR t ht, Knot.LongKnot.line, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

/-- **The closure of a long knot.** With the point at infinity a long knot becomes an embedding of
the circle into the three-sphere. -/
theorem isClosedEmbedding_onePointMap (K : Knot.LongKnot) :
    IsClosedEmbedding (OnePoint.map K) := by
  refine (OnePoint.continuous_map K.contDiff'.continuous ?_).isClosedEmbedding
    (Option.map_injective K.injective')
  simpa only [coclosedCompact_eq_cocompact] using tendsto_cocompact_longKnot K

/-- **Long knots are smooth embeddings.** A map of the line into `ℝ³` is a long knot exactly when
it is a smooth embedding that coincides with `t ↦ (t, 0, 0)` outside a compact set. -/
theorem exists_longKnot_iff (f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : Knot.LongKnot, ⇑K = f) ↔
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
        ∃ C : Set ℝ, IsCompact C ∧ ∀ t ∉ C, f t = !₂[t, 0, 0] := by
  have hL : ∀ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective L ↔ L 1 ≠ 0 := by
    refine fun L => ⟨fun h h0 => one_ne_zero (h (h0.trans (map_zero L).symm)), fun h x y hxy => ?_⟩
    have e : ∀ x : ℝ, L x = x • L 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
    rw [e x, e y] at hxy
    exact smul_left_injective ℝ h hxy
  have hd : ∀ {t}, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f t) ↔
      deriv f t ≠ 0 := by
    intro t
    rw [mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    exact hL (fderiv ℝ f t)
  constructor
  · rintro ⟨K, rfl⟩
    obtain ⟨R, hR⟩ := K.eq_line'
    refine ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) K.contDiff'.contMDiff
      fun t => hd.2 (K.deriv_ne_zero' t), ?_⟩, Metric.closedBall 0 R, isCompact_closedBall 0 R,
      fun t ht => hR t (by simpa using (not_le.1 fun h => ht (by simpa using h)).le)⟩
    exact (IsClosedEmbedding.of_continuous_injective_isClosedMap K.contDiff'.continuous K.injective'
      (isProperMap_iff_tendsto_cocompact.2 ⟨K.contDiff'.continuous,
        tendsto_cocompact_longKnot K⟩).isClosedMap).isEmbedding
  · rintro ⟨hf, C, hC, hfC⟩
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    exact ⟨⟨f, hf.contMDiff.contDiff, fun t => hd.1 (hf.isImmersion.injective_mfderiv (by simp) t),
      hf.isEmbedding.injective, R + 1, fun t ht => hfC t fun h => by
        have := hR h
        simp at this
        linarith⟩, rfl⟩

end Checks
