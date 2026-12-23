/-
Hyperbolic manifolds of every dimension.
-/
import Canon.Hyperbolic.HalfSpaceModel
import Canon.Geometry.GX.Structure
import Canon.Lemmas.Hyperbolic.HalfSpaceModelMetric
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Hyperbolic manifolds

A hyperbolic manifold of dimension `d` is a `(G, X)`-manifold for `X` the hyperbolic space `Hᵈ`
and `G` the group of all isometries of `Hᵈ`: a Hausdorff space with a countable basis that is
covered by charts onto open subsets of `Hᵈ` which differ, where they overlap, by isometries of
`Hᵈ`.

Hyperbolic space of dimension `n + 1` is the upper half-space `Hyperbolic.HalfSpaceModel n`.
This file makes it a metric space for the hyperbolic distance
`d(x, y) = 2 arsinh (|x - y| / (2 √(xₙ yₙ)))`, the geodesic distance of the metric
`Hyperbolic.HalfSpaceModel.metric`. Hyperbolic space of dimension 0 is a point. The isometries
of `Hᵈ` are the elements of Mathlib's group `Space d ≃ᵢ Space d`.

## Main definitions

* `Hyperbolic.Space d`: hyperbolic space of dimension `d`, a metric space.
* `Hyperbolic.ManifoldStructure d M`: a hyperbolic structure of dimension `d` on the space `M`.
-/

noncomputable section

namespace Hyperbolic

namespace HalfSpaceModel

variable {n : ℕ}

/-- The topology of the upper half-space `Uⁿ⁺¹` as a subset of `ℝⁿ⁺¹`. -/
instance instTopologicalSpace : TopologicalSpace (HalfSpaceModel n) :=
  instTopologicalSpaceSubtype

/-- The height of a vector of `ℝⁿ⁺¹` is its inner product with the last unit vector. -/
theorem inner_single_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ x (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = x (Fin.last n) := by
  simp [EuclideanSpace.inner_single_right]

/-- The metric space structure of the hyperbolic distance of the upper half-space `Uⁿ⁺¹`,
`d(x, y) = 2 arsinh (|x - y| / (2 √(xₙ yₙ)))`, for which
`cosh d(x, y) = 1 + |x - y|² / (2 xₙ yₙ)`, with the topology that the distance generates. The
instance below replaces this topology by the equal topology of a subset of `ℝⁿ⁺¹`. -/
@[reducible]
def metricSpaceAux : MetricSpace (HalfSpaceModel n) where
  dist x y := 2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height)))
  dist_self x := by simp
  dist_comm x y := by rw [norm_sub_rev, mul_comm x.height]
  dist_triangle x y z := by
    have h := HalfSpaceModelAux.rawDist_triangle
      (e := EuclideanSpace.single (Fin.last n) (1 : ℝ)) (by simp) (a := x.1) (b := y.1)
      (c := z.1) (by rw [inner_single_last]; exact x.2) (by rw [inner_single_last]; exact y.2)
      (by rw [inner_single_last]; exact z.2)
    simpa only [HalfSpaceModelAux.rawDist, inner_single_last, height] using h
  eq_of_dist_eq_zero {x y} h := by
    refine Subtype.ext (HalfSpaceModelAux.eq_of_rawDist_eq_zero
      (EuclideanSpace.single (Fin.last n) (1 : ℝ)) (by rw [inner_single_last]; exact x.2)
      (by rw [inner_single_last]; exact y.2) ?_)
    simpa only [HalfSpaceModelAux.rawDist, inner_single_last, height] using h

/-- The topology of the upper half-space as a subset of `ℝⁿ⁺¹` is the topology of the hyperbolic
distance. -/
theorem instTopologicalSpace_eq :
    (instTopologicalSpace : TopologicalSpace (HalfSpaceModel n)) =
      metricSpaceAux.toUniformSpace.toTopologicalSpace := by
  refine le_antisymm (continuous_id_iff_le.1 ?_) (continuous_id_iff_le.1 ?_)
  · refine (@continuous_iff_continuous_dist (HalfSpaceModel n) (HalfSpaceModel n)
      metricSpaceAux.toPseudoMetricSpace _ _).2 ?_
    have h := HalfSpaceModelAux.continuous_rawDist
      (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (f := fun p : HalfSpaceModel n × HalfSpaceModel n => p.1.1) (g := fun p => p.2.1)
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
      (fun p => by rw [inner_single_last]; exact p.1.2)
      (fun p => by rw [inner_single_last]; exact p.2.2)
    simp only [HalfSpaceModelAux.rawDist, inner_single_last] at h
    exact h
  · refine continuous_induced_rng.2 ?_
    refine (@Metric.continuous_iff (HalfSpaceModel n) (EuclideanSpace ℝ (Fin (n + 1)))
      metricSpaceAux.toPseudoMetricSpace _ _).2 fun q ε hε => ?_
    have hq : 0 < q.height := q.2
    have h1 : 1 < 1 + ε / q.height := lt_add_of_pos_right _ (div_pos hε hq)
    refine ⟨Real.log (1 + ε / q.height), Real.log_pos h1, fun p hp => ?_⟩
    have h := HalfSpaceModelAux.norm_sub_le_mul_exp_rawDist
      (e := EuclideanSpace.single (Fin.last n) (1 : ℝ)) (by simp) (x := q.1) (y := p.1)
      (by rw [inner_single_last]; exact q.2) (by rw [inner_single_last]; exact p.2)
    simp only [HalfSpaceModelAux.rawDist, inner_single_last] at h
    change ‖q.1 - p.1‖ ≤ q.height * (Real.exp (2 * Real.arsinh (‖q.1 - p.1‖ /
      (2 * √(q.height * p.height)))) - 1) at h
    have hp' : 2 * Real.arsinh (‖q.1 - p.1‖ / (2 * √(q.height * p.height))) <
        Real.log (1 + ε / q.height) := by
      have := hp
      rw [@dist_comm _ metricSpaceAux.toPseudoMetricSpace] at this
      exact this
    have h2 : Real.exp (2 * Real.arsinh (‖q.1 - p.1‖ / (2 * √(q.height * p.height)))) <
        1 + ε / q.height := by
      rw [← Real.lt_log_iff_exp_lt (by linarith)]
      exact hp'
    have h3 : q.height * (Real.exp (2 * Real.arsinh (‖q.1 - p.1‖ /
        (2 * √(q.height * p.height)))) - 1) < ε := by
      have h4 : q.height * (1 + ε / q.height - 1) = ε := by
        field_simp
        ring
      rw [← h4]
      exact mul_lt_mul_of_pos_left (by linarith) hq
    change dist p.1 q.1 < ε
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt h h3

/-- The upper half-space `Uⁿ⁺¹` with the hyperbolic distance
`d(x, y) = 2 arsinh (|x - y| / (2 √(xₙ yₙ)))` is a metric space: hyperbolic space of dimension
`n + 1`. For `n = 1` it is the hyperbolic plane and for `n = 2` hyperbolic 3-space.

See more: thurston-gt3m-notes p.22 ; purcell-hyperbolic-knot-theory p.49
Convention: the hyperbolic distance, the geodesic distance of `metric`, is given in closed form; its topology is that of the subset of `ℝⁿ⁺¹`. -/
instance instMetricSpace : MetricSpace (HalfSpaceModel n) :=
  metricSpaceAux.replaceTopology instTopologicalSpace_eq

/-- The group of isometries of hyperbolic space acts on it by evaluation: `g • x = g x`. -/
instance instMulActionIsometryEquiv :
    MulAction (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (HalfSpaceModel n) where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end HalfSpaceModel

/-- Hyperbolic space `Hᵈ` of dimension `d`: a single point in dimension 0, and in dimension
`n + 1` the upper half-space `Uⁿ⁺¹`. -/
def Space : ℕ → Type
  | 0 => Unit
  | n + 1 => HalfSpaceModel n

namespace Space

/-- Hyperbolic space `Hᵈ` as a metric space: a point in dimension 0, and in dimension `n + 1`
the upper half-space `Uⁿ⁺¹` with the hyperbolic distance
`d(x, y) = 2 arsinh (|x - y| / (2 √(xₙ yₙ)))`. -/
instance instMetricSpace : (d : ℕ) → MetricSpace (Space d)
  | 0 => inferInstanceAs (MetricSpace Unit)
  | n + 1 => inferInstanceAs (MetricSpace (HalfSpaceModel n))

/-- The group of isometries of hyperbolic space `Hᵈ` acts on it by evaluation: `g • x = g x`. -/
instance instMulActionIsometryEquiv (d : ℕ) : MulAction (Space d ≃ᵢ Space d) (Space d) where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Space

/-- A hyperbolic structure of dimension `d` on the space `M`, which makes `M` a hyperbolic
manifold of dimension `d`: the space `M` is Hausdorff, its topology has a countable basis, and
`M` carries a `(G, X)`-structure for `X` the hyperbolic space `Hᵈ` and `G` the group of all
isometries of `Hᵈ`, acting on it. So `M` is covered by charts, each a homeomorphism from an open
subset of `M` onto an open subset of hyperbolic space, and near each point of the overlap of
their domains two charts differ by an isometry of hyperbolic space; the structure is the maximal
atlas of such charts.

See more: thurston-gt3m-notes p.39; thurston-gt3m-notes p.39
Convention: hyperbolic space of dimension `n + 1` is the upper half-space `Uⁿ⁺¹` with the distance `2 arsinh (|x - y| / (2 √(xₙ yₙ)))` of its metric `(dx₀² + ⋯ + dxₙ²) / xₙ²`, hyperbolic space of dimension 0 is a point, and the isometries are the bijections that preserve the distance; a manifold is a Hausdorff space with a countable basis of open sets, and a structure is given by its maximal atlas. -/
structure ManifoldStructure (d : ℕ) (M : Type*) [TopologicalSpace M] extends
    GX.Structure (Space d ≃ᵢ Space d) (Space d) M where
  /-- The space `M` is Hausdorff. -/
  t2Space : T2Space M
  /-- The topology of the space `M` has a countable basis. -/
  secondCountableTopology : SecondCountableTopology M

end Hyperbolic

end
