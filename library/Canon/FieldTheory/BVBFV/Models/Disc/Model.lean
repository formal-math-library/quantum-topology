/-
The closed unit disc as a polarised manifold, with its complex coordinate.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Manifold.Orientation.Sphere

/-!
# The closed disc as a polarised manifold

The closed unit disc with the whole circle in one of the two representations, and its complex
coordinate.  In a chart with complex coordinate `a` in the closed right half plane this is
`(1 - conj a) / (1 + conj a)` up to sign.

## Main definitions

* `BVBFV.closedDisc s`: the disc with the part `s` of the circle in the `A`-representation.
* `BVBFV.ClosedDisc.point`: the complex coordinate.
* `BVBFV.ClosedDisc.exists_point_extChartAt_symm`: the complex coordinate in a chart.
-/

open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The closed unit disc with the part `s` of the circle in the `A`-representation. -/
def closedDisc (s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))
    (hs : IsClopen s) : PolarisedManifold 1 where
  M := Manifold.ClosedBall (1 + 1)
  orientation := Manifold.ClosedBall.orientation (1 + 1)
  N := Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1
  boundaryOrientation := Manifold.sphereOrientation 1
  incl := Manifold.ClosedBall.sphereInclusion 1
  smooth_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 1
  isBoundary := Manifold.ClosedBall.isBoundary_sphereInclusion 1
  aPart := s
  isClopen_aPart := hs

namespace ClosedDisc

/-- The complex number with given coordinates. -/
def toComplex : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem toComplex_apply (v : EuclideanSpace ℝ (Fin (1 + 1))) :
    toComplex v = v 0 + v 1 * Complex.I := by
  rw [toComplex, ← OrthonormalBasis.sum_repr_symm]
  simp [Fin.sum_univ_two]

/-- The complex coordinate of a point of the disc. -/
def point (x : Manifold.ClosedBall (1 + 1)) : ℂ :=
  toComplex x.val

theorem norm_point (x : Manifold.ClosedBall (1 + 1)) : ‖point x‖ = ‖x.val‖ :=
  toComplex.norm_map _

theorem norm_point_le (x : Manifold.ClosedBall (1 + 1)) : ‖point x‖ ≤ 1 :=
  (norm_point x).trans_le x.norm_val_le

theorem injective_point : Function.Injective point := fun _ _ h =>
  Manifold.ClosedBall.ext (toComplex.injective h)

theorem contMDiff_point : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ point :=
  toComplex.contDiff.contMDiff.comp Manifold.ClosedBall.contMDiff_val

theorem re_toComplex (v : EuclideanSpace ℝ (Fin (1 + 1))) : (toComplex v).re = v 0 := by
  simp [toComplex_apply]

/-- One plus a number of the right half plane is not zero. -/
theorem one_add_conj_ne_zero {a : ℂ} (ha : 0 ≤ a.re) : 1 + conj a ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.conj_re, Complex.zero_re] at h1
  linarith

/-- The inversion which defines the charts, in complex coordinates. -/
theorem toComplex_inversion {a : EuclideanSpace ℝ (Fin (1 + 1))} (ha : 0 ≤ a 0) :
    toComplex (EuclideanGeometry.inversion (Manifold.ClosedBall.pole (1 + 1)) (Real.sqrt 2) a) =
      (1 - conj (toComplex a)) / (1 + conj (toComplex a)) := by
  have hp : toComplex (Manifold.ClosedBall.pole (1 + 1)) = -1 := by
    simp [toComplex_apply, Manifold.ClosedBall.pole]
  have h1 : 1 + conj (toComplex a) ≠ 0 := one_add_conj_ne_zero (by rwa [re_toComplex])
  have h3 : 1 + conj (toComplex a) = conj (1 + toComplex a) := by rw [map_add, map_one]
  have h2 : 1 + toComplex a ≠ 0 := fun h => h1 (by rw [h3, h, map_zero])
  have hd : ((dist a (Manifold.ClosedBall.pole (1 + 1)) : ℝ) : ℂ) ^ 2 =
      (1 + toComplex a) * (1 + conj (toComplex a)) := by
    rw [dist_eq_norm, ← toComplex.norm_map, map_sub, hp, sub_neg_eq_add, add_comm, h3,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hp,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div, div_pow, hd, ← Complex.ofReal_pow,
    Real.sq_sqrt zero_le_two]
  push_cast
  field_simp
  ring

/-- The complex coordinate of the disc in terms of that of a chart, `s` being a sign. -/
def cayley (s a : ℂ) : ℂ :=
  s * ((1 - conj a) / (1 + conj a))

/-- The complex coordinate in a chart. -/
theorem exists_point_extChartAt_symm (x₀ : Manifold.ClosedBall (1 + 1)) :
    ∃ s : ℂ, s * s = 1 ∧ conj s = s ∧ ∀ a ∈ (extChartAt (𝓡∂ (1 + 1)) x₀).target,
      point ((extChartAt (𝓡∂ (1 + 1)) x₀).symm a) = cayley s (toComplex a) := by
  have key : ∀ (U : EuclideanSpace ℝ (Fin (1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + 1))) (s : ℂ),
      chartAt (EuclideanHalfSpace (1 + 1)) x₀ = Manifold.ClosedBall.chart U →
      (∀ v, toComplex (U.symm v) = s * toComplex v) →
      ∀ a ∈ (extChartAt (𝓡∂ (1 + 1)) x₀).target,
        point ((extChartAt (𝓡∂ (1 + 1)) x₀).symm a) = cayley s (toComplex a) := by
    intro U s hU hs a ha
    have ha' : a ∈ Set.range (𝓡∂ (1 + 1)) := extChartAt_target_subset_range x₀ ha
    have ha0 : 0 ≤ a 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at ha'
    have hv : ((extChartAt (𝓡∂ (1 + 1)) x₀).symm a) =
        (Manifold.ClosedBall.chart U).symm ((𝓡∂ (1 + 1)).symm a) := by
      rw [extChartAt_coe_symm, hU]
      rfl
    rw [hv, point, Manifold.ClosedBall.val_chart_symm_apply, hs,
      show ((𝓡∂ (1 + 1)).symm a).1 = a from (𝓡∂ (1 + 1)).right_inv ha', toComplex_inversion ha0,
      cayley]
  by_cases h : x₀.val = Manifold.ClosedBall.pole (1 + 1)
  · exact ⟨-1, by ring, by simp, key (LinearIsometryEquiv.neg ℝ) (-1)
      (by rw [Manifold.ClosedBall.chartAt_eq, if_pos h]) fun v => by
        rw [neg_one_mul, ← map_neg]
        rfl⟩
  · exact ⟨1, by ring, by simp, key (LinearIsometryEquiv.refl ℝ _) 1
      (by rw [Manifold.ClosedBall.chartAt_eq, if_neg h]) fun v => by
        rw [one_mul]
        rfl⟩

end ClosedDisc

end BVBFV
