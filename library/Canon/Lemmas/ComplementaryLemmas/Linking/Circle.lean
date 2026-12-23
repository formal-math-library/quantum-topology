import Canon.Lemmas.ComplementaryLemmas.Linking.Segment
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The circle as a chain without boundary

Two half circles add up to a chain with boundary zero. It meets the point `i` with intersection
number `±1`, while the chain zero, which has the same boundary, does not meet it. So the number of
intersections with a point depends on the chain and not only on its boundary: a point is not a
boundary.

## Main definitions

* `ComplementaryLemmas.Linking.circleChain`: the sum of the two half circles.

## Main results

* `ComplementaryLemmas.Linking.isChainBoundary_circleChain`: its boundary is zero.
* `ComplementaryLemmas.Linking.intersectionNumber_circleChain_ne_zero`: it meets a point.
-/

open Set Function Manifold Filter Real
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Linking

open ChainBoundary

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc

/-- The half circle from the angle `c` to the angle `c + π`. -/
def halfCircleMap (c : ℝ) (t : Icc (0 : ℝ) 1) : Circle := Circle.exp (segmentMap c (c + π) t)

/-- A half circle is smooth. -/
theorem contMDiff_halfCircleMap (c : ℝ) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) (𝓡 1) ∞ (halfCircleMap c) :=
  contMDiff_circleExp.comp (contMDiff_segmentMap c (c + π))

/-- The half circle from the angle `c` to the angle `c + π`, as a piece of a chain. -/
def halfCircle (c : ℝ) : OrientedCornerMap (𝓡 1) Circle 1 :=
  arc (halfCircleMap c) (contMDiff_halfCircleMap c)

/-- The sum of the two half circles. -/
def circleChain : GeometricChain (𝓡 1) Circle 1 :=
  .single (halfCircle 0) 1 + .single (halfCircle π) 1

/-- The angle of a point on a half circle. -/
theorem segmentMap_add_pi (c : ℝ) (t : Icc (0 : ℝ) 1) : segmentMap c (c + π) t = c + t * π := by
  simp [segmentMap]

/-- The point `i` does not lie on the lower half circle. -/
theorem notMem_range_halfCircleMap : Circle.exp (π / 2) ∉ range (halfCircleMap π) := by
  rintro ⟨t, ht⟩
  have h0 := t.2.1
  have h1 := t.2.2
  have hpi := pi_pos
  rw [halfCircleMap, segmentMap_add_pi] at ht
  have h := Circle.exp_injOn_Icc (a := π / 2) (b := 2 * π) (by linarith)
    ⟨by nlinarith, by nlinarith⟩ ⟨le_rfl, by linarith⟩ ht
  nlinarith

/-- The derivative of the exponential map of the circle is injective. -/
theorem mfderiv_circleExp_ne_zero (x : ℝ) {v : ℝ} (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp x v ≠ 0 := fun h ↦ by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let c : Circle → ℂ := (↑)
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 c := contMDiff_coe_sphere (E := ℂ)
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp := contMDiff_circleExp
  have h1 := ((hc.mdifferentiableAt one_ne_zero).hasMFDerivAt (x := Circle.exp x)).comp x
    (he.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
      (Complex.exp (x * Complex.I) * (1 * Complex.I)) x :=
    (Complex.ofRealCLM.hasDerivAt.mul_const _).cexp
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) x _ := h2.hasFDerivAt.hasMFDerivAt
  have h4 := congrArg (fun L ↦ L v) (hasMFDerivAt_unique h1 h3)
  have h5 : v • (Complex.exp (x * Complex.I) * (1 * Complex.I)) = 0 :=
    h4.symm.trans ((congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c (Circle.exp x)) h).trans (map_zero _))
  simp [hv, Complex.exp_ne_zero] at h5

/-- The two half circles are different pieces. -/
theorem halfCircle_ne : halfCircle 0 ≠ halfCircle π := fun h ↦ by
  refine notMem_range_halfCircleMap ?_
  have h' : range (halfCircle 0).toFun = range (halfCircle π).toFun := by rw [h]
  exact h' ▸ ⟨(⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1),
    congrArg Circle.exp (by rw [segmentMap_add_pi]; ring)⟩

/-- The boundary of the circle is zero. -/
theorem isChainBoundary_circleChain : IsChainBoundary 0 circleChain := by
  have h (c : ℝ) : IsChainBoundary (.single (point (𝓡 1) (Circle.exp (c + π))) 1 -
      .single (point (𝓡 1) (Circle.exp c)) 1) (.single (halfCircle c) 1) := by
    have h0 : halfCircleMap c 0 = Circle.exp c := by simp [halfCircleMap, segmentMap]
    have h1 : halfCircleMap c 1 = Circle.exp (c + π) := by simp [halfCircleMap, segmentMap]
    refine (isChainBoundary_single_iff one_ne_zero).2 ⟨_, isPieceBoundary_arc _ _, ?_⟩
    rw [one_smul, h0, h1]
  have h2 := isChainBoundary_add (by simpa using halfCircle_ne) (h 0) (h π)
  have h3 : Circle.exp (π + π) = Circle.exp 0 := by
    rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
  rw [h3, zero_add, sub_add_sub_cancel', sub_self] at h2
  exact h2

/-- The circle meets a point with intersection number `±1`. -/
theorem intersectionNumber_circleChain_ne_zero
    (o : Circle → Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin (1 + 0))) :
    GeometricChain.intersectionNumber o circleChain (.single (point (𝓡 1) (Circle.exp (π / 2))) 1)
      ≠ 0 := by
  have : Unique (Fin (1 + 0)) := inferInstanceAs (Unique (Fin 1))
  let t : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : halfCircleMap 0 t = Circle.exp (π / 2) :=
    congrArg Circle.exp (by rw [segmentMap_add_pi]; ring)
  have h1 : (halfCircle π).intersectionNumber o (point (𝓡 1) (Circle.exp (π / 2))) = 0 :=
    intersectionNumber_arc_of_notMem (contMDiff_halfCircleMap π) o notMem_range_halfCircleMap
  have h2 := intersectionNumber_arc (contMDiff_halfCircleMap 0) o (t := t) (by norm_num [t])
    fun s hs ↦ by
      have h0 := s.2.1
      have h1 := s.2.2
      have hpi := pi_pos
      rw [ht, halfCircleMap, segmentMap_add_pi] at hs
      have h := Circle.exp_injOn_Icc (a := 0) (b := π) (by linarith) ⟨by positivity, by nlinarith⟩
        ⟨by positivity, by linarith⟩ hs
      exact Subtype.ext (by simp only [t]; nlinarith)
  have h3 : velocity (𝓡 1) (halfCircleMap 0) t ≠ 0 := by
    have h : HasMFDerivAt (modelWithCornersEuclideanQuadrant 1) (𝓡 1) (halfCircleMap 0) t _ :=
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t
        ((contMDiff_segmentMap 0 (0 + π)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h' := velocity_segmentMap (V := ℝ) 0 (0 + π) (t := t) (by norm_num [t])
    refine fun h0 ↦ mfderiv_circleExp_ne_zero (segmentMap 0 (0 + π) t) pi_pos.ne' ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (segmentMap 0 (0 + π) t)) ?_).trans
      ((congrArg (fun L ↦ L (EuclideanSpace.single 0 1)) h.mfderiv).symm.trans h0)
    exact (h'.trans (by simp)).symm
  have h4 : Module.Ray.someVector (o (halfCircleMap 0 t))
      (fun _ ↦ velocity (𝓡 1) (halfCircleMap 0) t) ≠ 0 := by
    have hb : ⇑(FiniteDimensional.basisSingleton (Fin (1 + 0)) finrank_euclideanSpace_fin _ h3) =
        fun _ ↦ velocity (𝓡 1) (halfCircleMap 0) t :=
      funext (FiniteDimensional.basisSingleton_apply _ _ _ h3)
    exact hb ▸ (AlternatingMap.map_basis_ne_zero_iff _ _).2 (Module.Ray.someVector_ne_zero _)
  rw [ht] at h2 h4
  have h6 : (halfCircle 0).intersectionNumber o (point (𝓡 1) (Circle.exp (π / 2))) ≠ 0 := fun h ↦ by
    have h7 := h2.symm.trans h
    rcases lt_or_gt_of_ne h4 with h8 | h8
    · rw [sign_neg h8] at h7
      exact absurd h7 (by decide)
    · rw [sign_pos h8] at h7
      exact absurd h7 (by decide)
  rw [GeometricChain.intersectionNumber, circleChain, Finsupp.sum_add_index' (by simp)
    (fun _ _ _ ↦ by simp [add_mul]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), h1]
  simpa using h6

end ComplementaryLemmas.Linking
