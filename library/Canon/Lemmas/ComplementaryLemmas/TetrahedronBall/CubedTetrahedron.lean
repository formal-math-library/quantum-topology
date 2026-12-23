/-
The ball as the image of a tetrahedron, with the cube of the radius for the radius.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Basic

/-!
# The tetrahedron with the cube of the radius

The map `x ↦ ‖x‖² x` is a homeomorphism of the closed unit ball of `ℝ³` onto itself. The
tetrahedron is mapped onto the ball by the usual homeomorphism and then by this one.

## Main definitions

* `ComplementaryLemmas.TetrahedronBall.cubeRadius`: the homeomorphism `x ↦ ‖x‖² x` of the ball.
* `ComplementaryLemmas.TetrahedronBall.cubedTetrahedron`: the ball as the image of the tetrahedron under
  the homeomorphism that ends with it.
-/

noncomputable section

open Set Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- The centre of the ball. -/
def origin : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The map `x ↦ ‖x‖² x` takes the ball into itself. -/
theorem norm_sq_smul_mem (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖x.1‖ ^ 2 • x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := mem_closedBall_zero_iff.1 x.2
  rw [mem_closedBall_zero_iff, norm_smul, norm_pow, norm_norm, ← pow_succ]
  exact pow_le_one₀ (norm_nonneg _) h

/-- The map `x ↦ ‖x‖² x` of the ball is bijective. -/
theorem bijective_norm_sq_smul : Function.Bijective
    fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (⟨‖x.1‖ ^ 2 • x.1, norm_sq_smul_mem x⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h : ‖x.1‖ ^ 2 • x.1 = ‖y.1‖ ^ 2 • y.1 := congrArg Subtype.val hxy
    have hn : ‖x.1‖ = ‖y.1‖ := by
      have h1 := congrArg norm h
      rw [norm_smul, norm_smul, norm_pow, norm_pow, norm_norm, norm_norm, ← pow_succ,
        ← pow_succ] at h1
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1
    refine Subtype.ext ?_
    rcases eq_or_ne ‖y.1‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 (hn.trans h0), norm_eq_zero.1 h0]
    · rw [hn] at h
      exact smul_right_injective _ (pow_ne_zero 2 h0) h
  · rcases eq_or_ne y.1 0 with h0 | h0
    · exact ⟨origin, Subtype.ext (by simp [origin, h0])⟩
    have hy := norm_pos_iff.2 h0
    set r := ‖y.1‖ ^ ((3 : ℝ)⁻¹) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hy _
    have hr3 : r ^ 3 = ‖y.1‖ := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have hnorm : ‖(r / ‖y.1‖) • y.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy.ne']
    refine ⟨⟨(r / ‖y.1‖) • y.1, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [hnorm]
      exact Real.rpow_le_one hy.le (mem_closedBall_zero_iff.1 y.2) (by norm_num)
    · change ‖(r / ‖y.1‖) • y.1‖ ^ 2 • (r / ‖y.1‖) • y.1 = y.1
      rw [hnorm, smul_smul, mul_div_assoc', ← pow_succ, hr3, div_self hy.ne', one_smul]

/-- The homeomorphism `x ↦ ‖x‖² x` of the closed unit ball. -/
def cubeRadius : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_norm_sq_smul)
    (((continuous_subtype_val.norm.pow 2).smul continuous_subtype_val).subtype_mk _)

/-- The values of the homeomorphism. -/
theorem cubeRadius_apply (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (cubeRadius x).1 = ‖x.1‖ ^ 2 • x.1 := rfl

/-- The closed unit ball, given as a single tetrahedron, with the cube of the radius for the
radius. -/
def cubedTetrahedron : PLManifold 3 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  { tetrahedron with homeo := toClosedBall.trans cubeRadius }

end ComplementaryLemmas.TetrahedronBall

end
