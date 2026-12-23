/-
The loop of rotations of the Gluck twist generates the fundamental group of the rotation group.
-/
import Canon.Bordism.GluckTwist
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.SphereRotation

/-!
# The loop of rotations of the Gluck twist

Over the circle the Gluck twist turns the sphere by a loop of rotations.  Lifted to the unit
quaternions, which cover the rotations twice, the loop is a path from `1` to `-1`.  So it generates
the fundamental group of the rotation group, which has two elements.

## Main result

* `BordismB.exists_loop_axialRotation`: the loop of rotations and its class.
-/

open ComplementaryLemmas.AddedInstanton Metric Published2.Rotation Topology
open scoped Quaternion Real unitInterval

namespace BordismB

/-- The unit quaternion of the rotation about the third axis through the angle `2 φ`. -/
private noncomputable def axisPoint (φ : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(Real.cos φ : ℍ[ℝ]) + imaginary ![0, 0, Real.sin φ], by
    have h := Quaternion.normSq_eq_norm_mul_self
      ((Real.cos φ : ℍ[ℝ]) + imaginary ![0, 0, Real.sin φ])
    have h' : Quaternion.normSq ((Real.cos φ : ℍ[ℝ]) + imaginary ![0, 0, Real.sin φ]) = 1 := by
      simp [Quaternion.normSq_def']
    rw [h'] at h
    exact mem_sphere_zero_iff_norm.2 (by
      nlinarith [norm_nonneg ((Real.cos φ : ℍ[ℝ]) + imaginary ![0, 0, Real.sin φ])])⟩

private theorem continuous_axisPoint : Continuous axisPoint := by
  refine Continuous.subtype_mk ?_ _
  have h (φ : ℝ) : imaginary ![0, 0, Real.sin φ] = Real.sin φ • imaginary ![0, 0, 1] := by
    ext <;> simp
  simp_rw [h]
  have := Quaternion.continuous_coe
  fun_prop

private theorem toEuclideanLin_axisPoint (φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (ofUnitQuaternion (axisPoint φ)).1 x =
      axialRotation (Circle.exp (2 * φ)) x := by
  have hr : (Complex.exp (2 * φ * Complex.I)).re = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    rw [← Real.cos_two_mul', ← Complex.exp_ofReal_mul_I_re, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hi : (Complex.exp (2 * φ * Complex.I)).im = 2 * Real.sin φ * Real.cos φ := by
    rw [← Real.sin_two_mul, ← Complex.exp_ofReal_mul_I_im, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  ext r
  fin_cases r <;>
    simp [hr, hi, axisPoint, axialRotation, ofUnitQuaternion, conjMatrix, coordinates,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Circle.coe_exp]
  · ring
  · ring
  · linear_combination x 2 * Real.sin_sq_add_cos_sq φ

/-- **The loop of the Gluck twist generates the fundamental group of the rotations.** The rotations
through the angles `2 π t` about the third axis, by which the twist acts on the sphere over the
points of the circle, form a loop in the rotation group of space. The fundamental group of this
group has two elements, and the loop represents the one that is not trivial. -/
theorem exists_loop_axialRotation :
    ∃ γ : Path (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1,
      (∀ (t : I) (x : EuclideanSpace ℝ (Fin 3)),
        Matrix.toEuclideanLin (γ t).1 x = axialRotation (Circle.exp (2 * π * t)) x) ∧
      Nat.card (FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) = 2 ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by
  have := Quaternion.simplyConnectedSpace_sphere
  have h2 : IsQuotientMap ofUnitQuaternion := continuous_ofUnitQuaternion.isClosedMap.isQuotientMap
    continuous_ofUnitQuaternion ofUnitQuaternion_surjective
  have h3 : (ofUnitQuaternion.ker : Set (sphere (0 : ℍ[ℝ]) 1)) = {1, -1} := by
    ext q
    exact MonoidHom.mem_ker.trans (eq_comm.trans ((map_one ofUnitQuaternion) ▸
      ofUnitQuaternion_eq_iff (p := 1)))
  have hp := h2.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (h3 ▸ (Set.toFinite {1, -1}).isDiscrete)
  have h0 : axisPoint 0 = 1 := Subtype.ext (by ext <;> simp [axisPoint])
  have h1 : axisPoint π = -1 := Subtype.ext (by ext <;> simp [axisPoint])
  let Γ : Path (1 : sphere (0 : ℍ[ℝ]) 1) (-1) :=
    { toFun := fun t => axisPoint (π * t)
      continuous_toFun := continuous_axisPoint.comp (by fun_prop)
      source' := by simp [h0]
      target' := by simp [h1] }
  have hm : ofUnitQuaternion (-1) = 1 :=
    (ofUnitQuaternion_eq_iff.2 (.inr (neg_neg 1).symm)).trans (map_one _)
  let γ : Path (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 :=
    (Γ.map hp.continuous).cast (map_one _).symm hm.symm
  have hne : (1 : sphere (0 : ℍ[ℝ]) 1) ≠ -1 := fun h => by
    have := congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).re) h
    norm_num at this
  refine ⟨γ, fun t x => ?_, ?_, fun h => ?_⟩
  · rw [show 2 * π * t = 2 * (π * t) by ring, ← toEuclideanLin_axisPoint]
    rfl
  · have e := hp.fundamentalGroupEquiv (x := 1) ⟨1, map_one _⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_congr MulOpposite.opEquiv.symm]
    exact (congrArg Set.ncard h3).trans (Set.ncard_pair hne)
  · have h4 := (hp.fundamentalGroupToMulOpposite_eq_one_iff (e := ⟨1, map_one _⟩)
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).1 (by rw [h, map_one])
    have h5 := hp.isCoveringMap.monodromy_eq_of_map_eq (γ := Path.Homotopic.Quotient.mk γ)
      (ex := ⟨1, map_one _⟩) (ey := ⟨-1, hm⟩) (Path.Homotopic.Quotient.mk Γ) rfl
    exact hne (congrArg Subtype.val (h4.symm.trans h5))

end BordismB
