/-
The circle around the origin of the plane with the spin structure that does not bound.
-/
import Canon.Lemmas.ComplementaryLemmas.LinkSphere.RoundSphere
import Canon.Lemmas.Bordism.FramedCircleDisc
import Canon.Lemmas.CobordismLow.HomotopyLifting
import Canon.Lemmas.Links3.Topology.SquareSection

/-!
# The spin structure on the punctured plane

The spin group of the plane is the circle, whose square map covers the rotations.  On the punctured
plane there is the spin structure in which the frame of the radius and the tangent has a lift.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set Bordism
open scoped ContDiff HnManifold unitInterval

noncomputable section

/-- Two orthonormal bases with a positive definite transition matrix are equal. -/
theorem OrthonormalBasis.eq_of_posDef_toMatrix {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {e e' : OrthonormalBasis (Fin n) ℝ V}
    (h : (e.toBasis.toMatrix e').PosDef) : e = e' := by
  have h₁ : e.toBasis.toMatrix e' * e.toBasis.toMatrix e' = 1 := by
    have h₂ := (Matrix.mem_orthogonalGroup_iff' _ _).1
      (e.toMatrix_orthonormalBasis_mem_orthogonal e')
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, h.isHermitian] at h₂
  have h₂ : (e.toBasis.toMatrix e' + 1) * (e.toBasis.toMatrix e' - 1) = 0 := by
    rw [mul_sub, add_mul, h₁, mul_one, one_mul, add_comm, sub_self]
  have h₃ : e.toBasis.toMatrix e' = 1 :=
    sub_eq_zero.1 ((h.add Matrix.PosDef.one).isUnit.mul_right_eq_zero.1 h₂)
  refine DFunLike.ext _ _ fun j ↦ ?_
  rw [← e.toBasis.sum_toMatrix_smul_self e' j, h₃]
  simp [Matrix.one_apply]

namespace ComplementaryLemmas.LinkSphere

/-- A principal bundle over a normed space has a section over the unit ball. -/
theorem exists_section_closedBall {G : Type*} [Group G] [TopologicalSpace G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] (P : PrincipalBundle G V) :
    ∃ L : C(Metric.closedBall (0 : V) 1, P.E), ∀ x, P.proj (L x) = x := by
  have : CompactSpace (Metric.closedBall (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  choose e he _ using P.exists_trivialization
  let H : C(Metric.closedBall (0 : V) 1 × I, V) := ⟨fun q ↦ (q.2 : ℝ) • q.1.1, by fun_prop⟩
  obtain ⟨p, hp⟩ := P.surjective_proj 0
  obtain ⟨L, hL, -⟩ := CobordismLow.exists_homotopyLift e (fun b ↦ ⟨b, he b⟩) H
    (ContinuousMap.const _ p) fun z ↦ by simp [H, hp]
  exact ⟨L.comp ((ContinuousMap.id _).prodMk (.const _ 1)), fun x ↦
    (hL (x, 1)).trans (by simp [H])⟩

/-- The double cover of the rotations of the plane by the circle. -/
def spin : Circle →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ where
  toMonoidHom := FlatFrame.circleRotation.toMonoidHom.comp (powMonoidHom 2)
  continuous_toFun := FlatFrame.circleRotation.continuous.comp (continuous_pow 2)

/-- It is the rotation by the square. -/
theorem spin_apply (z : Circle) : spin z = FlatFrame.circleRotation (z ^ 2) := rfl

/-- Every rotation is covered. -/
theorem exists_spin_eq (z : Circle) : ∃ w, spin w = FlatFrame.circleRotation z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t / 2), (spin_apply _).trans (congrArg _
    (by rw [pow_two, ← Circle.exp_add, add_halves]))⟩

/-- The direction of a point of the punctured plane. -/
def angle : C(punctured 2, Circle) where
  toFun x := ⟨Complex.orthonormalBasisOneI.repr.symm x / ‖(x : EuclideanSpace ℝ (Fin 2))‖, by
    have : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, LinearIsometryEquiv.norm_map, Complex.norm_real, norm_norm, div_self this]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)) fun x h ↦ ?_
    exact x.2 (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 h))

/-- The matrix which takes the frame of the radius and the tangent to the standard frame. -/
def untwist : C(punctured 2, Matrix.orthogonalGroup (Fin 2) ℝ) where
  toFun x := FlatFrame.circleRotation (angle x)⁻¹
  continuous_toFun := FlatFrame.circleRotation.continuous.comp angle.continuous.inv

/-- In this structure the frame of the radius and the tangent has a lift. -/
theorem θ_radialFrame (x : punctured 2) :
    (germ spin untwist).hnStructure.θ
        ⟨x, (inclusion 2).frameOf x (FlatFrame.circleRotation (angle x))⟩ =
      PrincipalBundle.extendGroup.mk (P := PrincipalBundle.trivial (punctured 2) Circle) spin
        ((x, 1), 1) := by
  refine (HnManifold.ofFrames_θ_eq_iff (h₂ := frames_smul untwist)).2 ⟨rfl, ?_⟩
  refine (frames_frameOf untwist x _).trans ?_
  rw [map_one, mul_one]
  exact (map_mul FlatFrame.circleRotation _ _).symm.trans
    ((congrArg _ (inv_mul_cancel _)).trans (map_one _))

/-- The flat plane with a spin structure. -/
def plane (T : HnStructure.{0} (𝓡 2) (FlatFrame.Development.refl 2).Space spin) :
    HnManifold.{0} (𝓡 2) spin where
  carrier := (FlatFrame.Development.refl 2).Space
  hnStructure := T

/-- The matrix of the frame of a point of the bundle. -/
def matrix (T : HnStructure.{0} (𝓡 2) (FlatFrame.Development.refl 2).Space spin) :
    C(T.bundle.E, Matrix.orthogonalGroup (Fin 2) ℝ) where
  toFun p := ((FlatFrame.Development.refl 2).frameHomeomorph (T.frame p)).2
  continuous_toFun := by
    refine continuous_snd.comp ((Homeomorph.continuous _).comp (T.θ.symm.continuous.comp ?_))
    exact continuous_quot_mk.comp (continuous_id.prodMk continuous_const)

variable {T : HnStructure.{0} (𝓡 2) (FlatFrame.Development.refl 2).Space spin}
  {F : T.bundle.E → punctured 2 × Circle} {V : Set (EuclideanSpace ℝ (Fin 2))}

/-- The columns of this matrix are the vectors of the frame. -/
theorem matrix_apply (p : T.bundle.E) (j : Fin 2) :
    (show EuclideanSpace ℝ (Fin 2) from (T.frame p).frame j) =
      WithLp.toLp 2 fun i ↦ (matrix T p : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  (FlatFrame.Development.refl_deriv _ _).symm

/-- The frame of a point of the bundle lies over the same point. -/
theorem proj_frame (p : T.bundle.E) : (T.frame p).proj = T.bundle.proj p :=
  (T.proj_θ _).symm.trans (congrArg _ (T.θ.apply_symm_apply _))

/-- A frame in which the columns of a matrix have a positive definite matrix is the frame of that
matrix. -/
theorem eq_frameOf {x : (inclusion 2).Space} {e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)}
    {v : Fin 2 → TangentSpace (𝓡 2) x} {A : Matrix.orthogonalGroup (Fin 2) ℝ}
    (he : (e.toBasis.toMatrix v).PosDef)
    (hv : ∀ j, (show EuclideanSpace ℝ (Fin 2) from v j) =
      WithLp.toLp 2 fun i ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) i j) :
    e = (inclusion 2).frameOf x A := by
  rw [show v = (inclusion 2).frameOf x A from
    funext fun j ↦ (hv j).trans (frameOf_apply x A j).symm] at he
  exact OrthonormalBasis.eq_of_posDef_toMatrix he

/-- The direction, as a complex number. -/
theorem coe_angle (x : punctured 2) : (angle x : ℂ) =
    Complex.orthonormalBasisOneI.repr.symm x / ‖(x : EuclideanSpace ℝ (Fin 2))‖ := rfl

/-- The direction of a point of the unit circle is the point itself. -/
theorem coe_angle_toPunctured (z : Metric.sphere (0 : ℂ) 1) :
    (angle (toPunctured (Complex.orthonormalBasisOneI.repr z)) : ℂ) = z := by
  have hz : ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 z.2)
  rw [coe_angle, coe_toPunctured (ne_zero_of_mem_sphere (mem_sphere_zero_iff_norm.2 hz)), hz,
    LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_one, div_one]

end ComplementaryLemmas.LinkSphere
