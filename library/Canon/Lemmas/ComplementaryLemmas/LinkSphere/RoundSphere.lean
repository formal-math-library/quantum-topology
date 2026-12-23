/-
The round sphere around the origin of flat space, as an object of the bordism category.
-/
import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.Lemmas.Bordism.FlatConnection
import Canon.Lemmas.Bordism.FlatDevelopmentMaps
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The round sphere around the origin

Let `G` be a group over `O(n)`.  A continuous map `S` from the punctured space `ℝⁿ ∖ 0` to `O(n)`
gives it a structure for `G`: the bundle is the product with `G`, and the frame with matrix `A` at
`x` has the matrix `S x * A`.  With this structure the unit sphere is an object of the bordism
category, with the arrow of time to the outside.

For `S = 1` the structure is that of flat space.  For other maps `S` it need not extend over the
origin.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set Bordism
open scoped ContDiff HnManifold

noncomputable section

namespace ComplementaryLemmas.LinkSphere

/-- The Euclidean space without the origin. -/
def punctured (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The punctured space, placed in flat space. -/
def inclusion (n : ℕ) : FlatFrame.Development (𝓡 n) (punctured n) where
  toFun := Subtype.val
  contMDiff := contMDiff_subtype_val
  injective_mfderiv x := by
    rw [Manifold.mfderiv_opens_subtype_val]
    exact Function.injective_id

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  (S : C(punctured n, Matrix.orthogonalGroup (Fin n) ℝ))

/-- The frames of the punctured space are the pairs of a point and an orthogonal matrix; here the
matrix of a frame at `x` is multiplied by `S x`. -/
def frames : OrthonormalFrameBundle (𝓡 n) (inclusion n).Space ≃ₜ
    (inclusion n).Space × Matrix.orthogonalGroup (Fin n) ℝ :=
  (inclusion n).frameHomeomorph.trans
    { toFun p := (p.1, S p.1 * p.2)
      invFun p := (p.1, (S p.1)⁻¹ * p.2)
      left_inv p := by simp
      right_inv p := by simp
      continuous_toFun := continuous_fst.prodMk
        ((S.continuous.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        ((S.continuous.comp continuous_fst).inv.mul continuous_snd) }

/-- Turning a frame multiplies its matrix on the right. -/
theorem frames_smul (b : OrthonormalFrameBundle (𝓡 n) (inclusion n).Space)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : (frames S (b.smul A)).2 = (frames S b).2 * A := by
  change S b.proj * FlatFrame.toMatrix ((inclusion n).frameAt (b.smul A)).frame =
    S b.proj * FlatFrame.toMatrix ((inclusion n).frameAt b).frame * A
  rw [FlatFrame.Development.frameAt_smul, FlatFrame.toMatrix_smul, mul_assoc]

/-- The punctured space with the structure given by `S`. -/
def germ : HnManifold.{0} (𝓡 n) ρ :=
  .ofFrames (frames S) (fun _ ↦ rfl) (frames_smul S) ρ

/-- The time function `|x|² - 1` on the punctured space. -/
def time (x : punctured n) : ℝ := ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 - 1

/-- The time function is smooth. -/
theorem contMDiff_time : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (time (n := n)) :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.comp contMDiff_subtype_val

/-- The derivative of the time function. -/
theorem mfderiv_time_apply (x : punctured n) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) time x v =
      2 * inner ℝ (x : EuclideanSpace ℝ (Fin n)) (show EuclideanSpace ℝ (Fin n) from v) := by
  have hx : HasMFDerivAt (𝓡 n) (𝓡 n) (Subtype.val : punctured n → EuclideanSpace ℝ (Fin n)) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [← Manifold.mfderiv_opens_subtype_val (I := 𝓡 n) (punctured n) x]
    exact ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - 1)
      (2 • innerSL ℝ (x : EuclideanSpace ℝ (Fin n))) x :=
    ((hasStrictFDerivAt_norm_sq (x : EuclideanSpace ℝ (Fin n))).hasFDerivAt).sub_const 1
  refine (DFunLike.congr_fun (hf.hasMFDerivAt.comp x hx).mfderiv v).trans ?_
  exact nsmul_eq_mul 2 (inner ℝ (x : EuclideanSpace ℝ (Fin n)) _)

/-- The points at time zero are those of the unit sphere. -/
theorem time_eq_zero_iff (x : punctured n) :
    time x = 0 ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [time, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The unit sphere is compact. -/
theorem isCompact_time : IsCompact (time (n := n) ⁻¹' {0}) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : Subtype.val '' (time (n := n) ⁻¹' {0}) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨⟨z, ne_zero_of_mem_unit_sphere
      (⟨z, hz⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)⟩, ?_, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((time_eq_zero_iff x).1 hx)
    · exact (time_eq_zero_iff _).2 (mem_sphere_zero_iff_norm.1 hz)
  rw [h]
  exact isCompact_sphere _ _

/-- The time function has no critical point on the unit sphere. -/
theorem mfderiv_time_ne_zero (x : punctured n) (hx : time x = 0) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) time x ≠ 0 := fun h ↦ by
  have h' := (mfderiv_time_apply x (x : EuclideanSpace ℝ (Fin n))).symm.trans
    (DFunLike.congr_fun h _)
  change 2 * inner ℝ (x : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) = 0 at h'
  rw [real_inner_self_eq_norm_sq, (time_eq_zero_iff x).1 hx] at h'
  norm_num at h'

variable [NeZero n]

/-- The unit vector of the first coordinate is not zero. -/
theorem single_mem_punctured :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ∈ punctured n :=
  fun h : EuclideanSpace.single 0 1 = 0 ↦ by
    have := congrArg norm h
    simp at this

/-- The unit sphere with the structure given by `S`, with the arrow of time to the outside. -/
def roundSphere : HnObject.{0} ρ where
  germ := germ ρ S
  t2Space := inferInstanceAs (T2Space (punctured n))
  nonempty := ⟨(⟨_, single_mem_punctured⟩ : punctured n)⟩
  time := time
  contMDiff_time := contMDiff_time
  isCompact_time := isCompact_time
  mfderiv_time_ne_zero := mfderiv_time_ne_zero
  arrow := ⟨fun _ ↦ ArrowsOfTime.standard, IsLocallyConstant.const _⟩

open Classical in
/-- A point of the space as a point of the punctured space; the origin goes to a unit vector. -/
def toPunctured (x : EuclideanSpace ℝ (Fin n)) : punctured n :=
  if h : x ∈ punctured n then ⟨x, h⟩ else ⟨EuclideanSpace.single 0 1, single_mem_punctured⟩

/-- Away from the origin the point stays where it is. -/
theorem coe_toPunctured {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (toPunctured x : EuclideanSpace ℝ (Fin n)) = x := by
  rw [toPunctured, dif_pos (show x ∈ punctured n from hx)]

/-- Near a point away from the origin the map is the identity. -/
theorem coe_toPunctured_eventuallyEq {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (toPunctured y : EuclideanSpace ℝ (Fin n))) =ᶠ[nhds x] id :=
  Filter.mem_of_superset (isOpen_ne.mem_nhds hx) fun _ hy ↦ coe_toPunctured hy

/-- Away from the origin this map is smooth. -/
theorem contMDiffAt_toPunctured {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ toPunctured x :=
  Manifold.contMDiffWithinAt_opens_iff.2 (contMDiffWithinAt_id.congr_of_eventuallyEq
    (nhdsWithin_le_nhds (coe_toPunctured_eventuallyEq hx)) (coe_toPunctured hx))

/-- Its derivative is the identity. -/
theorem mfderiv_toPunctured {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    mfderiv (𝓡 n) (𝓡 n) toPunctured x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have h := mfderiv_comp x (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n)
    (g := (Subtype.val : punctured n → EuclideanSpace ℝ (Fin n))) (f := toPunctured)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_toPunctured hx).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact h.symm.trans (((coe_toPunctured_eventuallyEq hx).mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)).trans
    mfderiv_id)

omit [NeZero n] in
/-- A point of the unit sphere is not the origin. -/
theorem ne_zero_of_mem_sphere {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) :
    x ≠ 0 :=
  ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The map takes the unit sphere bijectively to the set of the points at time zero. -/
theorem bijOn_toPunctured :
    Set.BijOn toPunctured (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (time ⁻¹' {0}) := by
  refine ⟨fun x hx ↦ (time_eq_zero_iff _).2 ?_, fun x hx y hy h ↦ ?_, fun y hy ↦
    ⟨y, mem_sphere_zero_iff_norm.2 ((time_eq_zero_iff y).1 hy), Subtype.ext (coe_toPunctured y.2)⟩⟩
  · rw [coe_toPunctured (ne_zero_of_mem_sphere hx)]
    exact mem_sphere_zero_iff_norm.1 hx
  · rw [← coe_toPunctured (ne_zero_of_mem_sphere hx), h,
      coe_toPunctured (ne_zero_of_mem_sphere hy)]

/-- The radius points along the arrow of time. -/
theorem pointsForward_toPunctured {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) :
    (roundSphere ρ S).PointsForward ⟨toPunctured x, bijOn_toPunctured.mapsTo hx⟩
      (mfderiv (𝓡 n) (𝓡 n) toPunctured x x) := by
  have h : (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) time (toPunctured x) (mfderiv (𝓡 n) (𝓡 n) toPunctured x x) : ℝ) =
      2 * inner ℝ x x := by
    rw [mfderiv_toPunctured (ne_zero_of_mem_sphere hx)]
    refine (mfderiv_time_apply (toPunctured x) x).trans ?_
    rw [coe_toPunctured (ne_zero_of_mem_sphere hx)]
  refine iff_of_true rfl (h ▸ ?_)
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx]
  norm_num

omit [NeZero n] in
/-- The vectors of the frame of a matrix are its columns. -/
theorem frameOf_apply (x : (inclusion n).Space) (A : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    (show EuclideanSpace ℝ (Fin n) from (inclusion n).frameOf x A j) =
      WithLp.toLp 2 fun i ↦ (A : Matrix (Fin n) (Fin n) ℝ) i j := by
  have h := congrArg (fun b : OrthonormalBasis (Fin n) ℝ
    (TangentSpace (𝓡 n) ((inclusion n).toFun x)) ↦ (show EuclideanSpace ℝ (Fin n) from b j))
      ((inclusion n).map_frameOf x A)
  exact ((DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val (I := 𝓡 n) (punctured n) x)
    ((inclusion n).frameOf x A j)).symm.trans h).trans (FlatFrame.ofMatrix_eq _ A j)

omit [NeZero n] in
/-- The unit vectors of the coordinates have a positive definite matrix in the standard frame. -/
theorem posDef_frameOf_one (x : (inclusion n).Space) (v : Fin n → TangentSpace (𝓡 n) x)
    (hv : ∀ j, (show EuclideanSpace ℝ (Fin n) from v j) = EuclideanSpace.single j 1) :
    (((inclusion n).frameOf x 1).toBasis.toMatrix v).PosDef := by
  refine ((inclusion n).frameOf x 1).posDef_toMatrix_of_smul one_pos fun j ↦
    (hv j).trans (Eq.trans ?_ ((frameOf_apply x 1 j).symm.trans (one_smul ℝ _).symm))
  exact PiLp.ext fun i ↦ by simp [Matrix.one_apply]

omit [NeZero n] in
/-- In the structure given by `S` the frame of a matrix `A` at `x` has the matrix `S x * A`. -/
theorem frames_frameOf (x : (inclusion n).Space) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (frames S ⟨x, (inclusion n).frameOf x A⟩).2 = S x * A :=
  congrArg (S x * ·)
    (congrArg Prod.snd ((inclusion n).frameHomeomorph.apply_symm_apply (x, A)))

end ComplementaryLemmas.LinkSphere
