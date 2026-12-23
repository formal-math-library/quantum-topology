/-
Relative positions of moving points near the boundary, and the linear changes between two charts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Model
import Mathlib.LinearAlgebra.Determinant

/-!
# Normalised configurations

Points of the half space whose first one is off the boundary give a base point, a scale and
relative positions.  A change of chart at the point of collapse acts on relative positions by an
affine map fixing the first one.

## Main definitions

* `BVBFV.normalise X`: scale, base point and relative positions of the moving points `X`.
* `BVBFV.relativeLinear κ T q`, `BVBFV.relativeAffine κ T q`: the action on relative positions.

## Main results

* `BVBFV.masterPoint_normalise`: they give the points back.
* `BVBFV.det_relativeLinear`: the determinant of the linear part.
-/

open Set Filter Module
open scoped Topology

noncomputable section

namespace BVBFV

variable {n k' m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linear part of the relative position of a point. -/
def pointLinear : FacePoint k' m → ConfigurationVector n k' m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v =>
      Fin.cases 0 (fun v' => (ContinuousLinearMap.proj v').comp (ContinuousLinearMap.fst ℝ _ _)) v
  | Sum.inr b => (horizontalLift n).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

theorem pointPosition_eq_add (a : FacePoint k' m) (z : ConfigurationVector n k' m) :
    pointPosition a z = pointPosition a 0 + pointLinear a z := by
  rcases a with v | b
  · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ <;>
      simp [pointPosition, pointLinear, boundaryRelative]
  · simp [pointPosition, pointLinear]

theorem hasFDerivAt_pointPosition (a : FacePoint k' m) (z : ConfigurationVector n k' m) :
    HasFDerivAt (pointPosition a) (pointLinear a) z := by
  rw [show pointPosition a = fun z => pointPosition a 0 + pointLinear a z from
    funext (pointPosition_eq_add a)]
  exact (pointLinear a).hasFDerivAt.const_add _

/-- Scale, base point and relative positions of moving points. -/
def normalise (X : FacePoint k' m → W → EuclideanSpace ℝ (Fin (n + 1))) (w : W) :
    ℝ × FaceSpace n k' m :=
  (X (Sum.inl 0) w 0, horizontalPart (X (Sum.inl 0) w),
    fun v => (X (Sum.inl 0) w 0)⁻¹ •
      (X (Sum.inl v.succ) w - horizontalLift n (horizontalPart (X (Sum.inl 0) w))),
    fun b => (X (Sum.inl 0) w 0)⁻¹ •
      (horizontalPart (X (Sum.inr b) w) - horizontalPart (X (Sum.inl 0) w)))

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- **The normalised configuration gives the points back.** -/
theorem masterPoint_normalise {X : FacePoint k' m → W → EuclideanSpace ℝ (Fin (n + 1))} {w : W}
    (h : X (Sum.inl 0) w 0 ≠ 0) (hb : ∀ b, X (Sum.inr b) w 0 = 0) (a : FacePoint k' m) :
    masterPoint a (normalise X w) = X a w := by
  rcases a with v | b
  · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · ext l
      refine Fin.cases ?_ (fun i => ?_) l <;>
        simp [masterPoint, normalise, pointPosition, boundaryRelative, horizontalPart,
          Fin.succ_ne_zero]
    · simp only [masterPoint, normalise, pointPosition, boundaryRelative, Fin.cons_succ]
      rw [smul_inv_smul₀ h, add_sub_cancel]
  · rw [masterPoint_inr]
    simp only [boundaryPosition, normalise, smul_inv_smul₀ h, add_sub_cancel]
    exact horizontalLift_horizontalPart (hb b)

/-- The differential of the normalised configuration. -/
theorem exists_hasFDerivAt_normalise {X : FacePoint k' m → W → EuclideanSpace ℝ (Fin (n + 1))}
    {D : FacePoint k' m → W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {w : W}
    (hX : ∀ a, HasFDerivAt (X a) (D a) w) (h : X (Sum.inl 0) w 0 ≠ 0) :
    ∃ DN : W →L[ℝ] ℝ × FaceSpace n k' m, HasFDerivAt (normalise X) DN w ∧
      ∀ b, (DN b).1 = D (Sum.inl 0) b 0 ∧ (DN b).2.1 = horizontalPart (D (Sum.inl 0) b) ∧
        (D (Sum.inl 0) b = 0 → (DN b).2.2 =
          (fun v => (X (Sum.inl 0) w 0)⁻¹ • D (Sum.inl v.succ) b,
            fun c => (X (Sum.inl 0) w 0)⁻¹ • horizontalPart (D (Sum.inr c) b))) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp w (hX (Sum.inl 0))
  have hinv := (hasDerivAt_inv h).comp_hasFDerivAt w h0
  have hp : ∀ a, HasFDerivAt (fun w => horizontalPart (X a w))
      ((horizontalProj n).comp (D a)) w := fun a =>
    (horizontalProj n).hasFDerivAt.comp w (hX a)
  have hv : ∀ v : Fin k', HasFDerivAt (fun w => (X (Sum.inl 0) w 0)⁻¹ •
      (X (Sum.inl v.succ) w - horizontalLift n (horizontalPart (X (Sum.inl 0) w)))) _ w :=
    fun v => hinv.smul ((hX _).sub ((horizontalLift n).hasFDerivAt.comp w (hp (Sum.inl 0))))
  have hc : ∀ b : Fin m, HasFDerivAt (fun w => (X (Sum.inl 0) w 0)⁻¹ •
      (horizontalPart (X (Sum.inr b) w) - horizontalPart (X (Sum.inl 0) w))) _ w :=
    fun b => hinv.smul ((hp _).sub (hp (Sum.inl 0)))
  refine ⟨_, h0.prodMk ((hp (Sum.inl 0)).prodMk ((hasFDerivAt_pi.2 hv).prodMk
    (hasFDerivAt_pi.2 hc))), fun b => ⟨rfl, rfl, fun hb => ?_⟩⟩
  have hz : horizontalPart (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
    map_zero (horizontalProj n)
  refine Prod.ext (funext fun v => ?_) (funext fun c => ?_) <;> simp [hb, hz]

/-- A linear map of the model space fixing the height and acting on the hyperplane by `κ⁻¹ T`. -/
def heightLinear (κ : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight
      (EuclideanSpace.single 0 1 + horizontalLift n (κ⁻¹ • q)) +
    (horizontalLift n).comp ((κ⁻¹ • T).comp (horizontalProj n))

@[simp] theorem heightLinear_apply_zero (κ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin (n + 1))) : heightLinear κ T q U 0 = U 0 := by
  simp [heightLinear]

theorem det_heightLinear (κ : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) :
    (heightLinear κ T q).det = (κ⁻¹ • T).det := by
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let e' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : ∀ (f : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (i j : Fin (n + 1)), LinearMap.toMatrix e e (f : _ →ₗ[ℝ] _) i j =
        f (EuclideanSpace.single j 1) i := fun f i j => by
    rw [LinearMap.toMatrix_apply]; simp [e]
  have he' : ∀ (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (i j : Fin n), LinearMap.toMatrix e' e' (f : _ →ₗ[ℝ] _) i j =
        f (EuclideanSpace.single j 1) i := fun f i j => by
    rw [LinearMap.toMatrix_apply]; simp [e']
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_toMatrix e,
    ← LinearMap.det_toMatrix e', Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · rw [he, heightLinear_apply_zero, Fin.val_zero, pow_zero, one_mul,
      show (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 1 by simp, one_mul]
    congr 1
    ext i j
    have hs : horizontalPart (EuclideanSpace.single (𝕜 := ℝ) j.succ 1) =
        EuclideanSpace.single j 1 := by
      ext l; simp [horizontalPart]
    have h0 : (EuclideanSpace.single (j.succ : Fin (n + 1)) (1 : ℝ)) 0 = 0 := by
      simp [(Fin.succ_ne_zero j).symm]
    rw [Matrix.submatrix_apply, Fin.zero_succAbove, he, he']
    simp only [heightLinear, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, horizontalProj_eq_horizontalPart, hs, h0,
      zero_smul, zero_add, horizontalLift_apply_succ]
  · intro j _ hj
    rw [he, heightLinear_apply_zero, show (EuclideanSpace.single j (1 : ℝ)) 0 = 0 by
      simp [hj.symm], mul_zero, zero_mul]
  · simp

variable (k' m) in
/-- The linear action on relative positions of a change of chart. -/
def relativeLinear (κ : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) : ConfigurationVector n k' m →L[ℝ] ConfigurationVector n k' m :=
  (ContinuousLinearMap.pi fun v : Fin k' =>
      (heightLinear κ T q).comp (ContinuousLinearMap.proj v)).prodMap
    (ContinuousLinearMap.pi fun b : Fin m => (κ⁻¹ • T).comp (ContinuousLinearMap.proj b))

/-- The action on relative positions of a change of chart. -/
def relativeAffine (κ : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) (z : ConfigurationVector n k' m) : ConfigurationVector n k' m :=
  relativeLinear k' m κ T q z +
    (fun _ => -horizontalLift n (κ⁻¹ • q), fun _ => -(κ⁻¹ • q))

theorem pointPosition_relativeAffine (κ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n))
    (a : FacePoint k' m) (z : ConfigurationVector n k' m) :
    pointPosition a (relativeAffine κ T q z) =
      heightLinear κ T q (pointPosition a z) - horizontalLift n (κ⁻¹ • q) := by
  rcases a with v | b
  · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · have h : horizontalPart (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin (n + 1)) 1) = 0 := by
        ext l; simp [horizontalPart, Fin.succ_ne_zero]
      simp [pointPosition, boundaryRelative, heightLinear, h]
    · simp [pointPosition, boundaryRelative, relativeAffine, relativeLinear, sub_eq_add_neg]
  · simp [pointPosition, relativeAffine, relativeLinear, heightLinear, map_add,
      sub_eq_add_neg]

/-- **The determinant of the action on relative positions.** -/
theorem det_relativeLinear (κ : ℝ) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) :
    (relativeLinear k' m κ T q).det = (κ⁻¹ • T).det ^ (k' + m) := by
  rw [relativeLinear, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  have h1 := ContinuousLinearMap.det_pi fun _ : Fin k' => heightLinear κ T q
  have h2 := ContinuousLinearMap.det_pi fun _ : Fin m => κ⁻¹ • T
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1 h2
  rw [pow_add, ← h2, ← det_heightLinear κ T q, ← h1]

end BVBFV
