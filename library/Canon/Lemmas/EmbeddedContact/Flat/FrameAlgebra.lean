/-
Frames of a three-dimensional space and the structures given by them.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Frames of a three-dimensional space

A frame `f` of a three-dimensional space `X` and a vector `v` of `ℝ ^ 3` give the map of `ℝ × X`
that is left multiplication by `v`.  If the frame and `v` are turned by a rotation, then this map
stays the same.  Conversely two frames in which a two-form `η` is the area of the planes orthogonal
to `v`, and which give the same structure, differ by a rotation.

## Main definitions

* `EmbeddedContact.Flat.orthonormalised a b`: the rotation whose last two rows are `a` and `b`, made
  orthonormal.
* `EmbeddedContact.Flat.frameSum f`: the linear combinations of the vectors of a frame.
* `EmbeddedContact.Flat.frameMul f v`: left multiplication by `v`.

## Main results

* `EmbeddedContact.Flat.frameMul_turned`: turned frames give the same structure.
* `EmbeddedContact.Flat.exists_rotation_frame`: frames with the same structure.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

/-- The vector `a`, divided by its length. -/
def unitVec (a : Fin 3 → ℝ) : Fin 3 → ℝ := (√(a ⬝ᵥ a))⁻¹ • a

theorem unitVec_dotProduct_self {a : Fin 3 → ℝ} (ha : a ≠ 0) : unitVec a ⬝ᵥ unitVec a = 1 := by
  have h1 : 0 < a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    fun h => ha (dotProduct_self_eq_zero.1 h.symm)
  rw [unitVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

theorem unitVec_eq_self {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) : unitVec a = a := by
  rw [unitVec, ha, Real.sqrt_one, inv_one, one_smul]

/-- The rotation whose last two rows are `a` and `b` made orthonormal. -/
def orthonormalised (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![unitVec a ⨯₃ unitVec (b - (b ⬝ᵥ unitVec a) • unitVec a), unitVec a,
    unitVec (b - (b ⬝ᵥ unitVec a) • unitVec a)]

/-- It is a rotation if `a` and `b` are independent. -/
theorem orthonormalised_mul_transpose {a b : Fin 3 → ℝ} (ha : a ≠ 0)
    (hb : b - (b ⬝ᵥ unitVec a) • unitVec a ≠ 0) :
    orthonormalised a b * (orthonormalised a b)ᵀ = 1 ∧ (orthonormalised a b).det = 1 := by
  have h1 := unitVec_dotProduct_self ha
  have h2 := unitVec_dotProduct_self hb
  have h3 : unitVec a ⬝ᵥ unitVec (b - (b ⬝ᵥ unitVec a) • unitVec a) = 0 := by
    have h4 : unitVec a ⬝ᵥ (b - (b ⬝ᵥ unitVec a) • unitVec a) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, h1, dotProduct_comm b, smul_eq_mul, mul_one, sub_self]
    rw [unitVec.eq_1 (b - _), dotProduct_smul, h4, smul_zero]
  rw [orthonormalised]
  generalize unitVec (b - (b ⬝ᵥ unitVec a) • unitVec a) = y at h2 h3
  generalize unitVec a = x at h1 h3
  have h4 : (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) = 1 := by
    rw [cross_dot_cross, h1, h2, h3]
    simp
  constructor
  · ext i j
    change (![x ⨯₃ y, x, y] : Fin 3 → Fin 3 → ℝ) i ⬝ᵥ (![x ⨯₃ y, x, y] : Fin 3 → Fin 3 → ℝ) j = _
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, dotProduct_comm y x,
      dotProduct_comm (x ⨯₃ y)]
  · rw [← triple_product_eq_det, h4]

/-- Rotations are given by their last two rows. -/
theorem orthonormalised_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hd : A.det = 1) :
    orthonormalised (A 1) (A 2) = A := by
  have h (i j : Fin 3) : A i ⬝ᵥ A j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [← hA]
    rfl
  have h1 : unitVec (A 1) = A 1 := unitVec_eq_self (by rw [h]; rfl)
  have h2 : A 2 ⬝ᵥ A 1 = 0 := by rw [h]; rfl
  have h3 : unitVec (A 2) = A 2 := unitVec_eq_self (by rw [h]; rfl)
  have h4 := SeibergWitten.row_eq_cross_of_rotation hA hd 0
  rw [orthonormalised, h1, h2, zero_smul, sub_zero, h3]
  ext i
  fin_cases i
  · exact congrFun h4.symm _
  · rfl
  · rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The linear combinations of the vectors `f`. -/
def frameSum (f : Fin 3 → X) : (Fin 3 → ℝ) →L[ℝ] X :=
  ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).smulRight (f k)

theorem frameSum_apply (f : Fin 3 → X) (c : Fin 3 → ℝ) : frameSum f c = ∑ k, c k • f k := by
  simp [frameSum]

theorem contDiff_frameSum : ContDiff ℝ ∞ (frameSum (X := X)) :=
  ContDiff.sum fun k _ => (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) X
    (ContinuousLinearMap.proj k)).contDiff.comp (contDiff_apply ℝ X k)

/-- Left multiplication by the vector with the components `v` in the frame `f`, on the product with
the line. -/
def frameMul (f : Fin 3 → X) (v : Fin 3 → ℝ) : ℝ × X →L[ℝ] ℝ × X :=
  let c : ℝ × X →L[ℝ] Fin 3 → ℝ := (frameSum f).inverse.comp (ContinuousLinearMap.snd ℝ ℝ X)
  (-((dotProductBilin ℝ ℝ v).toContinuousLinearMap.comp c)).prod
    ((frameSum f).comp ((ContinuousLinearMap.fst ℝ ℝ X).smulRight v +
      (crossProduct v).toContinuousLinearMap.comp c))

theorem frameMul_apply {f : Fin 3 → X} (hf : (frameSum f).IsInvertible) (v : Fin 3 → ℝ) (s : ℝ)
    (c : Fin 3 → ℝ) :
    frameMul f v (s, frameSum f c) = (-(v ⬝ᵥ c), frameSum f (s • v + v ⨯₃ c)) := by
  have h1 : (frameSum f).inverse (frameSum f c) = c := hf.inverse_apply_self c
  exact Prod.ext (congrArg (fun c => -(v ⬝ᵥ c)) h1)
    (congrArg (fun c => frameSum f (s • v + v ⨯₃ c)) h1)

/-- The frame turned by the matrix `A`. -/
theorem frameSum_turned (f : Fin 3 → X) (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) :
    frameSum (fun k => frameSum f (A k)) c = frameSum f (Aᵀ *ᵥ c) := by
  simp only [frameSum_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {f : Fin 3 → X} {A : Matrix (Fin 3) (Fin 3) ℝ}

theorem isInvertible_frameSum_turned (hf : (frameSum f).IsInvertible) (hA : A * Aᵀ = 1) :
    (frameSum fun k => frameSum f (A k)).IsInvertible := by
  refine .of_inverse (g := (toLin' A).toContinuousLinearMap.comp (frameSum f).inverse)
    (ContinuousLinearMap.ext fun x => ?_) (ContinuousLinearMap.ext fun c => ?_)
  · refine (frameSum_turned f A _).trans ?_
    change frameSum f (Aᵀ *ᵥ (A *ᵥ (frameSum f).inverse x)) = x
    rw [mulVec_mulVec, mul_eq_one_comm.1 hA, one_mulVec, hf.self_apply_inverse]
  · change A *ᵥ (frameSum f).inverse (frameSum _ c) = c
    rw [frameSum_turned, hf.inverse_apply_self, mulVec_mulVec, hA, one_mulVec]

/-- Turned frames give the same structure. -/
theorem frameMul_turned (hf : (frameSum f).IsInvertible) (hA : A * Aᵀ = 1) (hd : A.det = 1)
    (v : Fin 3 → ℝ) : frameMul (fun k => frameSum f (A k)) (A *ᵥ v) = frameMul f v := by
  have h1 : Aᵀ * A = 1 := mul_eq_one_comm.1 hA
  have h2 (c : Fin 3 → ℝ) : frameSum (fun k => frameSum f (A k)) (A *ᵥ c) = frameSum f c := by
    rw [frameSum_turned, mulVec_mulVec, h1, one_mulVec]
  refine ContinuousLinearMap.ext fun w => ?_
  have h3 : w = (w.1, frameSum f ((frameSum f).inverse w.2)) :=
    Prod.ext rfl (hf.self_apply_inverse w.2).symm
  rw [h3, frameMul_apply hf, ← h2, frameMul_apply (isInvertible_frameSum_turned hf hA),
    SeibergWitten.dotProduct_mulVec_mulVec h1, SeibergWitten.mulVec_cross hA hd, ← mulVec_smul,
    ← mulVec_add, h2]

variable {η : X →L[ℝ] X →L[ℝ] ℝ} {v : Fin 3 → ℝ}

/-- The area form in a turned frame. -/
theorem area_turned (hA : A * Aᵀ = 1) (hd : A.det = 1)
    (h : ∀ a b, η (frameSum f a) (frameSum f b) = v ⬝ᵥ (a ⨯₃ b)) (a b : Fin 3 → ℝ) :
    η (frameSum (fun k => frameSum f (A k)) a) (frameSum (fun k => frameSum f (A k)) b) =
      (A *ᵥ v) ⬝ᵥ (a ⨯₃ b) := by
  rw [frameSum_turned, frameSum_turned, h, SeibergWitten.mulVec_cross
    (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hA) (by rwa [det_transpose]),
    dotProduct_mulVec, vecMul_transpose]

/-- The area form in a frame whose first vector spans its kernel. -/
theorem area_frameSum (hη : ∀ x, η x x = 0) (h0 : η (f 0) = 0) (h1 : η (f 1) (f 2) = 1)
    (a b : Fin 3 → ℝ) :
    η (frameSum f a) (frameSum f b) = Pi.single 0 1 ⬝ᵥ (a ⨯₃ b) := by
  have h2 (x y : X) : η x y = -η y x := by
    have h2 := hη (x + y)
    simp only [map_add, _root_.add_apply, hη] at h2
    linarith
  have h3 (x : X) : η x (f 0) = 0 := by
    rw [h2, h0]
    simp
  have h4 := h2 (f 2) (f 1)
  rw [h1] at h4
  simp [frameSum_apply, Fin.sum_univ_three, h0, h1, h3, h4, hη, cross_apply]
  ring

/-- The frames of the same structure are turned by rotations. -/
theorem exists_rotation_frame {e : Fin 3 → X} (he : (frameSum e).IsInvertible) (hv : v ⬝ᵥ v = 1)
    (hη : ∀ a b, η (frameSum e a) (frameSum e b) = v ⬝ᵥ (a ⨯₃ b)) (h0 : f 0 = frameSum e v)
    (h1 : frameMul e v (0, f 1) = (0, f 2)) (h2 : η (f 1) (f 2) = 1) :
    (frameSum f).IsInvertible ∧ ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A * Aᵀ = 1 ∧ A.det = 1 ∧
      (∀ k, e k = frameSum f (A k)) ∧ v = A *ᵥ Pi.single 0 1 := by
  set c := (frameSum e).inverse (f 1)
  have hc : f 1 = frameSum e c := (he.self_apply_inverse _).symm
  rw [hc, frameMul_apply he, zero_smul, zero_add] at h1
  have h3 : v ⬝ᵥ c = 0 := neg_eq_zero.1 (congrArg Prod.fst h1)
  have h4 : frameSum e (v ⨯₃ c) = f 2 := congrArg Prod.snd h1
  have h5 : c ⬝ᵥ c = 1 := by
    rw [hc, ← h4, hη, cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul,
      dotProduct_smul, h3, hv] at h2
    simpa using h2
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![v, c, v ⨯₃ c]
  have h6 : (v ⨯₃ c) ⬝ᵥ (v ⨯₃ c) = 1 := by
    rw [cross_dot_cross, hv, h5, h3]
    simp
  have hM : M * Mᵀ = 1 := by
    ext i j
    change (![v, c, v ⨯₃ c] : Fin 3 → Fin 3 → ℝ) i ⬝ᵥ (![v, c, v ⨯₃ c] : Fin 3 → Fin 3 → ℝ) j = _
    fin_cases i <;> fin_cases j <;> simp [hv, h3, h5, h6, dotProduct_comm c v,
      dotProduct_comm (v ⨯₃ c)]
  have hd : M.det = 1 := by
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation, h6]
  have hf : f = fun k => frameSum e (M k) := by
    funext k
    fin_cases k
    exacts [h0, hc, h4.symm]
  refine ⟨hf ▸ isInvertible_frameSum_turned he hM, Mᵀ, ?_, ?_, fun k => ?_, ?_⟩
  · rw [transpose_transpose]
    exact mul_eq_one_comm.1 hM
  · rwa [det_transpose]
  · have h7 : Mᵀ *ᵥ Mᵀ k = Pi.single k 1 := by
      ext j
      have h8 : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
      have h7 := congrFun (congrFun h8 j) k
      rw [one_apply] at h7
      rw [Pi.single_apply, ← h7]
      rfl
    rw [hf, frameSum_turned, h7, frameSum_apply]
    simp [Pi.single_apply]
  · ext k
    rw [mulVec_single_one]
    rfl

end EmbeddedContact.Flat
