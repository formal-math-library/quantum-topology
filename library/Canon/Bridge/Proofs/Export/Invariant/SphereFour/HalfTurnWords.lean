/-
Words in the two half turns of the plane with three marked points.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HalfTurnClass
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Integral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Field.ZMod

/-!
# Words in the half turns

The two half turns of the plane with the three marked points generate its mapping classes. A word
in them has an integral matrix, and modulo two this matrix records the permutation of the three
points, read as the three non-zero vectors of the plane over two elements.

## Main results

* `Export.SphereFour.exists_turnClass_eq`: every class is that of a word;
* `Export.SphereFour.apply_eq_self_of_scalar`: a word with scalar matrix fixes the three points;
* `Export.SphereFour.eq_one_of_scalar_squareWord`: a twist word with scalar matrix is trivial.
-/

noncomputable section

open Canon Canon.FourPuncturedSphere Matrix
open scoped Manifold ContDiff MatrixGroups

namespace Export.SphereFour

/-- A half turn as a marked diffeomorphism of the oriented plane, `false` for the left one. -/
def turn (b : Bool) :
    markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ) :=
  halfTurn _ (isTurnCentre_twistCentre b)

/-- The diffeomorphism of a word in the half turns. -/
def turnDiffeo : FreeGroup Bool →*
    markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ) :=
  FreeGroup.lift turn

/-- The mapping class of a word in the half turns. -/
def turnClass : FreeGroup Bool →*
    MappingClassGroup Canon.Manifold.planeOrientation (points : Set ℂ) :=
  (MappingClassGroup.mk _ _).comp turnDiffeo

/-- The integral matrix of a word in the half turns. -/
def turnMatrix : FreeGroup Bool →* SL(2, ℤ) :=
  FreeGroup.lift fun b =>
    cond b ⟨!![1, 1; 0, 1], by decide⟩ ⟨!![1, 0; -1, 1], by decide⟩

/-- The word in the half turns of a word in the twists: every letter is doubled. -/
def squareWord : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun b => FreeGroup.of b ^ 2

/-- The matrix of the left half turn is a lower shear. -/
@[simp] theorem coe_turnMatrix_of_false :
    (turnMatrix (FreeGroup.of false) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  rw [turnMatrix, FreeGroup.lift_apply_of]
  rfl

/-- The matrix of the right half turn is an upper shear. -/
@[simp] theorem coe_turnMatrix_of_true :
    (turnMatrix (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  rw [turnMatrix, FreeGroup.lift_apply_of]
  rfl

/-- The doubled word has the class of the twist word. -/
theorem turnClass_squareWord (w : FreeGroup Bool) :
    turnClass (squareWord w) = twistHom Canon.Manifold.planeOrientation w := by
  refine DFunLike.congr_fun (f := turnClass.comp squareWord) (FreeGroup.ext_hom _ _ fun b => ?_) w
  rw [twistHom_eq_halfTurn_sq]
  simp [turnClass, squareWord, turnDiffeo, turn]

/-- The left half turn exchanges `-1` and `0`, the right one `0` and `1`. -/
theorem turn_apply (b : Bool) :
    (turn b : ℂ ≃ₜ ℂ) 0 = cond b 1 (-1) ∧ (turn b : ℂ ≃ₜ ℂ) (cond b 1 (-1)) = 0 ∧
      (turn b : ℂ ≃ₜ ℂ) (cond b (-1) 1) = cond b (-1) 1 := by
  have key : ∀ side, (turn b : ℂ ≃ₜ ℂ) (pairPoint (twistCentre b) side) =
      pairPoint (twistCentre b) (!side) := turnPath_half_pairPoint _
  have h0 := key false
  have h1 := key true
  have h2 : (turn b : ℂ ≃ₜ ℂ) (cond b (-1) 1) = cond b (-1) 1 :=
    turnPath_of_one_le (by cases b <;> norm_num [twistCentre]) _
  refine ⟨?_, ?_, h2⟩ <;> cases b <;> norm_num [pairPoint, twistCentre] at h0 h1 ⊢
  all_goals assumption

/-- The three points as the non-zero vectors over the field of two elements. -/
def pointVector (q : ℂ) : Fin 2 → ZMod 2 :=
  if q = -1 then ![1, 0] else if q = 1 then ![0, 1] else ![1, 1]

/-- The three points have different vectors. -/
theorem pointVector_injOn : Set.InjOn pointVector (points : Set ℂ) := by
  intro p hp q hq h
  simp only [points, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
    | rfl
    | (exfalso; norm_num [pointVector] at h)

/-- The matrix of a word, modulo two. -/
def matrixModTwo (u : FreeGroup Bool) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2))

/-- The reduction of the matrices modulo two is multiplicative. -/
theorem matrixModTwo_mul (u v : FreeGroup Bool) :
    matrixModTwo (u * v) = matrixModTwo u * matrixModTwo v := by
  rw [matrixModTwo, map_mul, SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul

/-- Modulo two the matrix of a word moves the vectors as the word moves the three points. -/
theorem pointVector_turnDiffeo (u : FreeGroup Bool) :
    ∀ q ∈ points, (turnDiffeo u : ℂ ≃ₜ ℂ) q ∈ points ∧
      pointVector ((turnDiffeo u : ℂ ≃ₜ ℂ) q) = matrixModTwo u *ᵥ pointVector q := by
  induction u using FreeGroup.induction_on with
  | C1 => exact fun q hq => ⟨by simpa using hq, by simp [matrixModTwo]⟩
  | of b =>
    intro q hq
    have ht : turnDiffeo (FreeGroup.of b) = turn b := FreeGroup.lift_apply_of
    obtain ⟨h0, h1, h2⟩ := turn_apply b
    rw [ht]
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    cases b <;> simp only [cond_false, cond_true] at h0 h1 h2 <;>
      rcases hq with rfl | rfl | rfl <;>
      simp only [h0, h1, h2] <;>
      refine ⟨by simp, ?_⟩ <;>
      norm_num [pointVector, matrixModTwo] <;> decide
  | inv_of b hb =>
    intro q hq
    have ht : turnDiffeo (FreeGroup.of b) = turn b := FreeGroup.lift_apply_of
    rw [ht] at hb
    obtain ⟨h0, h1, h2⟩ := turn_apply b
    have hinv : (turn b : ℂ ≃ₜ ℂ) ((turn b : ℂ ≃ₜ ℂ) q) = q := by
      simp only [points, Finset.mem_insert, Finset.mem_singleton] at hq
      cases b <;> simp only [cond_false, cond_true] at h0 h1 h2 <;>
        rcases hq with rfl | rfl | rfl <;> simp [h0, h1, h2]
    have hs : (turnDiffeo (FreeGroup.of b)⁻¹ : ℂ ≃ₜ ℂ) q = (turn b : ℂ ≃ₜ ℂ) q := by
      rw [map_inv, ht]
      exact ((turn b : ℂ ≃ₜ ℂ).symm_apply_eq).2 hinv.symm
    have hm : matrixModTwo (FreeGroup.of b)⁻¹ = matrixModTwo (FreeGroup.of b) := by
      cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixModTwo, map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two])
    rw [hs, hm]
    exact hb q hq
  | mul x y hx hy =>
    intro q hq
    obtain ⟨hy1, hy2⟩ := hy q hq
    obtain ⟨hx1, hx2⟩ := hx _ hy1
    rw [map_mul]
    refine ⟨hx1, ?_⟩
    rw [matrixModTwo_mul, ← mulVec_mulVec, ← hy2]
    exact hx2

/-- A matrix of determinant one that is scalar: it is the identity or its negative. -/
def IsScalar (M : SL(2, ℤ)) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
    (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1

/-- A scalar matrix of determinant one is `ε • 1` with `ε = ±1`. -/
theorem IsScalar.exists_eq {M : SL(2, ℤ)} (h : IsScalar M) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (M : Matrix (Fin 2) (Fin 2) ℤ) = ε • 1 := by
  obtain ⟨h01, h10, hd⟩ := h
  have hdet := M.det_coe
  rw [det_fin_two, h01, h10, ← hd, mul_zero, sub_zero] at hdet
  refine ⟨_, Int.eq_one_or_neg_one_of_mul_eq_one hdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]

/-- A word with scalar matrix fixes the three points. -/
theorem apply_eq_self_of_scalar {u : FreeGroup Bool} (h : IsScalar (turnMatrix u)) {q : ℂ}
    (hq : q ∈ points) : (turnDiffeo u : ℂ ≃ₜ ℂ) q = q := by
  obtain ⟨ε, hε, he⟩ := h.exists_eq
  obtain ⟨h1, h2⟩ := pointVector_turnDiffeo u q hq
  refine pointVector_injOn h1 hq (h2.trans ?_)
  have hone : matrixModTwo u = 1 := by
    rw [matrixModTwo, he]
    rcases hε with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [ZMod.neg_eq_self_mod_two]
  rw [hone, one_mulVec]

/-- The change of basis from the monodromy at `-1` to the matrices of doubled words. -/
theorem turnMatrix_squareWord_mul (w : FreeGroup Bool) :
    (turnMatrix (squareWord w) : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -2, 0] =
      !![0, 1; -2, 0] * (TwistMonodromy.integral w : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of b =>
    cases b <;> simp [squareWord, sq, TwistMonodromy.integral,
      TwistMonodromy.coe_horizontal_neg_one, TwistMonodromy.coe_vertical_neg_one]
  | inv_of b _ =>
    cases b <;> simp [squareWord, sq, TwistMonodromy.integral,
      TwistMonodromy.horizontal, TwistMonodromy.vertical, Units.inv_mk,
      SpecialLinearGroup.coe_inv, adjugate_fin_two]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, SpecialLinearGroup.coe_mul, Units.val_mul, mul_assoc, hy,
      ← mul_assoc, hx, mul_assoc]

/-- A twist word whose doubled word has a scalar matrix is trivial. -/
theorem eq_one_of_scalar_squareWord {w : FreeGroup Bool}
    (h : IsScalar (turnMatrix (squareWord w))) : w = 1 := by
  obtain ⟨ε, hε, he⟩ := h.exists_eq
  have hJ := turnMatrix_squareWord_mul w
  rw [he, smul_mul_assoc, one_mul] at hJ
  set N := (TwistMonodromy.integral w : Matrix (Fin 2) (Fin 2) ℤ) with hN
  obtain ⟨-, -, hmod, -⟩ := TwistMonodromy.integral_mod_four w
  have e00 := congrFun (congrFun hJ 0) 0
  have e01 := congrFun (congrFun hJ 0) 1
  have e10 := congrFun (congrFun hJ 1) 0
  have e11 := congrFun (congrFun hJ 1) 1
  simp [mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [← hN] at hmod
  have hε1 : ε = 1 := by
    rcases hε with rfl | rfl
    · rfl
    · omega
  subst hε1
  refine TwistMonodromy.integral_injective (Units.ext ?_)
  rw [map_one, Units.val_one, ← hN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Some word in the half turns carries two given different points among the three to `1` and
`-1`. -/
theorem exists_turnDiffeo_apply {a b : ℂ} (ha : a ∈ points) (hb : b ∈ points) (hab : a ≠ b) :
    ∃ v : FreeGroup Bool, (turnDiffeo v : ℂ ≃ₜ ℂ) a = 1 ∧ (turnDiffeo v : ℂ ≃ₜ ℂ) b = -1 := by
  obtain ⟨hL0, hLm, hL1⟩ := turn_apply false
  obtain ⟨hR0, hR1, hRm⟩ := turn_apply true
  simp only [cond_false, cond_true] at hL0 hLm hL1 hR0 hR1 hRm
  have of_eq : ∀ b, turnDiffeo (FreeGroup.of b) = turn b := fun _ => FreeGroup.lift_apply_of
  have hmul : ∀ (x y : FreeGroup Bool) (z : ℂ), (turnDiffeo (x * y) : ℂ ≃ₜ ℂ) z =
      (turnDiffeo x : ℂ ≃ₜ ℂ) ((turnDiffeo y : ℂ ≃ₜ ℂ) z) := fun x y z => by rw [map_mul]; rfl
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at ha hb
  -- first carry `a` to `1`
  obtain ⟨v, hv⟩ : ∃ v : FreeGroup Bool, (turnDiffeo v : ℂ ≃ₜ ℂ) a = 1 := by
    rcases ha with rfl | rfl | rfl
    · exact ⟨.of true * .of false, by rw [hmul, of_eq, of_eq, hLm, hR0]⟩
    · exact ⟨.of true, by rw [of_eq, hR0]⟩
    · exact ⟨1, by simp⟩
  have hvb := (pointVector_turnDiffeo v b (by simpa [points] using hb)).1
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hvb
  rcases hvb with h | h | h
  · exact ⟨v, hv, h⟩
  · exact ⟨.of false * v, by rw [hmul, of_eq, hv, hL1],
      by rw [hmul, of_eq]; exact (congrArg _ h).trans hL0⟩
  · exact absurd ((turnDiffeo v : ℂ ≃ₜ ℂ).injective (hv.trans h.symm)) hab

/-- Every marked diffeomorphism of the plane has the class of a word in the half turns. -/
theorem exists_turnClass_eq
    (g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)) :
    ∃ u : FreeGroup Bool, turnClass u = MappingClassGroup.mk _ _ g := by
  have hmem : ∀ (f : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)),
      ∀ q ∈ points, (f : ℂ ≃ₜ ℂ) q ∈ points := fun f q hq => by
    exact Finset.mem_coe.1 (f.2.2.2.subset (Set.mem_image_of_mem _ (Finset.mem_coe.2 hq)))
  obtain ⟨v', hv'1, hv'm⟩ := exists_turnDiffeo_apply (hmem g 1 (by simp [points]))
    (hmem g (-1) (by simp [points])) fun h => by
      have := (g : ℂ ≃ₜ ℂ).injective h
      norm_num at this
  have hv1 : (turnDiffeo v' * g : markedDiffeomorphismGroup _ _).1 1 = 1 := hv'1
  have hvm : (turnDiffeo v' * g : markedDiffeomorphismGroup _ _).1 (-1) = -1 := hv'm
  have h0 : (turnDiffeo v' * g : markedDiffeomorphismGroup _ _).1 0 = 0 := by
    have h := hmem (turnDiffeo v' * g) 0 (by simp [points])
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · have := (turnDiffeo v' * g : markedDiffeomorphismGroup _ _).1.injective (h.trans hvm.symm)
      norm_num at this
    · exact h
    · have := (turnDiffeo v' * g : markedDiffeomorphismGroup _ _).1.injective (h.trans hv1.symm)
      norm_num at this
  obtain ⟨w, hw⟩ := exists_mk_eq_twistHom _ h0 hvm hv1
  refine ⟨v'⁻¹ * squareWord w, ?_⟩
  rw [map_mul, map_inv, turnClass_squareWord, hw, map_mul]
  exact inv_mul_cancel_left (turnClass v') _

end Export.SphereFour

end
