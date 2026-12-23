/-
Meyer's signature on `SL(2, ℤ)` is a coboundary.
-/
import Canon.Lemmas.LinearAlgebra.MeyerExamples
import Canon.Lemmas.TorusBundle.Rademacher
import Canon.LinearAlgebra.MeyerSignature

/-!
# A function with coboundary three times Meyer's signature

For a matrix `A = (a b; c d)` of `SL(2, ℤ)` let `D A = -Φ A + 3 sign (c (a + d - 2))`, increased by
`3 sign b` where `c = 0` and `a + d = 2`, `Φ` being Rademacher's function.  Then `D A + D B - D (A B)` is three
times Meyer's signature of `A` and `B`.  It is proved for `B = T` by the value at a transvection,
for the conjugate of `T` by `S` by invariance, and for all `B` by the cocycle identity.

## Main results

* `FiniteTypeFoundations.TorusSignature.core_coboundary`: the identity.
-/

open Matrix QuadraticMap LinearMap.BilinForm
open Matrix.SpecialLinearGroup (rademacherPhi)
open scoped MatrixGroups

noncomputable section

namespace FiniteTypeFoundations.TorusSignature

/-- The real vectors of the torus. -/
abbrev Vec : Type := Fin 1 ⊕ Fin 1 → ℝ

/-- An invertible matrix as an automorphism of the vectors. -/
def vecEquiv : GL (Fin 1 ⊕ Fin 1) ℝ →* (Vec ≃ₗ[ℝ] Vec) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin : GL (Fin 1 ⊕ Fin 1) ℝ ≃* _).toMonoidHom

/-- An integral matrix of determinant one read over the two halves. -/
def realMatrix : SL(2, ℤ) →* GL (Fin 1 ⊕ Fin 1) ℝ :=
  MonoidHom.toHomUnits
    { toFun := fun A => ((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).submatrix
        finSumFinEquiv finSumFinEquiv
      map_one' := by simp
      map_mul' := fun A B => by
        rw [Matrix.submatrix_mul_equiv, SpecialLinearGroup.coe_mul]
        exact congrArg (fun M => Matrix.submatrix M _ _) ((Int.castRingHom ℝ).mapMatrix.map_mul _ _) }

/-- The image of a vector. -/
theorem vecEquiv_realMatrix_apply (A : SL(2, ℤ)) (x : Vec) :
    vecEquiv (realMatrix A) x =
      Sum.elim (fun _ => (A 0 0 : ℝ) * x (.inl 0) + A 0 1 * x (.inr 0))
        (fun _ => (A 1 0 : ℝ) * x (.inl 0) + A 1 1 * x (.inr 0)) := by
  show ((realMatrix A : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ x = _
  ext (i | i) <;> rw [Fin.eq_zero i] <;>
    simp [realMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;> rfl

/-- The form of two vectors. -/
theorem form_apply (x y : Vec) : meyerSymplecticForm (Fin 1) x y =
    x (.inl 0) * y (.inr 0) - x (.inr 0) * y (.inl 0) := by
  rw [meyerSymplecticForm, toBilin'_neg_J_apply, Fin.sum_univ_one]

/-- The form is alternating. -/
theorem isAlt_form : (meyerSymplecticForm (Fin 1)).IsAlt := fun x => by
  rw [form_apply]
  ring

/-- The form is nondegenerate. -/
theorem nondegenerate_form : (meyerSymplecticForm (Fin 1)).Nondegenerate :=
  (Matrix.nondegenerate_of_det_ne_zero (by
    rw [det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (isUnit_det_J (Fin 1) ℝ).ne_zero)).toBilin'

/-- A matrix of determinant one keeps the form. -/
theorem form_vecEquiv (A : SL(2, ℤ)) (x y : Vec) :
    meyerSymplecticForm (Fin 1) (vecEquiv (realMatrix A) x) (vecEquiv (realMatrix A) y) =
      meyerSymplecticForm (Fin 1) x y := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have hd' : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  simp only [form_apply, vecEquiv_realMatrix_apply, Sum.elim_inl, Sum.elim_inr]
  linear_combination (x (.inl 0) * y (.inr 0) - x (.inr 0) * y (.inl 0)) * hd'

/-- Meyer's signature of two matrices of determinant one. -/
def signature (A B : SL(2, ℤ)) : ℤ :=
  meyerFormSig (meyerSymplecticForm (Fin 1)) (vecEquiv (realMatrix A)) (vecEquiv (realMatrix B))

/-- A matrix of determinant one is symplectic over the two halves. -/
theorem realMatrix_mem (A : SL(2, ℤ)) :
    (realMatrix A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈ symplecticGroup (Fin 1) ℝ := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have hd' : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  rw [SymplecticGroup.mem_iff]
  ext (i | i) (j | j) <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [realMatrix, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, finSumFinEquiv,
      Fin.addCases] <;> linarith

/-- Meyer's signature of the matrices is the signature of the form of the automorphisms. -/
theorem meyerSignature_realMatrix (A B : SL(2, ℤ))
    (hA : (realMatrix A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈ symplecticGroup (Fin 1) ℝ)
    (hB : (realMatrix B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈ symplecticGroup (Fin 1) ℝ) :
    Matrix.meyerSignature ⟨_, hA⟩ ⟨_, hB⟩ = signature A B := by
  set M := realMatrix A
  set N := realMatrix B
  have hdom : ∀ p, p ∈ meyerDomain M N ↔ p ∈ meyerSpace (vecEquiv M) (vecEquiv N) := fun p => by
    simp only [meyerDomain, meyerSpace, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, mulVecLin_apply,
      LinearMap.sub_apply, LinearMap.id_apply, sub_mulVec, one_mulVec, LinearEquiv.coe_coe]
    rw [show (vecEquiv M).symm p.1 = vecEquiv M⁻¹ p.1 by rw [map_inv]; rfl]
    rfl
  have e : Equivalent (meyerPairing M N).toQuadraticMap
      (meyerForm (meyerSymplecticForm (Fin 1)) (vecEquiv M) (vecEquiv N)).toQuadraticMap :=
    ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ (SetLike.ext hdom)
       map_app' := fun p => by
        change meyerSymplecticForm (Fin 1) _ _ = meyerSymplecticForm (Fin 1) _ _
        simp only [sub_mulVec, one_mulVec, LinearMap.comp_apply, mulVecLin_apply]
        rfl }⟩
  rw [Matrix.meyerSignature, show symplecticToGL (Fin 1) ⟨_, hA⟩ = M from Units.ext rfl,
    show symplecticToGL (Fin 1) ⟨_, hB⟩ = N from Units.ext rfl, signature, meyerFormSig,
    e.sigPos_eq, e.sigNeg_eq]

/-- The function `D`: minus Rademacher's `Φ`, corrected by three times the sign of `c (a + d - 2)`,
with `3 sign b` added at the matrices `(1 b; 0 1)`. -/
def core (A : SL(2, ℤ)) : ℚ :=
  -rademacherPhi A + 3 * ((A 1 0 * (A 0 0 + A 1 1 - 2)).sign : ℚ) +
    3 * if A 1 0 = 0 ∧ A 0 0 + A 1 1 = 2 then ((A 0 1).sign : ℚ) else 0

/-- The value of `D` at the shear. -/
theorem core_T : core ModularGroup.T = 2 := by
  norm_num [core, rademacherPhi, ModularGroup.coe_T]

/-- The value of `D` at the identity. -/
theorem core_one : core 1 = 0 := by
  simp [core, rademacherPhi]

/-- The shear moves the first vector. -/
theorem vecEquiv_T (x : Vec) : vecEquiv (realMatrix ModularGroup.T) x =
    x + ((-1 : ℝ) * meyerSymplecticForm (Fin 1) x ((Sum.elim (fun _ => 1) (fun _ => 0) : Vec))) • (Sum.elim (fun _ => 1) (fun _ => 0) : Vec) := by
  rw [vecEquiv_realMatrix_apply, form_apply]
  ext (i | i) <;> rw [Fin.eq_zero i] <;> simp [ModularGroup.coe_T]

/-- The signature against the shear is zero where a fixed vector pairs with it. -/
theorem signature_T_of_parabolic {A : SL(2, ℤ)} (hc : A 1 0 ≠ 0) (ht : A 0 0 + A 1 1 = 2) :
    signature A ModularGroup.T = 0 := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have hd' : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  have ht' : (A 0 0 : ℝ) + A 1 1 = 2 := by exact_mod_cast ht
  refine meyerFormSig_transvection_eq_zero (s := -1)
    (v := Sum.elim (fun _ => 1) (fun _ => 0)) (k := Sum.elim (fun _ => 1 - (A 1 1 : ℝ))
    (fun _ => (A 1 0 : ℝ))) (form_vecEquiv A) vecEquiv_T (by norm_num) ?_ ?_
  · rw [vecEquiv_realMatrix_apply]
    ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · linear_combination -hd' + ht'
    · ring
  · rw [form_apply]
    simp [hc]

/-- The signature against the shear at the other traces. -/
theorem signature_T_of_ne {A : SL(2, ℤ)} (ht : A 0 0 + A 1 1 ≠ 2) :
    signature A ModularGroup.T =
      ((A 0 0 + A 1 1 - 2) * (A 0 0 + A 1 1 - 2 + A 1 0)).sign := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have hd' : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  have ht' : (A 0 0 : ℝ) + A 1 1 - 2 ≠ 0 := by
    intro h
    exact ht (by exact_mod_cast (by linarith : ((A 0 0 : ℝ) + A 1 1) = 2))
  refine (meyerFormSig_transvection_eq_sign (s := -1) (v := Sum.elim (fun _ => 1) (fun _ => 0))
    (u := Sum.elim (fun _ => 0) (fun _ => -1)) (c := 1)
    (w := Sum.elim (fun _ => (1 - (A 0 0 : ℝ)) / ((A 0 0 : ℝ) + A 1 1 - 2))
      (fun _ => -(A 1 0 : ℝ) / ((A 0 0 : ℝ) + A 1 1 - 2)))
    (form_vecEquiv A) vecEquiv_T (by norm_num) (by simp [form_apply]) one_pos ?_).trans ?_
  · rw [one_smul, vecEquiv_realMatrix_apply]
    ext (i | i) <;> rw [Fin.eq_zero i] <;>
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;>
      field_simp
    · linear_combination hd'
    · ring
  · rw [form_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    set x : ℤ := A 0 0 + A 1 1 - 2 with hx
    have hx0 : (x : ℝ) ≠ 0 := by simpa [hx] using ht'
    rw [show ((A 0 0 : ℝ) + A 1 1 - 2) = (x : ℝ) by simp [hx]]
    rw [show (1 - (A 0 0 : ℝ)) / x * 0 - -(A 1 0 : ℝ) / x * 1 - 1 * -1 =
      ((x * (x + A 1 0) : ℤ) : ℝ) / ((x : ℝ) * x) by push_cast; field_simp; ring]
    rcases lt_trichotomy (x * (x + A 1 0)) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h,
        _root_.sign_neg (div_neg_of_neg_of_pos (by exact_mod_cast h) (mul_self_pos.2 hx0))]
      rfl
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h,
        sign_pos (div_pos (by exact_mod_cast h) (mul_self_pos.2 hx0))]
      rfl

/-- The signature of a power of the shear against the shear. -/
theorem signature_T_of_shear {A : SL(2, ℤ)} (ha : A 0 0 = 1) (hc : A 1 0 = 0) (hd : A 1 1 = 1)
    (hb : A 0 1 ≠ 0) : signature A ModularGroup.T = (A 0 1 * (A 0 1 + 1)).sign := by
  set b := A 0 1
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
  refine (meyerFormSig_transvection_eq_sign (s := -1) (v := Sum.elim (fun _ => 1) (fun _ => 0))
    (u := Sum.elim (fun _ => 0) (fun _ => -1)) (c := (b : ℝ) * b)
    (w := Sum.elim (fun _ => 0) (fun _ => -(b : ℝ))) (form_vecEquiv A) vecEquiv_T (by norm_num)
    (by simp [form_apply]) (mul_self_pos.2 hb') ?_).trans ?_
  · rw [vecEquiv_realMatrix_apply]
    ext (i | i) <;> rw [Fin.eq_zero i] <;> simp [ha, hc, hd, b]
  · rw [form_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [show (0 : ℝ) * 0 - -(b : ℝ) * 1 - (b : ℝ) * b * -1 = ((b * (b + 1) : ℤ) : ℝ) by
      push_cast; ring]
    rcases lt_trichotomy (b * (b + 1)) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, _root_.sign_neg (by exact_mod_cast h)]
      rfl
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h, sign_pos (by exact_mod_cast h)]
      rfl

/-- A sign identity for the step along a row. -/
theorem sign_step {c x : ℤ} (hc : c ≠ 0) (hx : x ≠ 0) :
    1 + (c * x).sign - (c * (x + c)).sign = (x * (x + c)).sign := by
  simp only [Int.sign_mul]
  rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_trichotomy (x + c) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hc, hx, h, Int.sign_zero] <;>
    omega

/-- A sign identity for powers of the shear. -/
theorem sign_shear {b : ℤ} (hb : b ≠ 0) :
    1 + b.sign - (b + 1).sign = (b * (b + 1)).sign := by
  simp only [Int.sign_mul]
  rcases lt_or_gt_of_ne hb with hb | hb <;> rcases lt_trichotomy (b + 1) 0 with h | h | h <;>
    simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hb, h, Int.sign_zero] <;>
    omega

/-- The identity against the shear. -/
theorem core_mul_T (A : SL(2, ℤ)) :
    core A + core ModularGroup.T - core (A * ModularGroup.T) =
      3 * (signature A ModularGroup.T : ℚ) := by
  have hphi : rademacherPhi (A * ModularGroup.T) = rademacherPhi A + 1 := by
    simpa using TorusBundle.rademacherPhi_mul_T_zpow 1 A
  have e : (A * ModularGroup.T) 0 0 = A 0 0 ∧ (A * ModularGroup.T) 0 1 = A 0 0 + A 0 1 ∧
      (A * ModularGroup.T) 1 0 = A 1 0 ∧ (A * ModularGroup.T) 1 1 = A 1 0 + A 1 1 := by
    simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
  rw [core_T, core, core, hphi, e.1, e.2.1, e.2.2.1, e.2.2.2]
  set G : ℤ := (A 1 0 * (A 0 0 + A 1 1 - 2)).sign +
    if A 1 0 = 0 ∧ A 0 0 + A 1 1 = 2 then (A 0 1).sign else 0 with hG
  set G' : ℤ := (A 1 0 * (A 0 0 + (A 1 0 + A 1 1) - 2)).sign +
    if A 1 0 = 0 ∧ A 0 0 + (A 1 0 + A 1 1) = 2 then (A 0 0 + A 0 1).sign else 0 with hG'
  suffices h : 1 + G - G' = signature A ModularGroup.T by
    rw [← h, hG, hG']
    split_ifs <;> push_cast <;> ring
  have hd := A.det_coe
  rw [det_fin_two] at hd
  by_cases ht : A 0 0 + A 1 1 = 2
  · by_cases hc : A 1 0 = 0
    · rw [hc, mul_zero, sub_zero] at hd
      obtain ⟨ha, hd1⟩ | ⟨ha, hd1⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hd
      · simp only [hG, hG', hc, ha, hd1]
        by_cases hb : A 0 1 = 0
        · rw [signature, show A = 1 by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd1]]
          simp [meyerFormSig_one_left]
        · rw [signature_T_of_shear ha hc hd1 hb, ← sign_shear hb, add_comm 1 (A 0 1)]
          simp
      · omega
    · rw [signature_T_of_parabolic hc ht, hG, hG', if_neg (fun h => hc h.1),
        if_neg (fun h => hc h.1), show A 0 0 + (A 1 0 + A 1 1) - 2 = A 1 0 by omega,
        show A 0 0 + A 1 1 - 2 = 0 by omega, Int.sign_mul, Int.sign_mul]
      rcases lt_or_gt_of_ne hc with h | h <;>
        simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  · rw [signature_T_of_ne ht, hG, hG', if_neg (fun h => ht h.2)]
    by_cases hc : A 1 0 = 0
    · have hx : A 0 0 + A 1 1 - 2 ≠ 0 := by omega
      rw [if_neg (by omega), hc]
      simp [Int.sign_eq_one_of_pos (mul_self_pos.2 hx)]
    · rw [if_neg (fun h => hc h.1), ← sign_step hc (show A 0 0 + A 1 1 - 2 ≠ 0 by omega),
        show A 0 0 + (A 1 0 + A 1 1) - 2 = A 0 0 + A 1 1 - 2 + A 1 0 by ring]
      ring

/-- The sign identity behind the invariance under the rotation. -/
theorem sign_rotate {a b c d : ℤ} (hd : a * d - b * c = 1) :
    (a * c).sign + (a * b).sign + (-b * (a + d - 2)).sign +
        (if b = 0 ∧ a + d = 2 then (-c).sign else 0) =
      (c * (a + d - 2)).sign + if c = 0 ∧ a + d = 2 then b.sign else 0 := by
  by_cases hb : b = 0
  · subst hb
    rw [zero_mul, sub_zero] at hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Int.sign_mul, Int.sign_eq_one_of_pos]
  by_cases hc : c = 0
  · subst hc
    rw [mul_zero, sub_zero] at hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Int.sign_mul, Int.sign_eq_one_of_pos, hb]
  rw [if_neg (fun h => hb h.1), if_neg (fun h => hc h.1), add_zero, add_zero]
  rcases lt_trichotomy (b * c) 0 with h | h | h
  · have hs : b.sign + c.sign = 0 := by
      rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h1, h2]
    simp only [Int.sign_mul, Int.sign_neg]
    linear_combination (a.sign - (a + d - 2).sign) * hs
  · exact absurd h (mul_ne_zero hb hc)
  · have had : 1 < a * d := by linarith
    have hsign : a.sign = (a + d - 2).sign := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (show 0 < a * d by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos]
        by_contra h3
        have : a = 1 ∧ d = 1 := by omega
        rw [this.1, this.2] at had
        omega
      · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg]
        omega
    simp only [Int.sign_mul, Int.sign_neg, ← hsign]
    ring

/-- The function is invariant under the rotation. -/
theorem core_conj_S (A : SL(2, ℤ)) :
    core (ModularGroup.S * A * ModularGroup.S⁻¹) = core A := by
  have h1 := TorusBundle.rademacherPhi_S_mul A
  have h2 := TorusBundle.rademacherPhi_S_mul (ModularGroup.S * A)⁻¹
  rw [show ModularGroup.S * (ModularGroup.S * A)⁻¹ =
      (ModularGroup.S * A * ModularGroup.S⁻¹)⁻¹ by group, TorusBundle.rademacherPhi_inv,
    TorusBundle.rademacherPhi_inv] at h2
  have e : (ModularGroup.S * A)⁻¹ 0 0 = A 0 1 ∧ (ModularGroup.S * A)⁻¹ 1 0 = -A 0 0 := by
    simp [mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, SpecialLinearGroup.coe_inv,
      adjugate_fin_two]
  rw [e.1, e.2, mul_neg, Int.sign_neg, mul_comm (A 0 1)] at h2
  push_cast at h2
  have e' : (ModularGroup.S * A * ModularGroup.S⁻¹) 0 0 = A 1 1 ∧
      (ModularGroup.S * A * ModularGroup.S⁻¹) 0 1 = -A 1 0 ∧
      (ModularGroup.S * A * ModularGroup.S⁻¹) 1 0 = -A 0 1 ∧
      (ModularGroup.S * A * ModularGroup.S⁻¹) 1 1 = A 0 0 := by
    simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, ModularGroup.coe_S,
      adjugate_fin_two_of, mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have key := congrArg (fun n : ℤ => (n : ℚ)) (sign_rotate hd)
  simp only [Int.cast_add, apply_ite (fun n : ℤ => (n : ℚ)), Int.cast_zero] at key
  simp only [core, e'.1, e'.2.1, e'.2.2.1, e'.2.2.2, neg_eq_zero,
    add_comm (A 1 1) (A 0 0)]
  linarith [key]

/-- The defect of the identity. -/
def defect (A B : SL(2, ℤ)) : ℚ :=
  core A + core B - core (A * B) - 3 * (signature A B : ℚ)

/-- The defect is a cocycle. -/
theorem defect_cocycle (A B C : SL(2, ℤ)) :
    defect A B + defect (A * B) C = defect A (B * C) + defect B C := by
  have h := meyerFormSig_cocycle isAlt_form nondegenerate_form (form_vecEquiv A)
    (form_vecEquiv B) (form_vecEquiv C)
  rw [← map_mul vecEquiv, ← map_mul realMatrix, ← map_mul vecEquiv, ← map_mul realMatrix] at h
  have h' : (signature A B : ℚ) + signature (A * B) C = signature A (B * C) + signature B C := by
    exact_mod_cast h
  simp only [defect, mul_assoc]
  linarith

/-- The defect vanishes at the identity on the right. -/
theorem defect_one_right (A : SL(2, ℤ)) : defect A 1 = 0 := by
  simp [defect, core_one, signature,
    meyerFormSig_one_right isAlt_form nondegenerate_form (form_vecEquiv A)]

/-- The defect is invariant under the rotation. -/
theorem defect_conj (A B : SL(2, ℤ)) :
    defect (ModularGroup.S * A * ModularGroup.S⁻¹) (ModularGroup.S * B * ModularGroup.S⁻¹) =
      defect A B := by
  have h : signature (ModularGroup.S * A * ModularGroup.S⁻¹)
      (ModularGroup.S * B * ModularGroup.S⁻¹) = signature A B := by
    simp only [signature, map_mul, map_inv]
    exact meyerFormSig_conj (form_vecEquiv A) (form_vecEquiv ModularGroup.S)
  rw [defect, defect, h, core_conj_S, core_conj_S,
    show ModularGroup.S * A * ModularGroup.S⁻¹ * (ModularGroup.S * B * ModularGroup.S⁻¹) =
      ModularGroup.S * (A * B) * ModularGroup.S⁻¹ by group, core_conj_S]

/-- The matrices against which the defect vanishes. -/
def defectFree : Subgroup SL(2, ℤ) where
  carrier := {B | ∀ A, defect A B = 0}
  one_mem' := defect_one_right
  mul_mem' {B C} hB hC A := by
    linarith [defect_cocycle A B C, hB A, hC B, hC (A * B)]
  inv_mem' {B} hB A := by
    have h := defect_cocycle A B⁻¹ B
    rw [inv_mul_cancel, defect_one_right, hB, hB] at h
    linarith

/-- **The coboundary of `D` is three times Meyer's signature.** -/
theorem core_coboundary (A B : SL(2, ℤ)) :
    core A + core B - core (A * B) = 3 * (signature A B : ℚ) := by
  have hT : ModularGroup.T ∈ defectFree := fun A => by
    rw [defect, core_mul_T, sub_self]
  have hL : ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹ ∈ defectFree := fun A => by
    rw [show A = ModularGroup.S * (ModularGroup.S⁻¹ * A * ModularGroup.S) * ModularGroup.S⁻¹ by
      group, defect_conj]
    exact hT _
  have hS : ModularGroup.S ∈ defectFree := by
    have e : ModularGroup.S = (ModularGroup.T *
        (ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹) * ModularGroup.T)⁻¹ := by
      decide +kernel
    rw [e]
    exact inv_mem (mul_mem (mul_mem hT hL) hT)
  have : B ∈ defectFree := (SpecialLinearGroup.SL2Z_generators ▸
    Subgroup.closure_le _ |>.2 (Set.insert_subset_iff.2 ⟨hS, Set.singleton_subset_iff.2 hT⟩))
      (Subgroup.mem_top B)
  have h := this A
  rw [defect] at h
  linarith

end FiniteTypeFoundations.TorusSignature

end
