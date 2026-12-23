import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.DoubleCosetAdjoint
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeFormula

/-!
# Adjoints of the Hecke operators of weight two

For the Petersson product on `S₂(Γ₀(N))` the operator `w_N` is self-adjoint, and the adjoint of `Tₙ`
is `w_N Tₙ w_N`, also if `n` is not prime to `N`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.atkinLehner_mul_self`
* `ComplementaryLemmas.WeightTwoPeriods.peterssonProduct_atkinLehner`
* `ComplementaryLemmas.WeightTwoPeriods.peterssonProduct_gamma0Hecke`
-/

open CongruenceSubgroup ComplementaryLemmas.HeckeMatrices
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.WeightTwoPeriods

variable (N : ℕ) [NeZero N]

/-- The matrix `w_N` over the real numbers. -/
abbrev frickeMatrix : GL (Fin 2) ℝ :=
  (ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩).map (Rat.castHom ℝ)

/-- The operator `w_N : f ↦ f ∣[2] w_N` on cusp forms. -/
abbrev atkinLehner : Module.End ℂ (CuspForm (Gamma0 N) 2) :=
  CuspForm.traceTranslate N N (ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩)
    (det_atkinLehnerMatrix_pos ⟨N, NeZero.pos N⟩)

/-- The operator `w_N` on functions. -/
theorem coe_atkinLehner (f : CuspForm (Gamma0 N) 2) :
    ⇑(atkinLehner N f) = ⇑f ∣[(2 : ℤ)] frickeMatrix N :=
  coe_traceTranslate _ exists_atkinLehnerMatrix_mul f

variable {N}

/-- A matrix whose product with another one is a scalar. -/
theorem val_inv_eq {A : GL (Fin 2) ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ} {k : ℝ} (hk : k ≠ 0)
    (h : A.val * X = k • 1) : A⁻¹.val = k⁻¹ • X := by
  rw [← Units.mul_right_inj A, Units.mul_inv, mul_smul_comm, h, smul_smul, inv_mul_cancel₀ hk,
    one_smul]

variable (N) in
/-- The entries of `w_N`. -/
theorem val_frickeMatrix : (frickeMatrix N).val = !![0, -1; (N : ℝ), 0] :=
  map_atkinLehnerMatrix ⟨N, NeZero.pos N⟩

variable (N) in
/-- The square of `w_N` is a scalar. -/
theorem frickeMatrix_mul_self : (frickeMatrix N).val * (frickeMatrix N).val = (-N : ℝ) • 1 := by
  rw [val_frickeMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable (N) in
/-- The operator `w_N` on cusp forms of weight two is an involution. -/
theorem atkinLehner_mul_self : atkinLehner N * atkinLehner N = 1 := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [Module.End.mul_apply, coe_atkinLehner, coe_atkinLehner, ← SlashAction.slash_mul,
    slash_eq_of_smul (B := 1) (frickeMatrix_mul_self N), SlashAction.slash_one,
    Module.End.one_apply]

omit [NeZero N] in
/-- The integral matrices in the group of real matrices given by `Γ₀(N)`. -/
theorem mem_integralPart {γ : SL(2, ℤ)} :
    γ ∈ integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ↔ γ ∈ Gamma0 N :=
  Subgroup.mem_map_iff_mem mapGL_injective

/-- Conjugation by `w_N` on `Γ₀(N)`. -/
def frickeConj (γ : integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
  ⟨(exists_atkinLehnerMatrix_mul ⟨γ, mem_integralPart.1 γ.2⟩).choose,
    mem_integralPart.2 (SetLike.coe_mem _)⟩

/-- The defining property of the conjugation. -/
theorem frickeMatrix_mul (γ : integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :
    frickeMatrix N * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (frickeConj γ : SL(2, ℤ)) * frickeMatrix N :=
  (exists_atkinLehnerMatrix_mul ⟨(γ : SL(2, ℤ)), mem_integralPart.1 γ.2⟩).choose_spec

/-- The conjugation is an involution. -/
theorem involutive_frickeConj : Function.Involutive (frickeConj (N := N)) := fun γ ↦ by
  refine Subtype.ext (mapGL_injective (S := ℝ) (Units.ext ?_))
  have hN : (-N : ℝ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  have h : frickeMatrix N * frickeMatrix N * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (frickeConj (frickeConj γ) : SL(2, ℤ)) * (frickeMatrix N * frickeMatrix N) := by
    rw [mul_assoc, frickeMatrix_mul, ← mul_assoc, frickeMatrix_mul, mul_assoc]
  have h1 := congrArg Units.val h
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, frickeMatrix_mul_self,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h1
  exact (smul_right_injective _ hN h1).symm

/-- **The operator `w_N` is self-adjoint** for the Petersson product. -/
theorem peterssonProduct_atkinLehner (f g : CuspForm (Gamma0 N) 2) :
    CuspForm.peterssonProduct (Gamma0 N) 2 (atkinLehner N f) g =
      CuspForm.peterssonProduct (Gamma0 N) 2 f (atkinLehner N g) := by
  have hN : (-N : ℝ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hw : 0 < (frickeMatrix N).det.val := det_atkinLehnerMatrix_pos _
  refine peterssonProduct_eq_of_equiv (X := Unit) (Y := Unit) (B := fun _ ↦ frickeMatrix N)
    (C := fun _ ↦ frickeMatrix N) (fun _ ↦ hw) (fun _ ↦ hw)
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.inv _).trans involutive_frickeConj.toPerm))
    (fun p ↦ ⟨(-N : ℝ)⁻¹, val_inv_eq hN ?_⟩) ?_ ?_
  · have h := congrArg Units.val (frickeMatrix_mul p.2⁻¹)
    rw [Units.val_mul, Units.val_mul] at h
    change _ * (mapGL ℝ (frickeConj p.2⁻¹ : SL(2, ℤ)) * frickeMatrix N).val = _
    rw [Units.val_mul, Units.val_mul, ← h, mul_assoc, ← mul_assoc (frickeMatrix N).val,
      frickeMatrix_mul_self, smul_mul_assoc, one_mul, mul_smul_comm, ← Units.val_mul, ← map_mul,
      Subgroup.coe_inv, mul_inv_cancel, map_one, Units.val_one]
  · rw [Fintype.sum_unique, coe_atkinLehner]
  · rw [Fintype.sum_unique, coe_atkinLehner]

variable {n : ℕ}

omit [NeZero N] in
/-- The product of an element of `Γ₀(N)` and a matrix `(a b; 0 d)` is a matrix of `Tₙ`. -/
theorem coe_mul_upper_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {x : (_ : ℕ × ℕ) × ℕ}
    (hx : x ∈ heckeIndex N n) : (γ : Matrix (Fin 2) (Fin 2) ℤ) * upper x ∈ heckeSet N n := by
  rw [← one_mul n]
  exact mul_mem_heckeSet (coe_mem_heckeSet hγ) (upper_mem_heckeSet hx)

omit [NeZero N] in
/-- The matrices of `Tₙ` are uniquely the products of an element of `Γ₀(N)` and a matrix
`(a b; 0 d)`. -/
theorem bijective_mul_upper (hn : n ≠ 0) : Function.Bijective
    (fun p : heckeIndex N n × integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ↦
      (⟨_, coe_mul_upper_mem (mem_integralPart.1 p.2.2) p.1.2⟩ : heckeSet N n)) := by
  refine ⟨fun ⟨x, γ⟩ ⟨y, δ⟩ h ↦ ?_, fun M ↦ ?_⟩
  · have h : ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * upper x =
        ((δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * upper y := congrArg Subtype.val h
    obtain rfl : x = y := Subtype.ext <| upper_unique (γ := (δ : SL(2, ℤ))⁻¹ * γ) x.2 y.2 <| by
      rw [coe_mul, mul_assoc, h, ← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]
    have h1 := congrArg (· * (upper (x : (_ : ℕ × ℕ) × ℕ)).adjugate) h
    have h2 : (upper (x : (_ : ℕ × ℕ) × ℕ)).det = n := (upper_mem_heckeSet x.2).1
    simp only [mul_assoc, Matrix.mul_adjugate, h2, mul_smul_comm, mul_one] at h1
    exact Prod.ext rfl (Subtype.ext (Subtype.ext
      (smul_right_injective _ (Nat.cast_ne_zero.2 hn) h1)))
  · obtain ⟨γ, hγ, x, hx, h⟩ := exists_eq_mul_upper hn M.2
    exact ⟨(⟨x, hx⟩, ⟨γ, mem_integralPart.2 hγ⟩), Subtype.ext h.symm⟩

/-- The involution `(a b; Nc d) ↦ (a c; Nb d)`. -/
def sharp (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M 0 0, M 1 0 / N; N * M 0 1, M 1 1]

/-- It maps matrices of `Tₙ` to matrices of `Tₙ`. -/
theorem sharp_mem {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M ∈ heckeSet N n) :
    sharp N M ∈ heckeSet N n := by
  obtain ⟨hM, ⟨c, hc⟩, h⟩ := h
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [Matrix.det_fin_two, hc] at hM
  refine ⟨?_, by simp [sharp], by simpa [sharp] using h⟩
  rw [sharp, Matrix.det_fin_two_of, hc, Int.mul_ediv_cancel_left _ hN, ← hM]
  ring

/-- It is an involution. -/
theorem involutive_sharp :
    Function.Involutive fun M : heckeSet N n ↦ (⟨_, sharp_mem M.2⟩ : heckeSet N n) := fun M ↦ by
  obtain ⟨M, hM, ⟨c, hc⟩, h⟩ := M
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharp, hc, Int.mul_ediv_cancel_left _ hN]

/-- Conjugation by `w_N` carries the involution to the adjugate. -/
theorem mul_frickeMatrix_mul_sharp {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M ∈ heckeSet N n) :
    (Int.castRingHom ℝ).mapMatrix M * ((frickeMatrix N).val *
      (Int.castRingHom ℝ).mapMatrix (sharp N M) * (frickeMatrix N).val) = (-N * n : ℝ) • 1 := by
  obtain ⟨hM, ⟨c, hc⟩, h⟩ := h
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hn : (n : ℝ) = M 0 0 * M 1 1 - M 0 1 * (N * c) := by
    rw [Matrix.det_fin_two, hc] at hM
    exact_mod_cast hM.symm
  have h1 : (Int.castRingHom ℝ).mapMatrix M = !![(M 0 0 : ℝ), M 0 1; N * c, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc]
  have h2 : (Int.castRingHom ℝ).mapMatrix (sharp N M) = !![(M 0 0 : ℝ), c; N * M 0 1, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sharp, hc, Int.mul_ediv_cancel_left _ hN]
  rw [val_frickeMatrix, hn, h1, h2, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The matrix `(a b; 0 d)` over the real numbers. -/
def upperMatrix (x : heckeIndex N n) : GL (Fin 2) ℝ :=
  ModularForm.heckeMatrix x.1.1.1 x.1.1.2 x.1.2

omit [NeZero N] in
/-- Its entries. -/
theorem val_upperMatrix (x : heckeIndex N n) :
    (upperMatrix x).val = (Int.castRingHom ℝ).mapMatrix (upper x) :=
  val_heckeMatrix (by
    obtain ⟨⟨h, hn⟩, -⟩ := mem_heckeIndex.1 x.2
    rwa [h]) _

/-- The inverses of the cosets `Γ₀(N) (a b; 0 d)` are the cosets `Γ₀(N) w_N (a b; 0 d) w_N`, up to
scalars. -/
theorem exists_equiv_inv_eq (N n : ℕ) [NeZero N] :
    ∃ e : heckeIndex N n × integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≃
        heckeIndex N n × integralPart (Gamma0 N : Subgroup (GL (Fin 2) ℝ)),
      ∀ p, ∃ c : ℝ, ((mapGL ℝ (p.2 : SL(2, ℤ)) * upperMatrix p.1)⁻¹).val =
        c • (mapGL ℝ ((e p).2 : SL(2, ℤ)) *
          (frickeMatrix N * upperMatrix (e p).1 * frickeMatrix N)).val := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (heckeIndex N 0) := ⟨fun x ↦ (mem_heckeIndex.1 x.2).1.2 rfl⟩
    exact ⟨Equiv.refl _, fun p ↦ isEmptyElim p.1⟩
  let D := Equiv.ofBijective _ (bijective_mul_upper (N := N) hn)
  have hD (p) : (mapGL ℝ (p.2 : SL(2, ℤ)) * upperMatrix p.1).val =
      (Int.castRingHom ℝ).mapMatrix (D p : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Units.val_mul, val_upperMatrix]
    exact (map_mul _ _ _).symm
  refine ⟨D.trans (involutive_sharp.toPerm.trans (D.symm.trans
    (Equiv.prodCongr (Equiv.refl _) involutive_frickeConj.toPerm))), fun p ↦
      ⟨_, val_inv_eq (k := -N * n) ?_ ?_⟩⟩
  · exact mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne N))) (Nat.cast_ne_zero.2 hn)
  · obtain ⟨q, hq⟩ : ∃ q, q = D.symm ⟨_, sharp_mem (D p).2⟩ := ⟨_, rfl⟩
    change _ * (mapGL ℝ (frickeConj (D.symm ⟨_, sharp_mem (D p).2⟩).2 : SL(2, ℤ)) *
      (frickeMatrix N * upperMatrix (D.symm ⟨_, sharp_mem (D p).2⟩).1 * frickeMatrix N)).val = _
    rw [← hq, ← mul_assoc, ← mul_assoc, ← frickeMatrix_mul, mul_assoc (frickeMatrix N), hD,
      Units.val_mul, Units.val_mul, hD, hq, D.apply_symm_apply]
    exact mul_frickeMatrix_mul_sharp (D p).2

/-- **The adjoint of a Hecke operator** for the Petersson product. -/
theorem peterssonProduct_gamma0Hecke (n : ℕ) (f g : CuspForm (Gamma0 N) 2) :
    CuspForm.peterssonProduct (Gamma0 N) 2 (CuspForm.gamma0Hecke N n f) g =
      CuspForm.peterssonProduct (Gamma0 N) 2 f
        (atkinLehner N (CuspForm.gamma0Hecke N n (atkinLehner N g))) := by
  have hw : 0 < (frickeMatrix N).det.val := det_atkinLehnerMatrix_pos _
  have hU (x : heckeIndex N n) : 0 < (upperMatrix x).det.val := by
    have h := (upper_mem_heckeSet x.2).1
    rw [Matrix.GeneralLinearGroup.val_det_apply, val_upperMatrix, ← RingHom.map_det, h, map_natCast]
    exact_mod_cast Nat.pos_of_ne_zero (mem_heckeIndex.1 x.2).1.2
  obtain ⟨e, he⟩ := exists_equiv_inv_eq N n
  refine peterssonProduct_eq_of_equiv
    (C := fun y ↦ frickeMatrix N * upperMatrix y * frickeMatrix N) hU (fun y ↦ ?_) e he ?_ ?_
  · rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    exact mul_pos (mul_pos hw (hU y)) hw
  · rw [coe_gamma0Hecke_eq_sum, ← Finset.sum_coe_sort]
    rfl
  · rw [coe_atkinLehner, coe_gamma0Hecke_eq_sum, ← Finset.sum_coe_sort, SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [coe_atkinLehner, ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← mul_assoc]
    rfl

end ComplementaryLemmas.WeightTwoPeriods
