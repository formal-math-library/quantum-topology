/-
A pairing with the values of a Seifert matrix is the Blanchfield form of that matrix.
-/
import Canon.LinearAlgebra.Matrix.SeifertForm
import Canon.Lemmas.Alexander.Blanchfield.GeneratorsPairing
import Canon.Lemmas.Alexander.Blanchfield.KnotPairing
import Canon.Lemmas.LinearAlgebra.SkewCongruence
import Canon.Lemmas.SEquivalence.Module

/-!
# Isometries with the module of a Seifert matrix

Let `det (S - Sᵀ) = ± 1` and let a module `H` be presented by `T S - Sᵀ`.  A pairing on `H` that is
linear in the first and conjugate-linear in the second variable, and takes the values
`(1 - T) (T S - Sᵀ)⁻¹` on elements with the relations of this matrix, is the form of `S`,
carried by an isomorphism with the module of `S`.  The same then holds of every matrix `Pᵀ S P`
with `P` unimodular.

* `Matrix.det_map_C_sub_T_smul_transpose_ne_zero`: `det (V - T Vᵀ) ≠ 0`.
* `Matrix.blanchfieldValue_congr`: the form only depends on classes.
* `Matrix.blanchfieldValue_eq_dotProduct`: the form with the matrix `(1 - T) (T V - Vᵀ)⁻¹`.
* `Matrix.exists_linearEquiv_seifertModule_congr`: congruent matrices.
* `Alexander.exists_seifertModule_equiv_of_pairing_values`: the isometry.
* `Alexander.exists_seifertModule_equiv_congr_of_pairing_values`: for a congruent matrix.
-/

open LaurentPolynomial

namespace Matrix

variable {n : ℕ}

/-- The matrix of the form over the rational functions, in the two spellings. -/
theorem map_C_sub_T_smul_eq_seifertForm (V : Matrix (Fin n) (Fin n) ℤ) :
    (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) = seifertForm (FractionRing ℤ[T;T⁻¹]) V := by
  rw [seifertForm_eq, Matrix.map_sub _ (map_sub _), map_smul_of_mul (map_mul _)]

/-- `det (V - T Vᵀ)` is not zero when `det (V - Vᵀ)` is a unit. -/
theorem det_map_C_sub_T_smul_transpose_ne_zero (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : IsUnit (V - V.transpose).det) :
    (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).det ≠ 0 := fun h => by
  have h1 := (isUnit_det_seifertForm (FractionRing ℤ[T;T⁻¹]) hV).ne_zero
  rw [← map_C_sub_T_smul_eq_seifertForm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
    map_zero] at h1
  exact h1 rfl

/-- Equality of values is a congruence of the forms modulo the Laurent polynomials. -/
theorem blanchfieldValue_eq_iff {m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (W : Matrix (Fin m) (Fin m) ℤ) (x y : Fin n → ℤ[T;T⁻¹]) (x' y' : Fin m → ℤ[T;T⁻¹]) :
    V.blanchfieldValue x y = W.blanchfieldValue x' y' ↔
      seifertFormValue (FractionRing ℤ[T;T⁻¹]) V x y -
          seifertFormValue (FractionRing ℤ[T;T⁻¹]) W x' y' ∈
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).range := by
  rw [← neg_inj, blanchfieldValue, blanchfieldValue, map_C_sub_T_smul_eq_seifertForm,
    map_C_sub_T_smul_eq_seifertForm, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_neg,
    ← neg_mul, ← neg_mul, ← map_neg, neg_sub, Submodule.Quotient.eq]
  exact Iff.rfl

/-- The form only depends on the classes in the module of the matrix. -/
theorem blanchfieldValue_congr {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : IsUnit (V - V.transpose).det) {x x' y y' : Fin n → ℤ[T;T⁻¹]}
    (hx : (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x')
    (hy : (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y') :
    V.blanchfieldValue x y = V.blanchfieldValue x' y' :=
  (blanchfieldValue_eq_iff V V x y x' y').2
    (seifertFormValue_sub_mem hV ((Submodule.Quotient.eq _).1 hx) ((Submodule.Quotient.eq _).1 hy))

/-- The form of `S`, written with the matrix `(1 - T) (T S - Sᵀ)⁻¹`. -/
theorem blanchfieldValue_eq_dotProduct {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsUnit (S - S.transpose).det) {σ : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]}
    (hσ : ∀ f, σ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) f) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert f)) (x y : Fin n → ℤ[T;T⁻¹]) :
    S.blanchfieldValue x y = Submodule.Quotient.mk
      ((fun i => σ (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (y i))) ⬝ᵥ
        (((1 - algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) •
          (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).map
            (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹) *ᵥ
              fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (x i))) := by
  classical
  rw [blanchfieldValue, ← neg_sub (1 : ℤ[T;T⁻¹]), map_neg, neg_mul]
  refine congrArg Submodule.Quotient.mk ?_
  set a := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) with ha
  set Q := ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).map a with hQ
  have hA : (S.map C - (T 1 : ℤ[T;T⁻¹]) • S.transpose.map C).map a = -Q.transpose := by
    ext i j
    simp [hQ]
  have hinv : (-Q.transpose)⁻¹ = -Q⁻¹.transpose := by
    have hd : IsUnit Q.det := by
      rw [hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
        (Alexander.det_seifertMatrix_ne_zero S hS))
    refine inv_eq_left_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← transpose_mul, mul_nonsing_inv _ hd,
      transpose_one]
  rw [hA, hinv, map_sub, map_one, neg_mulVec, dotProduct_neg, mul_neg, neg_neg, mulVec_transpose,
    dotProduct_comm _ (_ ᵥ* _), ← dotProduct_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [hσ]

/-- Congruent matrices have isometric forms. -/
theorem exists_linearEquiv_seifertModule_congr {S P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnit P.det) (hS : IsUnit (S - S.transpose).det) :
    ∃ φ : (P.transpose * S * P).seifertModule ≃ₗ[ℤ[T;T⁻¹]] S.seifertModule,
      ∀ x y x' y', φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' →
        φ (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
          S.blanchfieldValue x' y' = (P.transpose * S * P).blanchfieldValue x y := by
  classical
  have hV := isUnit_det_sub_transpose_congr hP hS
  have h := (HasSeifertIsometry.of_congr (K := FractionRing ℤ[T;T⁻¹]) S P P⁻¹
    (mul_nonsing_inv P hP) (nonsing_inv_mul P hP) hS).symm hV
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_of_hasSeifertIsometry (K := FractionRing ℤ[T;T⁻¹])
    (p := Submodule.mkQ (LinearMap.range (seifertRel (P.transpose * S * P)).mulVecLin))
    (q := Submodule.mkQ (LinearMap.range (seifertRel S).mulVecLin))
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _) hS h
  exact ⟨φ, fun x y x' y' hx hy =>
    ((blanchfieldValue_eq_iff _ S x y x' y').2 (hφ x y x' y' hx hy)).symm⟩

end Matrix

namespace Alexander

open Matrix

variable {r : ℕ} {H : Type*} [AddCommGroup H] [_root_.Module ℤ[T;T⁻¹] H]
  (B : H → H → FractionRing ℤ[T;T⁻¹] ⧸
    LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))

/-- **The isometry.**  A pairing with the values of a Seifert matrix `S` on elements with the
relations of `T S - Sᵀ`, in a module presented by this matrix, is the form of `S`. -/
theorem exists_seifertModule_equiv_of_pairing_values (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsUnit (S - S.transpose).det)
    (hH : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] H
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C))
    (hadd : ∀ a a' b, B (a + a') b = B a b + B a' b)
    (hsmul : ∀ (f : ℤ[T;T⁻¹]) a b, B (f • a) b = f • B a b)
    (hadd' : ∀ a b b', B a (b + b') = B a b + B a b')
    (hsmul' : ∀ (f : ℤ[T;T⁻¹]) a b, B a (f • b) = invert f • B a b)
    (e : Fin r → H)
    (hrel : ∀ j, ∑ i, ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) i j • e i = 0)
    (hval : ∀ i j, B (e i) (e j) = Submodule.Quotient.mk
      (((1 - algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) •
        (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).map
          (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹) j i)) :
    ∃ φ : S.seifertModule ≃ₗ[ℤ[T;T⁻¹]] H,
      (∀ x, φ (Submodule.Quotient.mk x) = Fintype.linearCombination ℤ[T;T⁻¹] e x) ∧
      ∀ x y, B (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) =
        S.blanchfieldValue x y := by
  classical
  obtain ⟨σ, hσ⟩ := LaurentPolynomial.exists_fractionRing_invert (K := FractionRing ℤ[T;T⁻¹])
  let θ := Submodule.quotEquivOfEq (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) _
    Submodule.one_eq_range
  obtain ⟨hsurj, hker, hform, -⟩ := exists_presentation_of_pairing_values S σ hσ hS hH
    (fun a b => θ.symm (B a b)) (fun a a' b => by simp [hadd]) (fun f a b => by simp [hsmul])
    (fun a b b' => by simp [hadd']) (fun f a b => by simp [hsmul']) e hrel
    (fun i j => by
      rw [hval, LinearEquiv.symm_apply_eq]
      exact (Submodule.quotEquivOfEq_mk _ _ _ _).symm)
  let φ : S.seifertModule ≃ₗ[ℤ[T;T⁻¹]] H := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((Fintype.linearCombination ℤ[T;T⁻¹] e).quotKerEquivOfSurjective hsurj)
  have hφ : ∀ x, φ (Submodule.Quotient.mk x) = Fintype.linearCombination ℤ[T;T⁻¹] e x :=
    fun x => rfl
  refine ⟨φ, hφ, fun x y => ?_⟩
  have h := congrArg θ (hform x y)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [hφ, hφ, h, blanchfieldValue_eq_dotProduct hS hσ]
  exact Submodule.quotEquivOfEq_mk _ _ _ _

/-- **The isometry for a congruent matrix.** -/
theorem exists_seifertModule_equiv_congr_of_pairing_values {S P : Matrix (Fin r) (Fin r) ℤ}
    (hP : IsUnit P.det) (hS : IsUnit (S - S.transpose).det)
    (hH : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] H
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C))
    (hadd : ∀ a a' b, B (a + a') b = B a b + B a' b)
    (hsmul : ∀ (f : ℤ[T;T⁻¹]) a b, B (f • a) b = f • B a b)
    (hadd' : ∀ a b b', B a (b + b') = B a b + B a b')
    (hsmul' : ∀ (f : ℤ[T;T⁻¹]) a b, B a (f • b) = invert f • B a b)
    (e : Fin r → H)
    (hrel : ∀ j, ∑ i, ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) i j • e i = 0)
    (hval : ∀ i j, B (e i) (e j) = Submodule.Quotient.mk
      (((1 - algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)) •
        (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).map
          (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹) j i)) :
    ∃ φ : (P.transpose * S * P).seifertModule ≃ₗ[ℤ[T;T⁻¹]] H,
      ∀ x y, B (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) =
        (P.transpose * S * P).blanchfieldValue x y := by
  obtain ⟨φ, -, hφ⟩ := exists_seifertModule_equiv_of_pairing_values B S hS hH hadd hsmul hadd'
    hsmul' e hrel hval
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_seifertModule_congr hP hS
  refine ⟨ψ.trans φ, fun x y => ?_⟩
  obtain ⟨x', hx⟩ := Submodule.Quotient.mk_surjective _ (ψ (Submodule.Quotient.mk x))
  obtain ⟨y', hy⟩ := Submodule.Quotient.mk_surjective _ (ψ (Submodule.Quotient.mk y))
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hx, ← hy, hφ,
    hψ x y x' y' hx.symm hy.symm]

end Alexander
