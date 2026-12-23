import Canon.Lemmas.Links3.CharacterVariety.RepresentationIdeal
import Canon.Skein.CharacterVariety.SLn

/-!
# Substitution of words for generic matrices

Let `A_i` be generic `n × n` matrices. The value of a word in the generators at the matrices `A_i`
is an invariant matrix of polynomials, and substitution of invariant matrices for the generic ones
carries invariant matrices to invariant matrices. For a homomorphism from one presented group to
another, substitution of words that represent the images of the generators carries the ideal of the
representation scheme of the first group into that of the second.
-/

open MvPolynomial Matrix Skein Published3.CharacterVariety
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.PresentationIdeal

variable {R : Type*} [CommRing R] {n : ℕ} {I I' : Type*}

/-- A matrix of polynomials is invariant when conjugation of the generic matrices conjugates it. -/
theorem polyMatrixConjAction_eq_iff {A : GL (Fin n) R}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)} :
    polyMatrixConjAction R n I A M = M ↔ M.map (polyConjAction R n I A) =
      ((GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A)⁻¹ :
        GL (Fin n) _) * M *
      (GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A :
        GL (Fin n) _) := by
  simp only [polyMatrixConjAction]
  generalize GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A = B
  constructor
  · intro h
    conv_rhs => rw [← h]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  · intro h
    rw [h]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

/-- The value of a word at the generic matrices is invariant. -/
theorem polyMatrixConjAction_wordMatrix (A : GL (Fin n) R) (w : List (I × Bool)) :
    polyMatrixConjAction R n I A (wordMatrix R n w) = wordMatrix R n w := by
  rw [polyMatrixConjAction_eq_iff]
  set B := GeneralLinearGroup.map (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A
  have hgen (i : I) : (polyConjAction R n I A).mapMatrix (generatorMatrix R n i) =
      (B⁻¹ : GL (Fin n) _) * generatorMatrix R n i * (B : GL (Fin n) _) := by
    refine Matrix.ext fun j k => ?_
    exact aeval_X _ (i, j, k)
  have hadj (i : I) : (polyConjAction R n I A).mapMatrix (generatorMatrix R n i).adjugate =
      (B⁻¹ : GL (Fin n) _) * (generatorMatrix R n i).adjugate * (B : GL (Fin n) _) := by
    have h (C D : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)) (hCD : C * D = 1) :
        C.adjugate = C.det • D := by
      rw [← mul_one C.adjugate, ← hCD, ← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul]
    have hdet : B.1.det * B⁻¹.1.det = 1 := by rw [← det_mul, Units.mul_inv, det_one]
    refine (AlgHom.map_adjugate _ _).trans ?_
    rw [hgen, adjugate_mul_distrib, adjugate_mul_distrib, h _ _ (Units.mul_inv B),
      h _ _ (Units.inv_mul B), Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm, hdet, one_smul, mul_assoc]
  change (polyConjAction R n I A).mapMatrix _ = _
  rw [wordMatrix]
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    rcases x with ⟨i, b⟩
    cases b <;>
      simp only [Bool.false_eq_true, if_false, if_true, hgen, hadj, mul_assoc,
        Units.mul_inv_cancel_left]

/-- Substitution of the matrices `W i` for the generic matrices. -/
def substitute (W : I → Matrix (Fin n) (Fin n) (MvPolynomial (I' × Fin n × Fin n) R)) :
    MvPolynomial (I × Fin n × Fin n) R →ₐ[R] MvPolynomial (I' × Fin n × Fin n) R :=
  aeval fun x => W x.1 x.2.1 x.2.2

variable {W : I → Matrix (Fin n) (Fin n) (MvPolynomial (I' × Fin n × Fin n) R)}

/-- Substitution carries the generic matrices to the given ones. -/
theorem mapMatrix_substitute_generatorMatrix (i : I) :
    (substitute W).mapMatrix (generatorMatrix R n i) = W i :=
  Matrix.ext fun j k => aeval_X _ (i, j, k)

variable (W) in
/-- Substitution does not change constant matrices. -/
theorem mapMatrix_substitute_constant (C : GL (Fin n) R) :
    (substitute W).mapMatrix (GeneralLinearGroup.map
      (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) C : GL (Fin n) _).1 =
      (GeneralLinearGroup.map (algebraMap R (MvPolynomial (I' × Fin n × Fin n) R)) C :
        GL (Fin n) _).1 :=
  Matrix.ext fun j k => (substitute W).commutes (C.1 j k)

/-- Substitution of invariant matrices commutes with conjugation. -/
theorem polyConjAction_comp_substitute (A : GL (Fin n) R)
    (hW : ∀ i, polyMatrixConjAction R n I' A (W i) = W i) :
    (polyConjAction R n I' A).comp (substitute W) =
      (substitute W).comp (polyConjAction R n I A) := by
  refine algHom_ext fun x => ?_
  have h1 := congrFun (congrFun (polyMatrixConjAction_eq_iff.1 (hW x.1)) x.2.1) x.2.2
  rw [AlgHom.comp_apply, AlgHom.comp_apply,
    show substitute W (X x) = W x.1 x.2.1 x.2.2 from aeval_X _ _]
  refine h1.trans ?_
  rw [← map_inv, ← mapMatrix_substitute_constant W, ← mapMatrix_substitute_constant W,
    ← mapMatrix_substitute_generatorMatrix (W := W) x.1, ← map_mul, ← map_mul, map_inv]
  have h2 : polyConjAction R n I A (X x) = _ := aeval_X _ x
  rw [h2]
  rfl

/-- Substitution of invariant matrices carries invariant matrices to invariant matrices. -/
theorem polyMatrixConjAction_substitute {A : GL (Fin n) R}
    (hW : ∀ i, polyMatrixConjAction R n I' A (W i) = W i)
    {M : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)}
    (hM : polyMatrixConjAction R n I A M = M) :
    polyMatrixConjAction R n I' A (M.map (substitute W)) = M.map (substitute W) := by
  rw [polyMatrixConjAction_eq_iff] at hM ⊢
  have h3 : (M.map (substitute W)).map (polyConjAction R n I' A) =
      (substitute W).mapMatrix (M.map (polyConjAction R n I A)) :=
    Matrix.ext fun j k => DFunLike.congr_fun (polyConjAction_comp_substitute A hW) (M j k)
  rw [h3, hM, map_mul, map_mul, ← map_inv, ← map_inv, mapMatrix_substitute_constant,
    mapMatrix_substitute_constant]
  rfl

variable {rels : Set (FreeGroup I)} {rels' : Set (FreeGroup I')}

/-- Modulo the ideal of the representation scheme, the value of a word at the generic matrices is
the matrix of its value in the universal representation. -/
theorem mapMatrix_mk_wordMatrix (w : List (I × Bool)) :
    (Ideal.Quotient.mkₐ R (representationIdeal R n rels)).mapMatrix (wordMatrix R n w) =
      (classRep rels (PresentedGroup.mk rels (FreeGroup.mk w))).1 := by
  have h := map_evalAt_wordMatrix (k := R) (classMatrix (k := R) (n := n) rels) w
  rw [evalAt_classMatrix] at h
  have h1 : FreeGroup.lift (classMatrix (k := R) (n := n) rels) =
      (classRep (k := R) rels).comp (PresentedGroup.mk rels) :=
    FreeGroup.ext_hom _ _ fun s => by
      rw [FreeGroup.lift_apply_of]
      exact (classRep_of rels s).symm
  rw [h1] at h
  exact h

/-- Modulo the ideal of the representation scheme, substitution of words for the generic matrices is
evaluation at the matrices of their values in the universal representation. -/
theorem mk_comp_substitute (w : I → List (I' × Bool)) :
    (Ideal.Quotient.mkₐ R (representationIdeal R n rels')).comp
        (substitute fun i => wordMatrix R n (w i)) =
      evalAt fun i => classRep (k := R) rels' (PresentedGroup.mk rels' (FreeGroup.mk (w i))) := by
  refine algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, show substitute (fun i => wordMatrix R n (w i)) (X x) =
    wordMatrix R n (w x.1) x.2.1 x.2.2 from aeval_X _ _, evalAt, aeval_X]
  exact congrFun (congrFun (mapMatrix_mk_wordMatrix (w x.1)) x.2.1) x.2.2

/-- Substitution of words that represent the images of the generators under a homomorphism of groups
carries the ideal of the representation scheme of the first group into that of the second. -/
theorem substitute_mem {w : I → List (I' × Bool)} (e : PresentedGroup rels →* PresentedGroup rels')
    (hw : ∀ i, PresentedGroup.mk rels' (FreeGroup.mk (w i)) = e (PresentedGroup.of i))
    {p : MvPolynomial (I × Fin n × Fin n) R} (hp : p ∈ representationIdeal R n rels) :
    substitute (fun i => wordMatrix R n (w i)) p ∈ representationIdeal R n rels' := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (DFunLike.congr_fun (mk_comp_substitute (R := R) (rels' := rels') w) p).trans ?_
  simp only [hw]
  exact evalAt_eq_zero _ (fun r hr => lift_rep_of ((classRep (k := R) rels').comp e) hr) hp

/-- Two substitutions of words that are inverse to each other on the presented groups are inverse to
each other modulo the ideals of the representation schemes. -/
theorem substitute_substitute_sub_mem {w : I → List (I' × Bool)} {w' : I' → List (I × Bool)}
    (e : PresentedGroup rels ≃* PresentedGroup rels')
    (hw : ∀ i, PresentedGroup.mk rels' (FreeGroup.mk (w i)) = e (PresentedGroup.of i))
    (hw' : ∀ i, PresentedGroup.mk rels (FreeGroup.mk (w' i)) = e.symm (PresentedGroup.of i))
    (p : MvPolynomial (I × Fin n × Fin n) R) :
    substitute (fun i => wordMatrix R n (w' i)) (substitute (fun i => wordMatrix R n (w i)) p) - p ∈
      representationIdeal R n rels := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have h : ((Ideal.Quotient.mkₐ R (representationIdeal R n rels)).comp
      (substitute fun i => wordMatrix R n (w' i))).comp (substitute fun i => wordMatrix R n (w i)) =
      Ideal.Quotient.mkₐ R (representationIdeal R n rels) := by
    rw [mk_comp_substitute]
    refine algHom_ext fun x => ?_
    have h1 := map_evalAt_wordMatrix (k := R) (fun i => classRep (k := R) (n := n) rels
      (PresentedGroup.mk rels (FreeGroup.mk (w' i)))) (w x.1)
    have h2 : FreeGroup.lift (fun i => classRep (k := R) (n := n) rels
        (PresentedGroup.mk rels (FreeGroup.mk (w' i)))) =
        ((classRep (k := R) rels).comp e.symm.toMonoidHom).comp (PresentedGroup.mk rels') :=
      FreeGroup.ext_hom _ _ fun s => by
        rw [FreeGroup.lift_apply_of, hw']
        rfl
    rw [h2, MonoidHom.comp_apply, hw, MonoidHom.comp_apply,
      show e.symm.toMonoidHom (e (PresentedGroup.of x.1)) = PresentedGroup.of x.1 from
        e.symm_apply_apply _, classRep_of] at h1
    rw [AlgHom.comp_apply, show substitute (fun i => wordMatrix R n (w i)) (X x) =
      wordMatrix R n (w x.1) x.2.1 x.2.2 from aeval_X _ _]
    exact congrFun (congrFun h1 x.2.1) x.2.2
  exact DFunLike.congr_fun h p

end ComplementaryLemmas.PresentationIdeal
