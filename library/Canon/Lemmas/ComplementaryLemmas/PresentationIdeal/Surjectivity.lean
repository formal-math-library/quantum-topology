import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.Generation
import Canon.Lemmas.CharacterVariety.SLnUniversalTrace

/-!
# Invariant matrices over the universal representation ring

Let `a i` generate a group. Evaluation at the matrices of the `a i` in the universal representation
carries invariant matrices of polynomials to invariant matrices over the universal representation
ring. Over a field of characteristic zero every invariant matrix arises in this way.
-/

open Matrix MvPolynomial Skein Published3.CharacterVariety
open scoped MatrixGroups

namespace ComplementaryLemmas.PresentationIdeal

section Ring

variable {R : Type*} [CommRing R] {n : ℕ} {I Γ : Type*} [Group Γ] {a : I → Γ}

/-- A matrix over the universal representation ring is invariant when conjugation of the universal
representation conjugates it. -/
theorem matrixConjAction_eq_iff {A : GL (Fin n) R} {M : Matrix (Fin n) (Fin n) (SLRepRing R n Γ)} :
    matrixConjAction R n Γ A M = M ↔ M.map (conjAction R n Γ A) =
      ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A)⁻¹ : GL (Fin n) _) * M *
      (GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A : GL (Fin n) _) := by
  simp only [matrixConjAction]
  generalize GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A = B
  constructor
  · intro h
    conv_rhs => rw [← h]
    simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
  · intro h
    rw [h]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

variable (R n a) in
/-- Evaluation of polynomials at the matrices of the `a i` in the universal representation. -/
noncomputable abbrev evalUniversal : MvPolynomial (I × Fin n × Fin n) R →ₐ[R] SLRepRing R n Γ :=
  evalAt fun i ↦ universalRep R n Γ (a i)

/-- Evaluation carries constant matrices to constant matrices. -/
theorem mapMatrix_evalUniversal_constant (A : GL (Fin n) R) :
    (evalUniversal R n a).mapMatrix (GeneralLinearGroup.map
      (algebraMap R (MvPolynomial (I × Fin n × Fin n) R)) A : GL (Fin n) _).1 =
      (GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A : GL (Fin n) _).1 :=
  Matrix.ext fun j k ↦ (evalUniversal R n a).commutes (A.1 j k)

/-- Evaluation commutes with conjugation. -/
theorem conjAction_comp_evalUniversal (A : GL (Fin n) R) :
    (conjAction R n Γ A).comp (evalUniversal R n a) =
      (evalUniversal R n a).comp (polyConjAction R n I A) := by
  refine algHom_ext fun x ↦ ?_
  have h1 : polyConjAction R n I A (X x) = _ := aeval_X _ x
  have h2 : (evalUniversal R n a).mapMatrix (generatorMatrix R n x.1) =
      (universalRep R n Γ (a x.1)).1 := map_evalAt_generatorMatrix _ _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, show evalUniversal R n a (X x) =
    (universalRep R n Γ (a x.1)).1 x.2.1 x.2.2 from aeval_X _ _, conjAction,
    SLRepRing.lift_entry_universalRep]
  change (((GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A)⁻¹ : GL (Fin n) _).1 *
    (universalRep R n Γ (a x.1)).1 *
      (GeneralLinearGroup.map (algebraMap R (SLRepRing R n Γ)) A : GL (Fin n) _).1) x.2.1 x.2.2 = _
  rw [← map_inv, ← mapMatrix_evalUniversal_constant (a := a),
    ← mapMatrix_evalUniversal_constant (a := a), ← h2, ← map_mul, ← map_mul, map_inv]
  rfl

/-- Evaluation carries invariant matrices to invariant matrices. -/
theorem matrixConjAction_map_evalUniversal {A : GL (Fin n) R}
    {N : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)}
    (hN : polyMatrixConjAction R n I A N = N) :
    matrixConjAction R n Γ A (N.map (evalUniversal R n a)) = N.map (evalUniversal R n a) := by
  rw [polyMatrixConjAction_eq_iff] at hN
  rw [matrixConjAction_eq_iff]
  have h1 : (N.map (evalUniversal R n a)).map (conjAction R n Γ A) =
      (evalUniversal R n a).mapMatrix (N.map (polyConjAction R n I A)) :=
    Matrix.ext fun j k ↦ DFunLike.congr_fun (conjAction_comp_evalUniversal A) (N j k)
  rw [h1, hN, map_mul, map_mul, ← map_inv, ← map_inv, mapMatrix_evalUniversal_constant,
    mapMatrix_evalUniversal_constant]
  rfl

/-- For a presented group, evaluation at the matrices of the generators kills exactly the ideal of
the representation scheme. -/
theorem evalUniversal_eq_zero_iff {rels : Set (FreeGroup I)}
    {p : MvPolynomial (I × Fin n × Fin n) R} :
    evalUniversal R n (PresentedGroup.of (rels := rels)) p = 0 ↔
      p ∈ representationIdeal R n rels := by
  refine ⟨fun h ↦ ?_, fun h ↦ evalAt_eq_zero _ (fun _ hr ↦ lift_rep_of _ hr) h⟩
  have h1 : (SLRepRing.lift (classRep (k := R) (n := n) rels)).comp
      (evalUniversal R n (PresentedGroup.of (rels := rels))) = Ideal.Quotient.mkₐ R _ :=
    algHom_ext fun x ↦ by
      rw [AlgHom.comp_apply, show evalUniversal R n (PresentedGroup.of (rels := rels)) (X x) =
        (universalRep R n _ (PresentedGroup.of x.1)).1 x.2.1 x.2.2 from aeval_X _ _,
        SLRepRing.lift_entry_universalRep, classRep_of_apply]
      rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun h1 p).symm.trans ((congrArg _ h).trans (map_zero _))

end Ring

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {I Γ : Type*} [Group Γ] {a : I → Γ}

/-- **Invariant matrices over the universal representation ring.** Let the `a i` generate the group.
Every invariant matrix over the universal representation ring is the value of an invariant matrix of
polynomials at the matrices of the `a i`. -/
theorem exists_map_evalUniversal_eq (ha : Subgroup.closure (Set.range a) = ⊤)
    {M : Matrix (Fin n) (Fin n) (SLRepRing K n Γ)} (hM : ∀ g, matrixConjAction K n Γ g M = M) :
    ∃ N : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) K),
      (∀ g, polyMatrixConjAction K n I g N = N) ∧ N.map (evalUniversal K n a) = M := by
  let P := MvPolynomial (I × Fin n × Fin n) K
  let S := SLRepRing K n Γ
  have hsmul : ∀ p : P, (∀ g, polyConjAction K n I g p = p) → ∀ N : Matrix (Fin n) (Fin n) P,
      (∀ g, polyMatrixConjAction K n I g N = N) →
        ∀ g, polyMatrixConjAction K n I g (p • N) = p • N := by
    intro p hp N hN g
    rw [← one_mul N, ← Matrix.smul_mul]
    exact polyMatrixConjAction_mul (polyMatrixConjAction_smul_one (hp g)) (hN g)
  let J : Submodule K (Matrix (Fin n) (Fin n) S) :=
    { carrier := {x | ∃ N : Matrix (Fin n) (Fin n) P, (∀ g, polyMatrixConjAction K n I g N = N) ∧
        (evalUniversal K n a).mapMatrix N = x}
      add_mem' := by
        rintro _ _ ⟨N, hN, rfl⟩ ⟨N', hN', rfl⟩
        refine ⟨N + N', fun g ↦ ?_, map_add _ _ _⟩
        have h1 := polyMatrixConjAction_sub (hN g) (polyMatrixConjAction_sub
          (polyMatrixConjAction_sub (hN g) (hN g)) (hN' g))
        simpa using h1
      zero_mem' := ⟨0, fun g ↦ by simp [polyMatrixConjAction], map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨N, hN, rfl⟩
        refine ⟨algebraMap K P c • N, hsmul _ (fun g ↦ AlgHom.commutes _ _) N hN, ?_⟩
        rw [algebraMap_smul, map_smul] }
  have hmap : ∀ (p : P) (N : Matrix (Fin n) (Fin n) P), (evalUniversal K n a).mapMatrix (p • N) =
      evalUniversal K n a p • (evalUniversal K n a).mapMatrix N :=
    fun p N ↦ Matrix.map_smul' _ _ _ (map_mul _)
  have htrace : ∀ N : Matrix (Fin n) (Fin n) P, evalUniversal K n a N.trace =
      ((evalUniversal K n a).mapMatrix N).trace := fun N ↦ AddMonoidHom.map_trace _ _
  have hword : ∀ h : Γ, ∃ N : Matrix (Fin n) (Fin n) P, (∀ g, polyMatrixConjAction K n I g N = N) ∧
      (evalUniversal K n a).mapMatrix N = (universalRep K n Γ h).1 := by
    intro h
    obtain ⟨x, rfl⟩ := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 ha h
    obtain ⟨w, rfl⟩ := Quot.exists_rep x
    refine ⟨wordMatrix K n w, fun g ↦ polyMatrixConjAction_wordMatrix g w, ?_⟩
    have h1 : FreeGroup.lift (fun i ↦ universalRep K n Γ (a i)) =
        (universalRep K n Γ).comp (FreeGroup.lift a) :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp
    exact (map_evalAt_wordMatrix _ w).trans (congrArg Subtype.val (DFunLike.congr_fun h1 _))
  have hconj : ∀ N : Matrix (Fin n) (Fin n) S, (∀ g, matrixConjAction K n Γ g N = N) →
      ∀ g : GL (Fin n) K, N.map (conjAction K n Γ g⁻¹) =
        g.1.map (algebraMap K S) * N * (g⁻¹).1.map (algebraMap K S) := by
    intro N hN g
    rw [matrixConjAction_eq_iff.1 (hN g⁻¹), ← map_inv, inv_inv]
    rfl
  have hJ : ∀ x ∈ J, ∀ g, matrixConjAction K n Γ g x = x := by
    rintro _ ⟨N, hN, rfl⟩ g
    exact matrixConjAction_map_evalUniversal (hN g)
  refine TraceClosure.mem_of_invariant (J := J)
    (SpecialLinearGroup.coeMonoidHom.comp (universalRep K n Γ)) (fun _ : Unit ↦ 1)
    (fun g ↦ conjAction K n Γ g⁻¹) ?_ (fun g h ↦ hconj _ (hJ _ (hword h)) g)
    (fun g _ ↦ hconj _ (hJ _ ?_) g) (hconj M hM) (fun i j ↦ ?_) (fun _ ↦ ?_) ?_ ?_ ?_ ?_
  · have h1 : (Set.range fun x : Γ × Fin n × Fin n ↦ (universalRep K n Γ x.1).1 x.2.1 x.2.2) =
        Ideal.Quotient.mkₐ K (slRepIdeal K n Γ) '' Set.range X := by
      rw [← Set.range_comp]
      rfl
    refine (congrArg (Algebra.adjoin K) h1).trans ?_
    rw [← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K _
  · exact ⟨1, fun g ↦ polyMatrixConjAction_wordMatrix g [], map_one _⟩
  · have h1 : (1 : S) ∈ Ideal.span (Set.range fun x : Unit × Fin n × Fin n ↦
        (1 : Matrix (Fin n) (Fin n) S) x.2.1 x.2.2) := Ideal.subset_span ⟨((), i, i), by simp⟩
    exact (Ideal.eq_top_iff_one _).2 h1 ▸ Submodule.mem_top
  · exact ⟨1, fun g ↦ polyMatrixConjAction_wordMatrix g [], map_one _⟩
  · rintro h _ ⟨N, hN, rfl⟩
    obtain ⟨N', hN', h1⟩ := hword h
    exact ⟨N' * N, fun g ↦ polyMatrixConjAction_mul (hN' g) (hN g), by rw [map_mul, h1]; rfl⟩
  · rintro h _ ⟨N, hN, rfl⟩
    obtain ⟨N', hN', h1⟩ := hword h
    exact ⟨N * N', fun g ↦ polyMatrixConjAction_mul (hN g) (hN' g), by rw [map_mul, h1]; rfl⟩
  · rintro _ ⟨N, hN, rfl⟩
    exact ⟨N.trace • 1, fun g ↦ polyMatrixConjAction_smul_one (polyConjAction_trace (hN g)),
      by rw [hmap, htrace, map_one]⟩
  · rintro h _ ⟨N, hN, rfl⟩
    obtain ⟨N', hN', h1⟩ := hword h
    exact ⟨N'.trace • N, hsmul _ (fun g ↦ polyConjAction_trace (hN' g)) N hN,
      by rw [hmap, htrace, h1]; rfl⟩

end ComplementaryLemmas.PresentationIdeal
