/-
The Grothendieck groups and Euler forms of the tensor product algebras of the two parts of the library agree.
-/
import Canon.Bridge.Proofs.KTheory.GradedProjective
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.Lemmas.KLR.TensorProductEuler
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.EulerForm

/-!
# The Grothendieck groups of the tensor product algebras of the two parts of the library

The isomorphism of the tensor product algebras, composed with the reflection of diagrams, is an
anti-isomorphism of graded algebras. It gives an isomorphism of the Grothendieck groups that turns
a shift into the opposite shift and sends the class of the projective module of a triple to that
of the corresponding triple. The Euler form of this library is that of the other one with the
arguments exchanged.

## Main definitions

* `KLR.TensorProductAlgebra.k0OtherEquiv`: the isomorphism of the Grothendieck groups.
* `KLR.TensorProductAlgebra.otherEulerForm`: the Euler form of this library.
-/

noncomputable section

universe u v

open scoped DirectSum

namespace KLR.TensorProductAlgebra

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- The reflection of diagrams, as a linear equivalence onto the algebra of the other part of the library. -/
def antiOther (μ : I →₀ ℕ) : TensorProductAlgebra Q lam (Finsupp.toMultiset μ) ≃ₗ[k]
    Canon.TensorProductAlgebra hQ.out.toOther lam μ :=
  (LinearEquiv.ofInvolutive (flip Q lam) (flip_flip Q lam)).trans
    (otherEquiv hQ.out lam (rfl : Finsupp.toMultiset μ = _)).toLinearEquiv

/-- The reflection reverses products. -/
theorem antiOther_mul (μ : I →₀ ℕ) (a b : TensorProductAlgebra Q lam (Finsupp.toMultiset μ)) :
    antiOther (C := C) Q lam μ (a * b) = antiOther Q lam μ b * antiOther Q lam μ a := by
  show otherEquiv hQ.out lam rfl (flip Q lam (a * b)) = _
  rw [flip_mul, map_mul]
  rfl

/-- The reflection preserves degrees. -/
theorem antiOther_mem_iff (μ : I →₀ ℕ) ⦃n : ℤ⦄
    ⦃a : TensorProductAlgebra Q lam (Finsupp.toMultiset μ)⦄ :
    antiOther (C := C) Q lam μ a ∈ Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ n ↔
      a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ) n := by
  refine ⟨fun h => ?_, fun h => otherEquiv_mem_degreePiece hQ.out rfl
    (flip_mem_grading Q lam _ _ C.symm h)⟩
  have h' := otherEquiv_symm_mem_grading hQ.out rfl h
  rw [show antiOther (C := C) Q lam μ a = otherEquiv hQ.out lam rfl (flip Q lam a) from rfl,
    AlgEquiv.symm_apply_apply] at h'
  have h'' := flip_mem_grading Q lam C.pairing (fun i => (C.d i : ℤ)) C.symm h'
  rwa [flip_flip] at h''

/-- The Grothendieck groups of one colour content are isomorphic. -/
def blockK0Equiv (μ : I →₀ ℕ) :
    KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ)) ≃+
      Canon.GradedProjective.K0 (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ) :=
  KTheory.GradedK0.otherEquiv (antiOther Q lam μ) (antiOther_mul Q lam μ)
    (antiOther_mem_iff Q lam μ)

variable [DecidableEq I]

open scoped Classical in
/-- The Grothendieck groups of the tensor product algebras of the two parts of the library are isomorphic. -/
def k0OtherEquiv :
    (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) ≃+
      Canon.TensorProductAlgebra.K0 hQ.out.toOther lam :=
  (DirectSum.equivCongrLeft (Multiset.toFinsupp (α := I)).toEquiv).trans
    (DirectSum.congrAddEquiv fun μ => blockK0Equiv Q lam μ)

open scoped Classical in
/-- The isomorphism on a class of one colour content. -/
theorem k0OtherEquiv_of (μ : I →₀ ℕ)
    (x : KTheory.GradedK0
      (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ))) :
    k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (Finsupp.toMultiset μ) x) =
      DirectSum.of (fun μ => Canon.GradedProjective.K0
        (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ)) μ
          (blockK0Equiv Q lam μ x) := by
  rw [k0OtherEquiv, AddEquiv.trans_apply]
  erw [DirectSum.equivCongrLeft_of]
  exact DirectSum.map_of (f := fun μ => (blockK0Equiv (C := C) Q lam μ).toAddMonoidHom) μ x

/-- The isomorphism on the class of an idempotent matrix. -/
theorem k0OtherEquiv_ofIdem (μ : I →₀ ℕ) {ι : Type} [Fintype ι]
    (P : IdemModule.Datum
      (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (Finsupp.toMultiset μ)) ι) :
    k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (Finsupp.toMultiset μ) (KTheory.GradedK0.ofIdem P)) =
      Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam
        (P.toOther (antiOther Q lam μ) (antiOther_mul Q lam μ) (antiOther_mem_iff Q lam μ)) := by
  rw [k0OtherEquiv_of, blockK0Equiv, KTheory.GradedK0.otherEquiv_ofIdem]
  simp only [Canon.TensorProductAlgebra.K0.of, DirectSum.lof_eq_of]
  convert rfl

/-- The isomorphism turns a shift into the opposite shift. -/
theorem k0OtherEquiv_T_smul (a : ℤ)
    (x : ⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) :
    k0OtherEquiv Q lam ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-a) : LaurentPolynomial ℤ) • k0OtherEquiv Q lam x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | of ν x =>
    obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    rw [← DirectSum.of_smul (LaurentPolynomial ℤ), k0OtherEquiv_of, k0OtherEquiv_of, blockK0Equiv,
      KTheory.GradedK0.otherEquiv_T_smul]
    exact DirectSum.of_smul (LaurentPolynomial ℤ) _ _ _

/-- The isomorphism sends the class of the projective module of a triple to that of the
corresponding triple. -/
theorem k0OtherEquiv_projModule {μ : I →₀ ℕ} (s : StendhalTriple lam (Finsupp.toMultiset μ)) :
    k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (Finsupp.toMultiset μ)
          (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam s))) =
      Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam
        (Canon.TensorProductAlgebra.projective hQ.out.toOther lam (s.toTriple rfl)) := by
  refine (congrArg _ (congrArg _ (K0.projClass_eq_ofIdem C.pairing
    (fun i => (C.d i : ℤ)) Q lam s))).trans ((k0OtherEquiv_ofIdem Q lam μ _).trans ?_)
  unfold Canon.TensorProductAlgebra.K0.of
  refine congrArg _ ?_
  refine Canon.GradedProjective.K0.of_eq_of_iso
    (Canon.GradedProjective.isoOfEquiv (Equiv.refl Unit) (fun _ => neg_zero.symm) ?_)
  ext i j
  show Canon.TensorProductAlgebra.e hQ.out.toOther lam (s.toTriple rfl) =
    otherEquiv hQ.out lam rfl (flip Q lam (idem Q lam s))
  rw [flip_idem, otherEquiv_idem]

/-- The graded dimension of the homomorphisms, through the other part of the library. -/
def otherEulerPolynomial :
    (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
      (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
        LaurentPolynomial ℤ :=
  (AddMonoidHom.compHom' (k0OtherEquiv Q lam).toAddMonoidHom).comp
    ((Canon.TensorProductAlgebra.eulerForm hQ.out.toOther lam).flip.comp
      (k0OtherEquiv Q lam).toAddMonoidHom)

/-- The Euler form of the other part of the library with the arguments exchanged. -/
@[simp]
theorem otherEulerPolynomial_apply
    (x y : ⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) :
    otherEulerPolynomial Q lam x y = Canon.TensorProductAlgebra.eulerForm hQ.out.toOther lam
      (k0OtherEquiv Q lam y) (k0OtherEquiv Q lam x) := rfl

/-- The Euler form of this library, through the other one. -/
def otherEulerForm :
    (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
      (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
        LaurentSeries ℤ :=
  (AddMonoidHom.compHom KTheory.toLaurentSeries).comp (otherEulerPolynomial Q lam)

/-- The form is the Euler form. -/
theorem isEulerForm_otherEulerForm :
    K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q lam (otherEulerForm (C := C) Q lam) := by
  refine (K0.isEulerForm_iff C.pairing _ Q lam).2 ⟨fun ν ν' x y hne => ?_, fun ν => ?_⟩
  · obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    obtain ⟨μ', rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν' :=
      ⟨Multiset.toFinsupp ν', Multiset.toFinsupp_toMultiset ν'⟩
    refine DFunLike.congr_fun (DFunLike.congr_fun (KTheory.GradedK0.hom_ext_ofIdem
      (f := (AddMonoidHom.compHom' (DirectSum.of
        (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (Finsupp.toMultiset μ'))).comp
        ((otherEulerForm (C := C) Q lam).comp (DirectSum.of _
            (Finsupp.toMultiset μ)))) (g := 0) fun m P =>
        KTheory.GradedK0.hom_ext_ofIdem fun m' P' => ?_) x) y
    show KTheory.toLaurentSeries (Canon.TensorProductAlgebra.eulerForm hQ.out.toOther lam
      (k0OtherEquiv Q lam (DirectSum.of _ (Finsupp.toMultiset μ') (KTheory.GradedK0.ofIdem P')))
      (k0OtherEquiv Q lam (DirectSum.of _ (Finsupp.toMultiset μ) (KTheory.GradedK0.ofIdem P)))) = 0
    rw [k0OtherEquiv_ofIdem, k0OtherEquiv_ofIdem, Canon.TensorProductAlgebra.eulerForm_of_ne
      hQ.out.toOther lam fun h => hne (congrArg Finsupp.toMultiset h).symm, map_zero]
  · obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    refine KTheory.GradedK0.IsEulerForm.isEulerSeries
      (B := KTheory.blockForm (otherEulerPolynomial Q lam) (Finsupp.toMultiset μ))
      (KTheory.GradedK0.isEulerForm_of_coeff_ofIdem fun m m' P P' n => ?_)
    let e := P.homSpaceEquivOther (antiOther Q lam μ) (antiOther_mul Q lam μ)
      (antiOther_mem_iff Q lam μ) P' n
    have := Canon.GradedProjective.finiteDimensional_hom
      (Canon.TensorProductAlgebra.degreePiece_fg hQ.out.toOther lam)
      ((Canon.GradedProjective.shift n).obj (P'.toOther (antiOther Q lam μ) (antiOther_mul Q lam μ)
        (antiOther_mem_iff Q lam μ)))
      (P.toOther (antiOther Q lam μ) (antiOther_mul Q lam μ) (antiOther_mem_iff Q lam μ))
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    show (Canon.TensorProductAlgebra.eulerForm hQ.out.toOther lam
      (k0OtherEquiv Q lam (DirectSum.of _ (Finsupp.toMultiset μ) (KTheory.GradedK0.ofIdem P')))
      (k0OtherEquiv Q lam
        (DirectSum.of _ (Finsupp.toMultiset μ) (KTheory.GradedK0.ofIdem P)))).coeff n = _
    rw [k0OtherEquiv_ofIdem, k0OtherEquiv_ofIdem, Canon.TensorProductAlgebra.eulerForm_of]
    exact congrArg Nat.cast e.finrank_eq.symm

end KLR.TensorProductAlgebra

end
