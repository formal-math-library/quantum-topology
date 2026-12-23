import Canon.ClassicalLanglands.DModule.Transpose
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism

/-!
# The transpose in coordinates

In a chart with coordinates a top form is a function times the form dual to the coordinate
derivations. In these terms the transpose of an operator is the transposition of the frame: it
fixes functions, sends each coordinate derivation to its negative and reverses products.

## Main results

* `ClassicalLanglands.formCoord_transpose`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry MulOpposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra

variable {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n)

omit [CharZero k] [Smooth X.hom] in
lemma formOperators_unop_mul_apply {U : X.left.Opens} (φ ψ : (formOperatorsOn X U)ᵐᵒᵖ)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (φ * ψ).unop.1 V η = ψ.unop.1 V (φ.unop.1 V η) := rfl

omit [CharZero k] [Smooth X.hom] in
lemma formOperators_unop_add_apply {U : X.left.Opens} (φ ψ : (formOperatorsOn X U)ᵐᵒᵖ)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (φ + ψ).unop.1 V η = φ.unop.1 V η + ψ.unop.1 V η := rfl

omit [CharZero k] [Smooth X.hom] in
lemma operators_unop_mul_apply {U : X.left.Opens} (P Q : (differentialOperatorsOn X U)ᵐᵒᵖ)
    (V : {V : X.left.Opens // V ≤ U}) (a : Γ(X.left, V.1)) :
    (P * Q).unop.1 V a = Q.unop.1 V (P.unop.1 V a) := rfl

omit [CharZero k] [Smooth X.hom] in
lemma operators_unop_add_apply {U : X.left.Opens} (P Q : (differentialOperatorsOn X U)ᵐᵒᵖ)
    (V : {V : X.left.Opens // V ≤ U}) (a : Γ(X.left, V.1)) :
    (P + Q).unop.1 V a = P.unop.1 V a + Q.unop.1 V a := rfl

omit [CharZero k] [Smooth X.hom] in
lemma formOperators_unop_op_neg_apply {U : X.left.Opens} (φ : formOperatorsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) (η : TopForm X V.1) :
    (op (-φ)).unop.1 V η = -φ.1 V η := rfl

omit [CharZero k] [Smooth X.hom] in
lemma operators_unop_op_neg_apply {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) (a : Γ(X.left, V.1)) :
    (op (-P)).unop.1 V a = -P.1 V a := rfl

section

variable {U : X.left.Opens} (τ : differentialOperatorsOn X U →+* (differentialOperatorsOn X U)ᵐᵒᵖ)
  (V : {V : X.left.Opens // V ≤ U}) (f : TopForm X V.1 →+ Γ(X.left, V.1))

/-- Additivity of the intertwining of the transpose with an anti-homomorphism. -/
lemma transpose_intertwines_add (P Q : differentialOperatorsOn X U)
    (hP : ∀ η, f ((transpose X U P).unop.1 V η) = (τ P).unop.1 V (f η))
    (hQ : ∀ η, f ((transpose X U Q).unop.1 V η) = (τ Q).unop.1 V (f η)) (η : TopForm X V.1) :
    f ((transpose X U (P + Q)).unop.1 V η) = (τ (P + Q)).unop.1 V (f η) := by
  have e₁ : transpose X U (P + Q) = transpose X U P + transpose X U Q := map_add _ P Q
  have e₂ : τ (P + Q) = τ P + τ Q := map_add _ P Q
  rw [e₁, e₂, formOperators_unop_add_apply, operators_unop_add_apply, map_add, hP, hQ]

/-- Multiplicativity of the intertwining of the transpose with an anti-homomorphism. -/
lemma transpose_intertwines_mul (P Q : differentialOperatorsOn X U)
    (hP : ∀ η, f ((transpose X U P).unop.1 V η) = (τ P).unop.1 V (f η))
    (hQ : ∀ η, f ((transpose X U Q).unop.1 V η) = (τ Q).unop.1 V (f η)) (η : TopForm X V.1) :
    f ((transpose X U (P * Q)).unop.1 V η) = (τ (P * Q)).unop.1 V (f η) := by
  have e₁ : transpose X U (P * Q) = transpose X U P * transpose X U Q := map_mul _ P Q
  have e₂ : τ (P * Q) = τ P * τ Q := map_mul _ P Q
  rw [e₁, e₂, formOperators_unop_mul_apply, operators_unop_mul_apply, hQ, hP]

end

omit [Smooth X.hom] in
/-- The second derivatives of the coordinates vanish. -/
lemma vectorFieldApply_coordinateField_deriv {V : X.left.Opens} (hV : V ≤ W) (i j : Fin n) :
    vectorFieldApply (coordinateField hW c hV j)
      (vectorFieldApply (coordinateField hW c hV i) (coordinateOn c hV j)) = 0 := by
  rw [vectorFieldApply_coordinateField_coordinateOn]
  split_ifs with h
  · have h1 := vectorFieldApply_mul (coordinateField hW c hV j) 1 1
    simp only [mul_one, one_mul] at h1
    exact left_eq_add.1 h1
  · exact map_zero _

omit [Smooth X.hom] in
/-- The Lie derivative along a coordinate derivation, changed in sign, on a form. -/
lemma formCoord_neg_lieDerivative (V : {V : X.left.Opens // V ≤ W}) (i : Fin n)
    (ζ : TopForm X V.1) :
    formCoord hW c hn V.2 (-TopForm.lieDerivative (coordinateField hW c V.2 i) ζ) =
      -vectorFieldApply (coordinateField hW c V.2 i) (formCoord hW c hn V.2 ζ) := by
  refine (map_neg (AddMonoidHom.mk' (formCoord hW c hn V.2) (formCoord_add hW c hn V.2)) _).trans
    (congrArg Neg.neg ((formCoord_lieDerivative hW c hn V.2 _ ζ).trans ?_))
  rw [Finset.sum_eq_zero fun j _ => vectorFieldApply_coordinateField_deriv hW c V.2 i j, zero_mul,
    add_zero]

set_option maxHeartbeats 400000 in
/-- The value on the coordinate derivations carries the transpose of an operator to the
transposition of the frame. -/
theorem formCoord_transpose (P : differentialOperatorsOn X W)
    (V : {V : X.left.Opens // V ≤ W}) (η : TopForm X V.1) :
    formCoord hW c hn V.2 ((transpose X W P).unop.1 V η) =
      ((differentialFrameOn X hW c).transposeEquiv P).unop.1 V (formCoord hW c hn V.2 η) := by
  obtain ⟨s, rfl⟩ := (differentialFrameOn X hW c).nf.surjective P
  induction s using MvPolynomial.induction_on generalizing η with
  | C a =>
    rw [DifferentialFrame.nf_C, DifferentialFrame.transposeEquiv_coeff,
      coe_differentialFrameOn_coeff, transpose_mulOn]
    change formCoord hW c hn V.2 (restrictSections X V.2 a • η) = restrictSections X V.2 a * _
    rw [formCoord_smul]
  | add s t hs ht =>
    rw [map_add]
    exact transpose_intertwines_add (differentialFrameOn X hW c).transposeEquiv.toRingHom V
      (AddMonoidHom.mk' (formCoord hW c hn V.2) (formCoord_add hW c hn V.2)) _ _ hs ht η
  | mul_X s i hs =>
    rw [DifferentialFrame.nf_mul_X]
    refine transpose_intertwines_mul (differentialFrameOn X hW c).transposeEquiv.toRingHom V
      (AddMonoidHom.mk' (formCoord hW c hn V.2) (formCoord_add hW c hn V.2)) _ _ hs (fun ζ => ?_) η
    change formCoord hW c hn V.2 ((transpose X W ((differentialFrameOn X hW c).op i)).unop.1 V ζ) =
      ((differentialFrameOn X hW c).transposeEquiv ((differentialFrameOn X hW c).op i)).unop.1 V
        (formCoord hW c hn V.2 ζ)
    rw [DifferentialFrame.transposeEquiv_op, ← coe_coordinateField hW c i, transpose_vectorField]
    refine ((congrArg (formCoord hW c hn V.2)
      (formOperators_unop_op_neg_apply (formLieOn X (coordinateField hW c le_rfl i)) V ζ)).trans
      ?_).trans (operators_unop_op_neg_apply _ V _).symm
    refine (congrArg (fun ω => formCoord hW c hn V.2 (-ω))
      (formLieOn_apply (coordinateField hW c le_rfl i) V ζ)).trans ?_
    refine (congrArg (fun θ => formCoord hW c hn V.2 (-TopForm.lieDerivative θ ζ))
      (restrictVectorField_coordinateField hW c le_rfl V.2 i)).trans ?_
    exact formCoord_neg_lieDerivative hW c hn V i ζ

end ClassicalLanglands
