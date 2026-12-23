import Canon.ClassicalLanglands.LieRinehartDeRham
import Canon.ClassicalLanglands.DModule.TopForm
import Canon.DerivedGeometry.DModulePullback

/-!
# The Lie–Rinehart ring of vector fields on an open

For a scheme `X` over `k`, the vector fields on an open `U` form a Lie ring under the commutator,
acting on the functions on `U`, and `(Γ(X, U), vectorFields X U)` is a Lie–Rinehart ring. A left
`D_X`-module restricts to a module with flat connection over it.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable (U : X.left.Opens)

/-- The commutator bracket of vector fields. -/
instance vectorFieldsBracket : Bracket (vectorFields X U) (vectorFields X U) :=
  ⟨vectorFieldBracket⟩

variable {U}

@[simp] lemma coe_lie_vectorFields (P Q : vectorFields X U) :
    ((⁅P, Q⁆ : vectorFields X U) : differentialOperatorsOn X U) = P.1 * Q.1 - Q.1 * P.1 := rfl

variable (U)

/-- Vector fields form a Lie ring under the commutator. -/
instance vectorFieldsLieRing : LieRing (vectorFields X U) where
  add_lie P Q R := Subtype.ext (by
    simp only [coe_lie_vectorFields, AddSubgroup.coe_add, add_mul, mul_add]; abel)
  lie_add P Q R := Subtype.ext (by
    simp only [coe_lie_vectorFields, AddSubgroup.coe_add, add_mul, mul_add]; abel)
  lie_self P := Subtype.ext (sub_self (P.1 * P.1))
  leibniz_lie P Q R := Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun s => by
    change P.1.1 V (Q.1.1 V (R.1.1 V s) - R.1.1 V (Q.1.1 V s)) -
        (Q.1.1 V (R.1.1 V (P.1.1 V s)) - R.1.1 V (Q.1.1 V (P.1.1 V s))) =
      (P.1.1 V (Q.1.1 V (R.1.1 V s)) - Q.1.1 V (P.1.1 V (R.1.1 V s)) -
          R.1.1 V (P.1.1 V (Q.1.1 V s) - Q.1.1 V (P.1.1 V s))) +
        (Q.1.1 V (P.1.1 V (R.1.1 V s) - R.1.1 V (P.1.1 V s)) -
          (P.1.1 V (R.1.1 V (Q.1.1 V s)) - R.1.1 V (P.1.1 V (Q.1.1 V s))))
    simp only [map_sub]
    abel))

/-- A vector field acts on the functions on its open. -/
instance vectorFieldsLieRingModule : LieRingModule (vectorFields X U) Γ(X.left, U) where
  bracket P a := vectorFieldApply P a
  add_lie _ _ _ := rfl
  lie_add P a b := map_add (vectorFieldApply P) a b
  leibniz_lie P Q a := by
    change P.1.1 ⟨U, le_rfl⟩ (Q.1.1 ⟨U, le_rfl⟩ a) =
      (P.1.1 ⟨U, le_rfl⟩ (Q.1.1 ⟨U, le_rfl⟩ a) - Q.1.1 ⟨U, le_rfl⟩ (P.1.1 ⟨U, le_rfl⟩ a)) +
        Q.1.1 ⟨U, le_rfl⟩ (P.1.1 ⟨U, le_rfl⟩ a)
    abel

variable {U}

lemma vectorFields_lie_apply (P : vectorFields X U) (a : Γ(X.left, U)) :
    ⁅P, a⁆ = vectorFieldApply P a := rfl

/-- The vector fields on an open are a Lie–Rinehart ring over the functions. -/
instance vectorFieldsLieRinehartRing :
    LieRinehartRing Γ(X.left, U) (vectorFields X U) where
  lie_smul_eq_mul' a b P :=
    congrArg (· * P.1.1 ⟨U, le_rfl⟩ b) (restrictSections_self X U a)
  leibniz_mul_right' P a b := by
    rw [vectorFields_lie_apply, vectorFieldApply_mul, smul_eq_mul]
    simp only [vectorFields_lie_apply]
    ring
  leibniz_smul_right' P Q a := vectorFieldBracket_smul P Q a

lemma restrictVectorField_lie {U' : X.left.Opens} (h : U' ≤ U) (P Q : vectorFields X U) :
    restrictVectorField h ⁅P, Q⁆ = ⁅restrictVectorField h P, restrictVectorField h Q⁆ :=
  restrictVectorField_bracket h P Q

/-- The ring identity `v a = v(a) + a v` for a vector field `v` and a function `a`. -/
lemma vectorField_mul_mulOn (P : vectorFields X U) (a : Γ(X.left, U)) :
    P.1 * mulOn X U a = mulOn X U (vectorFieldApply P a) + mulOn X U a * P.1 :=
  Subtype.ext (funext fun V => LinearMap.ext fun s => by
    change P.1.1 V (restrictSections X V.2 a * s) =
      restrictSections X V.2 (vectorFieldApply P a) * s + restrictSections X V.2 a * P.1.1 V s
    rw [P.2 V, vectorFieldApply, P.1.2.1 ⟨U, le_rfl⟩ V V.2 a]
    ring)

section DModule

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The covariant derivative of a section of a left `D_X`-module along a vector field. -/
abbrev vectorFieldSMul (P : vectorFields X U) (m : DSections M U) : DSections M U :=
  operatorSMul M P.1 m

lemma vectorFieldSMul_functionSMul (P : vectorFields X U) (a : Γ(X.left, U))
    (m : DSections M U) :
    vectorFieldSMul M P (functionSMul M a m) =
      functionSMul M (vectorFieldApply P a) m + functionSMul M a (vectorFieldSMul M P m) := by
  have h := congrArg (fun R : differentialOperatorsOn X U => operatorSMul M R m)
    (vectorField_mul_mulOn P a)
  have hD := (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U))
    (β := M.val.obj (op U)) P.1 (mulOn X U a) m).symm.trans h
  exact hD.trans ((add_smul (R := (differentialOperatorSheaf X).obj.obj (op U))
    (M := M.val.obj (op U)) (mulOn X U (vectorFieldApply P a)) (mulOn X U a * P.1) m).trans
    (congrArg (operatorSMul M (mulOn X U (vectorFieldApply P a)) m + ·)
      (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U))
        (β := M.val.obj (op U)) (mulOn X U a) P.1 m)))

lemma vectorFieldSMul_smul (a : Γ(X.left, U)) (P : vectorFields X U) (m : DSections M U) :
    vectorFieldSMul M (a • P) m = functionSMul M a (vectorFieldSMul M P m) :=
  mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) _ _ _

end DModule

end ClassicalLanglands
