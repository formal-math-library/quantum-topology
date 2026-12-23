import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.ClassicalLanglands.DeRham.StructureForms
import Canon.Lemmas.FurtherNotions.LanglandsTests.CartanFormula

/-!
# Forms of degree one by their values on vector fields

A form of degree one with values in a left `D_X`-module `M` is given by linear maps from the vector
fields on each open to the sections of `M`, compatible with restriction. It is closed if these maps
send the commutator of `v` and `w` to `v ψ(w) - w ψ(v)`.

A vector field is an operator that kills `1`, so `v ↦ v` is a closed form with values in the
operators that kill `1`. In `D_X` it is the differential of the operator `1`.

## Main definitions

* `ClassicalLanglands.fieldForm`: the form `v ↦ v`.

## Main results

* `ClassicalLanglands.dForm_operatorOne`: it is the differential of the operator `1`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

section LieRinehart

universe v w

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- The differential of a one-form on two vectors. -/
theorem DeRhamForm.diff_one (θ : L [⋀^Fin 1]→ₗ[A] N) (v : Fin 2 → L) :
    DeRhamForm.diff 1 θ v =
      ⁅v 0, θ fun _ => v 1⁆ - ⁅v 1, θ fun _ => v 0⁆ - θ fun _ => ⁅v 0, v 1⁆ := by
  obtain ⟨x, w, rfl⟩ : ∃ y w, Matrix.vecCons y w = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
  have h1 : (fun _ => w 0 : Fin 1 → L) = w := funext fun j => by rw [Subsingleton.elim j 0]
  have h2 : ∀ y : L, (fun _ => y : Fin 1 → L) = Matrix.vecCons y ![] := fun y =>
    funext fun j => by rw [Subsingleton.elim j 0]; rfl
  have h := FurtherNotions.LanglandsTests.diff_vecCons (p := 0) x θ w
  rw [Fin.sum_univ_one, FurtherNotions.LanglandsTests.diff_zero_apply] at h
  refine h.trans ?_
  change _ = ⁅x, θ fun _ => w 0⁆ - ⁅w 0, θ fun _ => x⁆ - θ fun _ => ⁅x, w 0⁆
  rw [h1, h2 x, h2 ⁅x, w 0⁆, Subsingleton.elim ((0 : Fin 1).removeNth w) ![]]
  simp only [Fin.val_zero, pow_zero, one_smul, AlternatingMap.curryLeft_apply_apply]
  abel

end LieRinehart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- The differential of a form of degree one on two vector fields. -/
theorem eval_dForm_one (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) 1 W)
    (D : FormDomain (𝟙 X) W) (v : Fin 2 → vectorFields X D.base) :
    (dForm M 1 W η).eval D v =
      (tautologicalConnection M).act D.le_preimage (v 0) (η.eval D fun _ => v 1) -
        (tautologicalConnection M).act D.le_preimage (v 1) (η.eval D fun _ => v 0) -
          (show Γ((forgetAction X).obj M, D.dom) from η.eval D fun _ => ⁅v 0, v 1⁆) := by
  let : LieRingModule (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) :=
    (tautologicalConnection M).lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) :=
    (tautologicalConnection M).isFlatConnection D.le_preimage
  exact DeRhamForm.diff_one (η.eval D) v

section Values

variable (ψ : ∀ V : X.left.Opens, V ≤ W → vectorFields X V →+ DSections M V)
  (hψ : ∀ (V : X.left.Opens) (h : V ≤ W) (a : Γ(X.left, V)) (P : vectorFields X V),
    ψ V h (a • P) = functionSMul M a (ψ V h P))

/-- The values on the vector fields over one open. -/
def valuesFormAt (D : FormDomain (𝟙 X) W) : vectorFields X D.base →ₗ[Γ(X.left, D.base)]
    PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage where
  toFun P := ψ D.dom D.le (restrictVectorField D.le_preimage P)
  map_add' P Q := (congrArg (ψ D.dom D.le) (Subtype.ext (map_add (restrictOperators X
    D.le_preimage) P.1 Q.1))).trans (map_add (ψ D.dom D.le) _ _)
  map_smul' a P := by
    refine (congrArg (ψ D.dom D.le) (ConnectionAlong.restrictVectorField_smul D.le_preimage a
      P)).trans ((hψ _ _ _ _).trans ?_)
    exact congrArg (fun b : Γ(X.left, D.dom) => functionSMul M b (ψ D.dom D.le
      (restrictVectorField D.le_preimage P))) (pullSection_id D.le_preimage a).symm

variable (hr : ∀ (V V' : X.left.Opens) (h : V ≤ W) (h' : V' ≤ V) (P : vectorFields X V),
    restrictDSection M h' (ψ V h P) = ψ V' (h'.trans h) (restrictVectorField h' P))

/-- The form of degree one with given values on vector fields. -/
def valuesForm : RelativeForm (𝟙 X) ((forgetAction X).obj M) 1 W :=
  ⟨fun D => AlternatingMap.ofSubsingleton Γ(X.left, D.base) (vectorFields X D.base)
      (PullSections (𝟙 X) ((forgetAction X).obj M) D.le_preimage) (0 : Fin 1)
        (valuesFormAt ψ hψ D),
    fun D D' _ hd v => hr D.dom D'.dom D.le hd (restrictVectorField D.le_preimage (v 0))⟩

/-- The form is closed if the values on commutators are those of the connection. -/
theorem dForm_valuesForm (hc : ∀ (V : X.left.Opens) (h : V ≤ W) (P Q : vectorFields X V),
      ψ V h ⁅P, Q⁆ = vectorFieldSMul M P (ψ V h Q) - vectorFieldSMul M Q (ψ V h P)) :
    dForm M 1 W (valuesForm ψ hψ hr) = 0 := by
  refine RelativeForm.ext fun D v => (eval_dForm_one _ D v).trans (sub_eq_zero.2 (Eq.symm ?_))
  exact (congrArg (ψ D.dom D.le) (restrictVectorField_lie D.le_preimage (v 0) (v 1))).trans
    (hc _ _ _ _)

end Values

/-- A vector field kills the function `1`. -/
theorem vectorField_apply_one {U : X.left.Opens} (P : vectorFields X U)
    (V : {V : X.left.Opens // V ≤ U}) : P.1.1 V 1 = 0 := by
  simpa using P.2 V 1 1

/-- The vector fields among the operators that kill `1`. -/
def fieldOperator (V : X.left.Opens) : vectorFields X V →+ DSections (augmentationIdeal X) V :=
  AddMonoidHom.mk' (fun P => (⟨P.1, fun U => vectorField_apply_one P U⟩ : augmentationSections X V))
    fun _ _ => rfl

variable (X W) in
/-- The form `v ↦ v` with values in the operators that kill `1`. -/
def fieldForm : RelativeForm (𝟙 X) ((forgetAction X).obj (augmentationIdeal X)) 1 W :=
  valuesForm (fun V _ => fieldOperator V) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- It is closed. -/
theorem dForm_fieldForm : dForm (augmentationIdeal X) 1 W (fieldForm X W) = 0 :=
  dForm_valuesForm _ _ _ fun _ _ _ _ => rfl

variable (X W) in
/-- The operator `1` as a form of degree zero. -/
def operatorOne : RelativeForm (𝟙 X)
    ((forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))) 0 W :=
  RelativeForm.constForm (show DSections (SheafOfModules.unit (differentialOperatorSheaf X)) W from
    (1 : differentialOperatorsOn X W))

/-- The differential of the operator `1` is the form `v ↦ v`. -/
theorem dForm_operatorOne :
    dForm _ 0 W (operatorOne X W) =
      RelativeForm.mapValues ((forgetAction X).map (augmentationInclusion X)) (fieldForm X W) :=
  RelativeForm.ext fun D v => (eval_dForm_zero _ D v).trans
    (mul_one (restrictOperators X (show D.dom ≤ D.base from D.le_preimage) (v 0).1))

end ClassicalLanglands

end
