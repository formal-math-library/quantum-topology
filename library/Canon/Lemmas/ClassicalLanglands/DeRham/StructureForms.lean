import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedForms
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeAffine
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsChart

/-!
# Forms with values in the structure module on an open with coordinates

On an affine open with coordinates the forms with values in `O_X`, seen as a D-module, are the
alternating forms on the vector fields with values in functions, and the de Rham differential is
that of the Lie–Rinehart ring of vector fields.

## Main results

* `ClassicalLanglands.functionForm`: the bijection.
* `ClassicalLanglands.functionForm_dForm`: compatibility with the differentials.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra isFlatConnection_functions

-- on a domain over itself the functions act through the base
attribute [local instance high]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatLeftSchemePresheafOpOpensPullSections

/-- The underlying module of `O_X` as a D-module. -/
abbrev structureValues (X : Over (Spec (CommRingCat.of k))) : X.left.Modules :=
  (forgetAction X).obj (structureModule X)

/-- A function on an open as a value of forms. -/
def functionValue (B : X.left.Opens) :
    PullSections (𝟙 X) (structureValues X) (selfDomain B).le_preimage ≃ₗ[Γ(X.left, B)]
      Γ(X.left, B) where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a s := by
    change restrictSections X le_rfl (pullSection (𝟙 X) (selfDomain B).le_preimage a) *
      (show Γ(X.left, B) from s) = a * (show Γ(X.left, B) from s)
    rw [restrictSections_self, pullSection_id, restrictSections_self]

variable {B : X.left.Opens} {j : ℕ}

/-- The alternating form of a form on an open. -/
def functionForm (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    vectorFields X B [⋀^Fin j]→ₗ[Γ(X.left, B)] Γ(X.left, B) :=
  (functionValue B).toLinearMap.compAlternatingMap η.chartEval

/-- The alternating form is additive. -/
theorem functionForm_add (η η' : RelativeForm (𝟙 X) (structureValues X) j B) :
    functionForm (η + η') = functionForm η + functionForm η' :=
  AlternatingMap.ext fun v => map_add (functionValue B) (η.chartEval v) (η'.chartEval v)

/-- The value of the alternating form. -/
theorem functionForm_apply (η : RelativeForm (𝟙 X) (structureValues X) j B)
    (v : Fin j → vectorFields X B) :
    functionForm η v = functionValue B (η.chartEval v) :=
  rfl

/-- The alternating form is linear over the functions. -/
theorem functionForm_smul (a : Γ(X.left, B)) (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    functionForm (a • η) = a • functionForm η :=
  AlternatingMap.ext fun v => by
    refine (congrArg (functionValue B) ((RelativeForm.smul_eval a η (selfDomain B) v).trans
      (Eq.trans ?_ (pullSections_smul_def (selfDomain B).le_preimage a (η.chartEval v)).symm))).trans
        ((functionValue B).map_smul a (η.chartEval v))
    congr 1

/-- On an affine open with coordinates forms are alternating forms. -/
theorem bijective_functionForm [CharZero k] {n : ℕ} (hB : IsAffineOpen B)
    (c : CoordinateSystem k Γ(X.left, B) (Fin n)) :
    Function.Bijective (functionForm (X := X) (B := B) (j := j)) := by
  have h := RelativeForm.bijective_chartEval (N := structureValues X) (i := j) (W := B) hB c le_rfl
  refine ⟨fun η η' e => h.1 (AlternatingMap.ext fun v =>
    (functionValue B).injective (DFunLike.congr_fun e v)), fun θ => ?_⟩
  obtain ⟨η, hη⟩ := h.2 ((functionValue B).symm.toLinearMap.compAlternatingMap θ)
  exact ⟨η, AlternatingMap.ext fun v => (congrArg (functionValue B) (DFunLike.congr_fun hη v)).trans
    ((functionValue B).apply_symm_apply (θ v))⟩

/-- The alternating form of a restriction. -/
theorem functionForm_restrict {B' : X.left.Opens} (h : B' ≤ B)
    (η : RelativeForm (𝟙 X) (structureValues X) j B) (v : Fin j → vectorFields X B) :
    functionForm (RelativeForm.restrict h η) (fun i => restrictVectorField h (v i)) =
      restrictSections X h (functionForm η v) :=
  RelativeForm.chartEval_restrict h η v

/-- **The differential is that of the Lie–Rinehart ring of vector fields.** -/
theorem functionForm_dForm (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    functionForm (dForm (structureModule X) j B η) = DeRhamForm.diff j (functionForm η) := by
  let D := selfDomain B
  let C := tautologicalConnection (structureModule X)
  let : LieRingModule (vectorFields X B) (PullSections (𝟙 X) (structureValues X) D.le_preimage) :=
    C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, B) (vectorFields X B)
      (PullSections (𝟙 X) (structureValues X) D.le_preimage) :=
    C.isFlatConnection D.le_preimage
  refine AlternatingMap.ext fun v => ?_
  refine DeRhamForm.diff_map (functionValue B).toAddMonoidHom id (fun _ _ => rfl) (fun P s => ?_)
    j (η.eval D) (functionForm η) (fun _ => rfl) v
  exact congrArg (fun R : vectorFields X B => vectorFieldApply R (functionValue B s))
    (Subtype.ext (Subtype.ext (funext fun _ => rfl)) :
      restrictVectorField (le_rfl : B ≤ B) P = P)

end ClassicalLanglands

end
