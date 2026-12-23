import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedForms
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsExtension

/-!
# The de Rham differential on forms with values in an extension from an open

Forms on `W` with values in `j_* j^* M` are forms on `D ⊓ W` with values in `M`, and the
differentials agree, vector fields acting on the extension through their restriction to `D`.

## Main results

* `ClassicalLanglands.formsExtendEquiv_dForm`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable {D W : X.left.Opens} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {j : ℕ}

/-- A vector field acts on a section of the extension through its restriction. -/
theorem extendedSections_act {U V : X.left.Opens} (h : V ≤ U) (P : vectorFields X U)
    (s : Γ(extendedValues D M, V)) :
    extendedSections D M V
        (tautologicalAct ((extendFromOpen D (differentialOperatorSheaf X)).obj M) h P s) =
      tautologicalAct M ((inf_le_right : D ⊓ V ≤ V).trans h) P (extendedSections D M V s) :=
  congrArg (fun R : vectorFields X (D ⊓ V) =>
      vectorFieldSMul M R (extendedSections D M V s : DSections M (D ⊓ V)))
    (restrictVectorField_trans h (inf_le_right : D ⊓ V ≤ V) P)

/-- The bijection commutes with the de Rham differentials. -/
theorem formsExtendEquiv_dForm (η : RelativeForm (𝟙 X) (extendedValues D M) j W) :
    formsExtendEquiv (dForm ((extendFromOpen D (differentialOperatorSheaf X)).obj M) j W η) =
      dForm M j (D ⊓ W) (formsExtendEquiv η) :=
  RelativeForm.ext fun E v =>
    (tautologicalConnection ((extendFromOpen D (differentialOperatorSheaf X)).obj M)).formDiffAt_map
      (tautologicalConnection M) j (E.map (inf_le_right : D ⊓ W ≤ W)) E
      (valuesOfExtended E).toAddMonoidHom id (fun _ _ => rfl)
      (fun P s => (congrArg (restrictModuleSection ((forgetAction X).obj M) _)
          (extendedSections_act (show E.dom ≤ E.base from E.le_preimage) P s)).trans
        ((tautologicalConnection M).act_map (V := D ⊓ E.dom)
          (inf_le_right.trans E.le_preimage) (le_inf (E.le.trans inf_le_left) le_rfl) P _))
      (η.eval (E.map inf_le_right)) ((formsExtendEquiv η).eval E) (fun _ => rfl) v

end ClassicalLanglands

end
