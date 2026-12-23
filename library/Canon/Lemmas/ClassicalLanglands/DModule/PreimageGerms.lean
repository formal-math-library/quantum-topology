/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AdaptedCover
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictionStalk

/-!
# Germs of operators at the points of another scheme

For `j : Z ⟶ X` an operator of `X` gives its germs at the points of `Z`, a section of `j⁻¹D_X`.

## Main definitions

* `ClassicalLanglands.preimageGerms`: the germs of an operator.
* `ClassicalLanglands.functionGerms`: those of a family of functions.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

open SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} (j : Z ⟶ X)

/-- The germs at the points of `W` of an operator of `X`. -/
def preimageGerms {V : X.left.Opens} {W : Z.left.Opens} (h : W ≤ j.left ⁻¹ᵁ V) :
    differentialOperatorsOn X V →+*
      germSubring j.left.base (differentialOperatorSheaf X).obj W :=
  toGerms (f := j.left.base) (P := (differentialOperatorSheaf X).obj) h

/-- The germs of a restricted operator are its germs. -/
theorem preimageGerms_restrict {V V' : X.left.Opens} (h : V' ≤ V) {W : Z.left.Opens}
    (hW : W ≤ j.left ⁻¹ᵁ V') (P : differentialOperatorsOn X V) :
    preimageGerms j hW (restrictOperators X h P) =
      preimageGerms j (hW.trans (j.left.preimage_mono h)) P :=
  Subtype.ext (funext fun z => TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf X).obj
    (homOfLE h) (j.left z.1) (hW z.2) P)

/-- Functions as sections of `j⁻¹D_X` on the preimage. -/
abbrev functionGerms {U : X.left.Opens} {d : ℕ} (h : Fin d → Γ(X.left, U)) :
    Fin d → (inverseImageRing j.left.base (differentialOperatorSheaf X).obj).obj.obj
      (op (j.left ⁻¹ᵁ U)) :=
  pullSections (f := j.left.base) (R := differentialOperatorSheaf X) (le_refl (j.left ⁻¹ᵁ U))
    fun l => mulOn X U (h l)

end ClassicalLanglands
