/-
The degrees of the 2-unitors in the form of Schommer-Pries's Table 2.5.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Constants

/-!
# The right unitor read as `A ⟶ A ⊗ 1`

Schommer-Pries's Table 2.5 has the right unitor in the direction `A ⟶ A ⊗ 1`. The 2-unitors `μ` and
`ρ` in this form are mates of those of the monoidal bicategory, of the same degrees.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

variable (N : SymMonBicat.{w, v, u₁}) [UnitorMark N.monoidal.tensorUnit] (A B : N.carrier)
  [Pointed N.monoidal.tensorUnit.unit A] [Pointed N.monoidal.tensorUnit.unit B]

/-- The 1-cell `A ⟶ A ⊗ 1` is marked. -/
instance markedRightUnitorInv : Marked N.monoidal.tensorUnit.unit (N.rightUnitorInvApp A) :=
  markedRightInv A

/-- The counit of the right unitor at `A`. -/
abbrev rightCounit : N.rightUnitorInvApp A ≫ N.monoidal.tensorUnit.rApp A ≅ 𝟙 A :=
  N.monoidal.tensorUnit.rCounitIso A

/-- The unit of the right unitor at `A`, inverted. -/
abbrev rightUnit : N.monoidal.tensorUnit.rApp A ≫ N.rightUnitorInvApp A ≅
    𝟙 (N.monoidal.tensorObj A N.monoidal.tensorUnit.unit) :=
  N.monoidal.tensorUnit.rUnitIso A

@[simp] theorem deg_rightCounit_hom : deg N.monoidal.tensorUnit.unit (rightCounit N A).hom = 1 :=
  deg_rCounitIso_hom A

@[simp] theorem deg_rightCounit_inv : deg N.monoidal.tensorUnit.unit (rightCounit N A).inv = 1 :=
  deg_inv_eq_one (deg_rCounitIso_hom A)

@[simp] theorem deg_rightUnit_hom : deg N.monoidal.tensorUnit.unit (rightUnit N A).hom = 1 :=
  deg_rUnitIso_hom A

variable [AssocMark N.monoidal.tensorUnit]

/-- The degree of the middle 2-unitor in the form of Table 2.5. -/
theorem deg_middleUnitorIso_hom :
    deg N.monoidal.tensorUnit.unit (N.middleUnitorIso A B).hom =
      ((degMu N.monoidal.tensorUnit N.monoidal.twoUnitors)⁻¹ :
        (Scalar N.monoidal.tensorUnit.unit)ˣ) := by
  change deg N.monoidal.tensorUnit.unit (whiskerLeftIso _ (N.monoidal.twoUnitors.middleApp A B) ≪≫
    tensorator N.monoidal.tensor (N.rightUnitorInvApp A) (N.monoidal.tensorUnit.rApp A) (𝟙 B)
      (𝟙 B) ≪≫
    N.monoidal.tensorHomIso (rightCounit N A) (λ_ (𝟙 B)) ≪≫ N.monoidal.tensorIdIso A B).hom = _
  simp

/-- The degree of the right 2-unitor in the form of Table 2.5. -/
theorem deg_rightUnitorIso₂_hom :
    deg N.monoidal.tensorUnit.unit (N.rightUnitorIso₂ A B).hom =
      degRho N.monoidal.tensorUnit N.monoidal.twoUnitors := by
  change deg N.monoidal.tensorUnit.unit ((λ_ _).symm ≪≫
    whiskerRightIso (rightCounit N (N.monoidal.tensorObj A B)).symm
      (N.monoidal.tensorHom (𝟙 A) (N.rightUnitorInvApp B)) ≪≫
    whiskerRightIso (whiskerLeftIso (N.rightUnitorInvApp (N.monoidal.tensorObj A B))
      (N.monoidal.twoUnitors.rightApp A B).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (N.rightUnitorInvApp (N.monoidal.tensorObj A B)) (α_ _ _ _ ≪≫
      whiskerLeftIso _ (tensorator N.monoidal.tensor (𝟙 A) (𝟙 A) (N.monoidal.tensorUnit.rApp B)
          (N.rightUnitorInvApp B) ≪≫
        N.monoidal.tensorHomIso (λ_ (𝟙 A)) (rightUnit N B) ≪≫
        N.monoidal.tensorIdIso A (N.monoidal.tensorObj B N.monoidal.tensorUnit.unit)) ≪≫
      ρ_ _)).hom = _
  simp

end ComplementaryLemmas.UnitCoherence
