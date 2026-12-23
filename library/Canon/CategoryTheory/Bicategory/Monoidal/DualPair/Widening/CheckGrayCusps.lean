import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict

universe w v u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

/-- In a monoidal bicategory `M` on a strict 2-category whose structure is a Gray monoid, there
is a dual pair `⟨A, A#⟩_d` with `left = A` and `right = A#` if and only if there are 1-cells
`e : A ⊗ A# ⟶ I` and `i : I ⟶ A# ⊗ A` with an invertible 2-cell `(e ⊗ A) ∘ (A ⊗ i) ≅ 1_A` and an
invertible 2-cell `1_{A#} ≅ (A# ⊗ e) ∘ (i ⊗ A#)`; the composites pass through the equal objects
`A = A ⊗ I`, `A ⊗ (A# ⊗ A) = (A ⊗ A#) ⊗ A`, `I ⊗ A = A` (and the like for `A#`) by `eqToHom`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.1.5.
Catalogue: qt-def-dualizable-object. -/
theorem exists_dualPair_iff_grayCusps {B : Type u₁} [Bicategory.{w, v} B] [Bicategory.Strict B]
    (M : MonoidalBicategory B)
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors) (A A' : B) :
    (∃ P : M.DualPair, P.left = A ∧ P.right = A') ↔
      ∃ (e : M.tensorObj A A' ⟶ M.tensorUnit.unit) (i : M.tensorUnit.unit ⟶ M.tensorObj A' A),
        Nonempty (eqToHom (hG.tensorObj_unit_right A).symm ≫ M.tensorHom (𝟙 A) i ≫
            eqToHom (hG.tensorObj_assoc A A' A).symm ≫ M.tensorHom e (𝟙 A) ≫
            eqToHom (hG.tensorObj_unit_left A) ≅ 𝟙 A) ∧
        Nonempty (𝟙 A' ≅ eqToHom (hG.tensorObj_unit_left A').symm ≫ M.tensorHom i (𝟙 A') ≫
            eqToHom (hG.tensorObj_assoc A' A A') ≫ M.tensorHom (𝟙 A') e ≫
            eqToHom (hG.tensorObj_unit_right A')) := by
  have hL : ∀ (e : M.tensorObj A A' ⟶ M.tensorUnit.unit)
      (i : M.tensorUnit.unit ⟶ M.tensorObj A' A), M.leftCuspPath e i =
        eqToHom (hG.tensorObj_unit_right A).symm ≫ M.tensorHom (𝟙 A) i ≫
          eqToHom (hG.tensorObj_assoc A A' A).symm ≫ M.tensorHom e (𝟙 A) ≫
          eqToHom (hG.tensorObj_unit_left A) := by
    intro e i
    simp only [leftCuspPath, id, hG.rInvApp, hG.assocInvApp, hG.lApp]
  have hR : ∀ (e : M.tensorObj A A' ⟶ M.tensorUnit.unit)
      (i : M.tensorUnit.unit ⟶ M.tensorObj A' A), M.rightCuspPath e i =
        eqToHom (hG.tensorObj_unit_left A').symm ≫ M.tensorHom i (𝟙 A') ≫
          eqToHom (hG.tensorObj_assoc A' A A') ≫ M.tensorHom (𝟙 A') e ≫
          eqToHom (hG.tensorObj_unit_right A') := by
    intro e i
    simp only [rightCuspPath, id, hG.lInvApp, hG.assocApp, hG.rApp]
  constructor
  · rintro ⟨P, rfl, rfl⟩
    exact ⟨P.ev, P.coev, ⟨eqToIso (hL P.ev P.coev).symm ≪≫ P.cuspLeft⟩,
      ⟨P.cuspRight.symm ≪≫ eqToIso (hR P.ev P.coev)⟩⟩
  · rintro ⟨e, i, ⟨α⟩, ⟨β⟩⟩
    exact ⟨⟨A, A', e, i, eqToIso (hL e i) ≪≫ α, eqToIso (hR e i) ≪≫ β.symm⟩, rfl, rfl⟩

end CategoryTheory.Bicategory.MonoidalBicategory
