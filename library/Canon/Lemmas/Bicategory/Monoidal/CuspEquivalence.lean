/-
Dual pairs from cusps that are equivalences.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange

/-!
# Cusps that are equivalences

An evaluation and a coevaluation whose two cusp composites are equivalences give a dual pair:
composing the coevaluation with an inverse of the left cusp makes the left cusp an identity, and
the evaluation then detects the identity, the right cusp being an equivalence.

* `CategoryTheory.Bicategory.MonoidalBicategory.leftPathComp`,
  `CategoryTheory.Bicategory.MonoidalBicategory.rightPathComp`: the composites are natural.
* `CategoryTheory.Bicategory.MonoidalBicategory.exists_dualPair_of_isEquivalence`: the dual pair.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.MonoidalBicategory

open TensorAssociator TensorUnit TwoUnitors

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- Composing the coevaluation with a 1-morphism composes the left composite with it. -/
def leftPathComp {X R Y Y' : B} (e : M.tensorObj X R ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj R Y) (g : Y ⟶ Y') :
    M.leftPath e (c ≫ M.tensorHom (𝟙 R) g) ≅ M.leftPath e c ≫ g :=
  whiskerLeftIso (M.rInv X) (whiskerRightIso (M.compLeftId X c (M.tensorHom (𝟙 R) g)).symm _) ≪⊗≫
    whiskerLeftIso (M.rInv X ≫ M.tensorHom (𝟙 X) c) (whiskerRightIso
      (M.assocInvNat (𝟙 X) (𝟙 R) g)
      (M.tensorHom e (𝟙 Y') ≫ M.tensorUnit.lApp Y')) ≪⊗≫
    whiskerLeftIso (M.rInv X ≫ M.tensorHom (𝟙 X) c ≫ M.assocInvApp X R Y) (whiskerRightIso
      (whiskerRightIso (M.tensorHomIso (M.tensorIdIso X R) (Iso.refl g))
          (M.tensorHom e (𝟙 Y')) ≪≫
        M.interchange' e g ≪≫ (M.interchange e g).symm)
      (M.tensorUnit.lApp Y')) ≪⊗≫
    whiskerLeftIso (M.rInv X ≫ M.tensorHom (𝟙 X) c ≫ M.assocInvApp X R Y ≫
      M.tensorHom e (𝟙 Y)) (M.tensorUnit.lNat g) ≪⊗≫
    Iso.refl ((M.rInv X ≫ M.tensorHom (𝟙 X) c ≫ M.assocInvApp X R Y ≫ M.tensorHom e (𝟙 Y) ≫
      M.tensorUnit.lApp Y) ≫ g)

/-- Composing the evaluation with a 1-morphism on the right factor composes the right composite
with it. -/
def rightPathComp {L R R' S : B} (e : M.tensorObj L R' ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj S L) (g : R ⟶ R') :
    M.rightPath (M.tensorHom (𝟙 L) g ≫ e) c ≅ g ≫ M.rightPath e c :=
  whiskerLeftIso (M.lInv R) (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
      (M.compLeftId S (M.tensorHom (𝟙 L) g) e).symm _))) ≪⊗≫
    whiskerLeftIso (M.lInv R ≫ M.tensorHom c (𝟙 R)) (whiskerRightIso
      ((M.assocNat (𝟙 S) (𝟙 L) g).symm ≪≫
        whiskerRightIso (M.tensorHomIso (M.tensorIdIso S L) (Iso.refl g)) _)
      (M.tensorHom (𝟙 S) e ≫ M.tensorUnit.rApp S)) ≪⊗≫
    whiskerLeftIso (M.lInv R) (whiskerRightIso
      (M.interchange c g ≪≫ (M.interchange' c g).symm)
      (M.assocApp S L R' ≫ M.tensorHom (𝟙 S) e ≫ M.tensorUnit.rApp S)) ≪⊗≫
    whiskerRightIso (show M.lInv R ≫ M.tensorHom (𝟙 M.tensorUnit.unit) g ≅ g ≫ M.lInv R' from
        (M.unitorCells R R' g).2.2.2.2.1.symm)
      (M.tensorHom c (𝟙 R') ≫ M.assocApp S L R' ≫ M.tensorHom (𝟙 S) e ≫
        M.tensorUnit.rApp S) ≪⊗≫
    Iso.refl (g ≫ M.lInv R' ≫ M.tensorHom c (𝟙 R') ≫ M.assocApp S L R' ≫
      M.tensorHom (𝟙 S) e ≫ M.tensorUnit.rApp S)

/-- **Cusps that are equivalences give a dual pair.** -/
theorem exists_dualPair_of_isEquivalence {L R : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj R L) (hl : IsEquivalence (M.leftPath e c))
    (hr : IsEquivalence (M.rightPath e c)) :
    ∃ P : M.DualPair, P.left = L ∧ P.right = R := by
  obtain ⟨μ, ⟨η⟩, -⟩ := hl
  obtain ⟨ν, ⟨η'⟩, ⟨ε'⟩⟩ := hr
  let α : M.leftCuspPath e (c ≫ M.tensorHom (𝟙 R) μ) ≅ 𝟙 L := M.leftPathComp e c μ ≪≫ η.symm
  obtain ⟨β⟩ := M.nonempty_rightCusp_iso e (c ≫ M.tensorHom (𝟙 R) μ) M.unitorComparison α
    fun g ⟨j⟩ => ⟨(ρ_ g).symm ≪≫ whiskerLeftIso g η' ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((M.rightPathComp e c g).symm ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
          (M.tensorHomIso (Iso.refl (𝟙 R)) j) _)))) ν ≪≫ η'.symm⟩
  exact ⟨⟨L, R, e, c ≫ M.tensorHom (𝟙 R) μ, α, β⟩, rfl, rfl⟩

end CategoryTheory.Bicategory.MonoidalBicategory

end
