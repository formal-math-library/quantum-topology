/-
The tensor cells used for actions are natural in 2-cells.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.IdInverse
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# Naturality of the cells of a tensor product

The interchange and the associator of a tensor product commute with 2-cells in their 1-cells.

## Main results

* `Push.tensorInterchange_natural`, `Push.assocNat_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Push

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B}

/-- Tensoring pairs of cells commutes with the tensorator. -/
@[reassoc]
theorem tensorMap₂_tensorator_inv {a b c a' b' c' : B} {f g : a ⟶ b} {h k : b ⟶ c}
    {f' g' : a' ⟶ b'} {h' k' : b' ⟶ c'}
    (η : f ⟶ g) (θ : h ⟶ k) (η' : f' ⟶ g') (θ' : h' ⟶ k') :
    tensorMap₂ S.tensor (η ▷ h ≫ g ◁ θ) (η' ▷ h' ≫ g' ◁ θ') ≫
        (tensorator S.tensor g k g' k').inv =
      (tensorator S.tensor f h f' h').inv ≫
        (tensorMap₂ S.tensor η η' ▷ S.tensor.map (h ×ₘ h') ≫
          S.tensor.map (g ×ₘ g') ◁ tensorMap₂ S.tensor θ θ') := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact tensorator_naturality S.tensor η θ η' θ'

/-- The interchange commutes with 2-cells. -/
@[reassoc]
theorem tensorInterchange_natural {P P' Q Q' : B} {f f' : P ⟶ P'} {g g' : Q ⟶ Q'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorMap₂ S.tensor η (𝟙 (𝟙 Q)) ▷ S.tensorHom (𝟙 P') g ≫
        S.tensorHom f' (𝟙 Q) ◁ tensorMap₂ S.tensor (𝟙 (𝟙 P')) θ) ≫
          (S.tensorInterchange f' g').hom =
      (S.tensorInterchange f g).hom ≫
        (tensorMap₂ S.tensor (𝟙 (𝟙 P)) θ ▷ S.tensorHom f (𝟙 Q') ≫
          S.tensorHom (𝟙 P) g' ◁ tensorMap₂ S.tensor η (𝟙 (𝟙 Q'))) := by
  have h₁ := tensorator_naturality S.tensor η (𝟙 (𝟙 P')) (𝟙 (𝟙 Q)) θ
  have h₂ := tensorMap₂_tensorator_inv (S := S) (𝟙 (𝟙 P)) η θ (𝟙 (𝟙 Q'))
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at h₁ h₂
  have hm : tensorMap₂ S.tensor (η ▷ 𝟙 P') (𝟙 Q ◁ θ) ≫
        tensorMap₂ S.tensor ((ρ_ f').hom ≫ (λ_ f').inv) ((λ_ g').hom ≫ (ρ_ g').inv) =
      tensorMap₂ S.tensor ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ g).hom ≫ (ρ_ g).inv) ≫
        tensorMap₂ S.tensor (𝟙 P ◁ η) (θ ▷ 𝟙 Q') := by
    rw [← tensorMap₂_comp, ← tensorMap₂_comp]
    simp
  simp only [TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom,
    TensorAssociator.tensorHomIso, Category.assoc]
  refine Eq.trans (by simpa only [Category.assoc] using ((reassoc_of% h₁) _).symm) ?_
  refine congrArg ((tensorator S.tensor f (𝟙 P') (𝟙 Q) g).hom ≫ ·) ?_
  refine Eq.trans ((reassoc_of% hm) _) ?_
  exact congrArg (_ ≫ ·) h₂

/-- The naturality cell of the associator commutes with 2-cells. -/
@[reassoc]
theorem assocNat_natural {X Y Z X' Y' Z' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'}
    (η : f ⟶ f') (θ : g ⟶ g') (κ : h ⟶ h') :
    tensorMap₂ S.tensor (tensorMap₂ S.tensor η θ) κ ▷ S.assocApp X' Y' Z' ≫
        (S.assocNat f' g' h').hom =
      (S.assocNat f g h).hom ≫
        S.assocApp X Y Z ◁ tensorMap₂ S.tensor η (tensorMap₂ S.tensor θ κ) :=
  S.associator.hom.naturality_naturality
    (show ((f ×ₘ g) ×ₘ h : ((X, Y), Z) ⟶ ((X', Y'), Z')) ⟶ ((f' ×ₘ g') ×ₘ h') from
      (η ×ₘ θ) ×ₘ κ)

end BordismPresentation.Push
