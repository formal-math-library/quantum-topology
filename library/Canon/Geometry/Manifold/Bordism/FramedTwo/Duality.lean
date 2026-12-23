import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Canon.Geometry.Manifold.Bordism.FramedTwo


universe w v u

open Matrix unitInterval Real CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

def Braiding.transpose {S : TensorAssociator M} (β : Braiding S) (U : TensorUnit S)
    {X₀ X₀' X₁ X₁' : M} (cap₀ : U.unit ⟶ S.tensorObj X₀' X₀) (cup₁ : S.tensorObj X₁' X₁ ⟶ U.unit)
    (s : X₀' ⟶ X₁') : X₁ ⟶ X₀ :=
  @id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ≫ S.tensorHom cap₀ (𝟙 X₁) ≫
    S.assocApp X₀' X₀ X₁ ≫ S.tensorHom s (β.bApp X₀ X₁) ≫ S.assocInvApp X₁' X₁ X₀ ≫
      S.tensorHom cup₁ (𝟙 X₀) ≫ U.lApp X₀

end CategoryTheory.Bicategory
