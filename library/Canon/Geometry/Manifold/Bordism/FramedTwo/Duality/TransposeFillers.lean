import Canon.Geometry.Manifold.Bordism.FramedTwo.Duality

/-!
# The unit and the counit of a transformation of field theories

Let `σ : Z₀ ⟶ Z₁` be a transformation of oriented 2-dimensional field theories.  The transpose of
`σ(pt₋)` is a 1-cell `σ̃ : Z₁(pt₊) ⟶ Z₀(pt₊)`.  The 2-cells of `σ` at the two elbows, together with
the images of the cusps, give 2-cells `ε : σ̃ ∘ σ(pt₊) ⟶ 1` and `η : 1 ⟶ σ(pt₊) ∘ σ̃`.

## Main definitions

* `CategoryTheory.Bicategory.TransposeFillers`: the 2-cells of `σ` at the elbows, and the cusps.
* `CategoryTheory.Bicategory.TransposeFillers.counit`: the 2-cell `ε`.
* `CategoryTheory.Bicategory.TransposeFillers.unit`: the 2-cell `η`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

open TensorAssociator

namespace TransposeFillers

/-- The naturality square of the inverse left unitor. -/
def lInvNat (U : CategoryTheory.TensorUnit S) {X Y : M} (f : X ⟶ Y) :
    f ≫ @id (Y ⟶ S.tensorObj U.unit Y) (U.leftUnitor.inv.app Y) ≅
      @id (X ⟶ S.tensorObj U.unit X) (U.leftUnitor.inv.app X) ≫ S.tensorHom (𝟙 U.unit) f :=
  U.leftUnitor.inv.naturality f

section Naturality

variable (β : Braiding S) (U : CategoryTheory.TensorUnit S) {X₀ X₀' X₁ X₁' : M}

/-- A 1-cell `f` moves along the transpose of `s` as far as the cup, where it is `s ⊗ f`. -/
def startNat (cap₀ : U.unit ⟶ S.tensorObj X₀' X₀) (s : X₀' ⟶ X₁') (f : X₀ ⟶ X₁) :=
  pasteNat (lInvNat U f) (pasteNat (S.tensorInterchange cap₀ f).symm
    (pasteNat (whiskerRightIso (S.tensorHomIso (S.tensorIdIso X₀' X₀).symm (Iso.refl f))
        (S.assocApp X₀' X₀ X₁) ≪≫ S.assocNat (𝟙 X₀') (𝟙 X₀) f)
      (pasteNat (S.tensorNat (Iso.refl (𝟙 X₀' ≫ s)) (β.bNat (𝟙 X₀) f))
        (S.assocInvNat s f (𝟙 X₀)))))

/-- The 1-cell `s ⊗ f` behind the cap moves along the transpose of `s` to its end, where it
is `f`. -/
def endNat (cup₁ : S.tensorObj X₁' X₁ ⟶ U.unit) (s : X₀' ⟶ X₁') (f : X₀ ⟶ X₁) :=
  pasteNat (S.assocNat s f (𝟙 X₁))
    (pasteNat (S.tensorNat (Iso.refl (s ≫ 𝟙 X₁')) (β.bNat f (𝟙 X₁)))
      (pasteNat (S.assocInvNat (𝟙 X₁') (𝟙 X₁) f ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso X₁' X₁) (Iso.refl f)))
        (pasteNat (S.tensorInterchange cup₁ f).symm (U.lNat f))))

end Naturality

end TransposeFillers

/-- The data of a transformation `σ : Z₀ ⟶ Z₁` of field theories from which the 2-cells `ε` and `η`
arise.  The theories have the values `X₀`, `X₁` at the positive point and `X₀'`, `X₁'` at the
negative one, and `cap₀`, `cup₀`, `cap₁`, `cup₁` at the elbows; `f` and `s` are the values of `σ` at
the positive and the negative point.  The data are the 2-cells of `σ` at the elbows, and the images
of the cusps, one for each theory.

Convention: as in `Braiding.transpose`, the strand that leaves an elbow is braided past the one that enters it, so the cusps are 2-cells between the transpose of an identity and the identity; the 2-cells need not be invertible, as for a lax transformation.
See more: schommer-pries-thesis-2d-extended-tqft p.250
See more: schommer-pries-thesis-2d-extended-tqft p.251 -/
structure TransposeFillers (β : Braiding S) (U : CategoryTheory.TensorUnit S) {X₀ X₀' X₁ X₁' : M}
    (cap₀ : U.unit ⟶ S.tensorObj X₀' X₀) (cup₀ : S.tensorObj X₀' X₀ ⟶ U.unit)
    (cap₁ : U.unit ⟶ S.tensorObj X₁' X₁) (cup₁ : S.tensorObj X₁' X₁ ⟶ U.unit)
    (f : X₀ ⟶ X₁) (s : X₀' ⟶ X₁') where
  /-- The 2-cell of `σ` at the elbow that ends in the empty set. -/
  cup : S.tensorHom s f ≫ cup₁ ⟶ cup₀
  /-- The 2-cell of `σ` at the elbow that starts at the empty set. -/
  cap : cap₁ ⟶ cap₀ ≫ S.tensorHom s f
  /-- The image of a cusp under `Z₀`. -/
  cusp₀ : β.transpose U cap₀ cup₀ (𝟙 X₀') ⟶ 𝟙 X₀
  /-- The image of a cusp under `Z₁`. -/
  cusp₁ : 𝟙 X₁ ⟶ β.transpose U cap₁ cup₁ (𝟙 X₁')

namespace TransposeFillers

variable {β : Braiding S} {U : CategoryTheory.TensorUnit S} {X₀ X₀' X₁ X₁' : M}
  {cap₀ : U.unit ⟶ S.tensorObj X₀' X₀} {cup₀ : S.tensorObj X₀' X₀ ⟶ U.unit}
  {cap₁ : U.unit ⟶ S.tensorObj X₁' X₁} {cup₁ : S.tensorObj X₁' X₁ ⟶ U.unit}
  {f : X₀ ⟶ X₁} {s : X₀' ⟶ X₁'} (F : TransposeFillers β U cap₀ cup₀ cap₁ cup₁ f s)

/-- The 2-cell `ε = σ̃(cup)` from the composite of `σ(pt₊)` and its transpose to the identity: `f`
moves along the transpose of `s` to the cup, the 2-cell of `σ` at the elbow applies there, and what
is left is the image of the cusp under `Z₀`.

See more: schommer-pries-thesis-2d-extended-tqft p.250
See more: schommer-pries-thesis-2d-extended-tqft p.251 -/
def counit : f ≫ β.transpose U cap₀ cup₁ s ⟶ 𝟙 X₀ :=
  (show f ≫ (@id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ≫
      S.tensorHom cap₀ (𝟙 X₁) ≫ S.assocApp X₀' X₀ X₁ ≫ S.tensorHom s (β.bApp X₀ X₁) ≫
        S.assocInvApp X₁' X₁ X₀ ≫ S.tensorHom cup₁ (𝟙 X₀) ≫ U.lApp X₀) ⟶
    @id (X₀ ⟶ S.tensorObj U.unit X₀) (U.leftUnitor.inv.app X₀) ≫ S.tensorHom cap₀ (𝟙 X₀) ≫
      S.assocApp X₀' X₀ X₀ ≫ S.tensorHom (𝟙 X₀') (β.bApp X₀ X₀) ≫ S.assocInvApp X₀' X₀ X₀ ≫
        S.tensorHom cup₀ (𝟙 X₀) ≫ U.lApp X₀ from
    𝟙 _ ⊗≫ (startNat β U cap₀ s f).hom ▷ (S.tensorHom cup₁ (𝟙 X₀) ≫ U.lApp X₀) ⊗≫
      (@id (X₀ ⟶ S.tensorObj U.unit X₀) (U.leftUnitor.inv.app X₀) ≫ S.tensorHom cap₀ (𝟙 X₀) ≫
        S.assocApp X₀' X₀ X₀ ≫ S.tensorHom (𝟙 X₀') (β.bApp X₀ X₀) ≫ S.assocInvApp X₀' X₀ X₀) ◁
      ((tensorator S.tensor (S.tensorHom s f) cup₁ (𝟙 X₀) (𝟙 X₀)).hom ≫
        S.tensor.map₂ (F.cup ×ₘ (λ_ (𝟙 X₀)).hom)) ▷ U.lApp X₀ ⊗≫ 𝟙 _) ≫ F.cusp₀

/-- The 2-cell `η = σ̃(cap)` from the identity to the composite of the transpose of `σ(pt₋)` and
`σ(pt₊)`: the image of the cusp under `Z₁` makes an elbow, the 2-cell of `σ` applies there, and `f`
moves along the transpose of `s` to its end.

See more: schommer-pries-thesis-2d-extended-tqft p.250
See more: schommer-pries-thesis-2d-extended-tqft p.252 -/
def unit : 𝟙 X₁ ⟶ β.transpose U cap₀ cup₁ s ≫ f :=
  F.cusp₁ ≫ (show @id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ≫
      S.tensorHom cap₁ (𝟙 X₁) ≫ S.assocApp X₁' X₁ X₁ ≫ S.tensorHom (𝟙 X₁') (β.bApp X₁ X₁) ≫
        S.assocInvApp X₁' X₁ X₁ ≫ S.tensorHom cup₁ (𝟙 X₁) ≫ U.lApp X₁ ⟶
    (@id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ≫ S.tensorHom cap₀ (𝟙 X₁) ≫
      S.assocApp X₀' X₀ X₁ ≫ S.tensorHom s (β.bApp X₀ X₁) ≫ S.assocInvApp X₁' X₁ X₀ ≫
        S.tensorHom cup₁ (𝟙 X₀) ≫ U.lApp X₀) ≫ f from
    @id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ◁
      (S.tensor.map₂ (F.cap ×ₘ (λ_ (𝟙 X₁)).inv) ≫
        (tensorator S.tensor cap₀ (S.tensorHom s f) (𝟙 X₁) (𝟙 X₁)).inv) ▷
      (S.assocApp X₁' X₁ X₁ ≫ S.tensorHom (𝟙 X₁') (β.bApp X₁ X₁) ≫ S.assocInvApp X₁' X₁ X₁ ≫
        S.tensorHom cup₁ (𝟙 X₁) ≫ U.lApp X₁) ⊗≫
      (@id (X₁ ⟶ S.tensorObj U.unit X₁) (U.leftUnitor.inv.app X₁) ≫ S.tensorHom cap₀ (𝟙 X₁)) ◁
        (endNat β U cup₁ s f).hom ⊗≫ 𝟙 _)

end TransposeFillers

end CategoryTheory.Bicategory

end
