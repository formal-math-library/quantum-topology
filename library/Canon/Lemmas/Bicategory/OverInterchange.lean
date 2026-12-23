/-
Interchanges and whiskered tensors over interchanges and whiskered tensors.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.Bicategory.OverCoherence

/-!
# Interchanges over interchanges

Along homomorphism data the interchange of two tensored 1-cells and the cells tensored with an
identity 1-cell lie over the same cells.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}
  {a b c d b' c' r r' : M'} {A B C D₀ B' C' R R' : M}
  {ea : a ⟶ H.obj A} {eb : b ⟶ H.obj B} {ec : c ⟶ H.obj C} {ed : d ⟶ H.obj D₀}
  {eb' : b' ⟶ H.obj B'} {ec' : c' ⟶ H.obj C'}
  {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
  {X₁ : A ⟶ B} {X₂ : B ⟶ C} {X₃ : C ⟶ D₀} {Y₁ : A ⟶ B'} {Y₂ : B' ⟶ C'} {Y₃ : C' ⟶ D₀}
  {m₁ : x₁ ≫ eb ≅ ea ≫ H.map X₁} {m₂ : x₂ ≫ ec ≅ eb ≫ H.map X₂}
  {m₃ : x₃ ≫ ed ≅ ec ≫ H.map X₃} {l₁ : y₁ ≫ eb' ≅ ea ≫ H.map Y₁}
  {l₂ : y₂ ≫ ec' ≅ eb' ≫ H.map Y₂} {l₃ : y₃ ≫ ed ≅ ec' ≫ H.map Y₃}

/-- The interchange lies over the interchange. -/
theorem overCell_tensorInterchange {f : a ⟶ b} {g : c ⟶ d} {F₀ : A ⟶ B} {G₀ : C ⟶ D₀}
    (nf : f ≫ eb ≅ ea ≫ H.map F₀) (ng : g ≫ ed ≅ ec ≫ H.map G₀) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver ec))
        (H.tensorSquare (H.toPseudofunctor.idOver eb) ng))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver ea) ng)
        (H.tensorSquare nf (H.toPseudofunctor.idOver ed)))
      (S'.tensorInterchange f g).hom (S.tensorInterchange F₀ G₀).hom :=
  (overCell_tensorator _ _ _ _).comp <|
    (overCell_tensorHomIso
      ((Pseudofunctor.OverCell.rightUnitor_hom nf).comp
        (Pseudofunctor.OverCell.leftUnitor_inv nf))
      ((Pseudofunctor.OverCell.leftUnitor_hom ng).comp
        (Pseudofunctor.OverCell.rightUnitor_inv ng))).comp
      (overCell_tensorator_inv _ _ _ _)

variable (er : r ⟶ H.obj R)

/-- A unit tensored on the left lies over one. -/
theorem overCell_whiskerTensorLeft {f : a ⟶ b} {g : b ⟶ a} {F₀ : A ⟶ B} {G₀ : B ⟶ A}
    {nf : f ≫ eb ≅ ea ≫ H.map F₀} {ng : g ≫ ea ≅ eb ≫ H.map G₀} {i : 𝟙 a ≅ f ≫ g}
    {I : 𝟙 A ≅ F₀ ≫ G₀}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver ea)
      (H.toPseudofunctor.compOver nf ng) i.hom I.hom) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd er ea))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver er) nf)
        (H.tensorSquare (H.toPseudofunctor.idOver er) ng))
      (S'.whiskerTensorLeft r i).hom (S.whiskerTensorLeft R I).hom :=
  overCell_tensorIdIso_inv.comp <|
    (overCell_tensor (Pseudofunctor.OverCell.leftUnitor_inv _) h).comp
      (overCell_tensorator_inv _ _ _ _)

/-- A unit tensored on the right lies over one. -/
theorem overCell_whiskerTensorRight {f : a ⟶ b} {g : b ⟶ a} {F₀ : A ⟶ B} {G₀ : B ⟶ A}
    {nf : f ≫ eb ≅ ea ≫ H.map F₀} {ng : g ≫ ea ≅ eb ≫ H.map G₀} {i : 𝟙 a ≅ f ≫ g}
    {I : 𝟙 A ≅ F₀ ≫ G₀}
    (h : H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver ea)
      (H.toPseudofunctor.compOver nf ng) i.hom I.hom) :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd ea er))
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver er))
        (H.tensorSquare ng (H.toPseudofunctor.idOver er)))
      (S'.whiskerTensorRight i r).hom (S.whiskerTensorRight I R).hom :=
  overCell_tensorIdIso_inv.comp <|
    (overCell_tensor h (Pseudofunctor.OverCell.leftUnitor_inv _)).comp
      (overCell_tensorator_inv _ _ _ _)

/-- A cell between composites of three 1-cells tensored on the right lies over one. -/
theorem overCell_tensorRightIso3 {i : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}
    {I : X₁ ≫ X₂ ≫ X₃ ≅ Y₁ ≫ Y₂ ≫ Y₃}
    (h : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver m₁ (H.toPseudofunctor.compOver m₂ m₃))
      (H.toPseudofunctor.compOver l₁ (H.toPseudofunctor.compOver l₂ l₃)) i.hom I.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare m₁ (H.toPseudofunctor.idOver er))
        (H.toPseudofunctor.compOver (H.tensorSquare m₂ (H.toPseudofunctor.idOver er))
          (H.tensorSquare m₃ (H.toPseudofunctor.idOver er))))
      (H.toPseudofunctor.compOver (H.tensorSquare l₁ (H.toPseudofunctor.idOver er))
        (H.toPseudofunctor.compOver (H.tensorSquare l₂ (H.toPseudofunctor.idOver er))
          (H.tensorSquare l₃ (H.toPseudofunctor.idOver er))))
      (S'.tensorRightIso3 i r).hom (S.tensorRightIso3 I R).hom :=
  ((overCell_tensorator _ _ _ _).whiskerLeft _).comp <| (overCell_tensorator _ _ _ _).comp <|
    (overCell_tensor h (Pseudofunctor.OverCell.refl _)).comp <|
      (overCell_tensorator_inv _ _ _ _).comp ((overCell_tensorator_inv _ _ _ _).whiskerLeft _)

/-- A cell between composites of three 1-cells tensored on the left lies over one. -/
theorem overCell_tensorLeftIso3 {i : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}
    {I : X₁ ≫ X₂ ≫ X₃ ≅ Y₁ ≫ Y₂ ≫ Y₃}
    (h : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver m₁ (H.toPseudofunctor.compOver m₂ m₃))
      (H.toPseudofunctor.compOver l₁ (H.toPseudofunctor.compOver l₂ l₃)) i.hom I.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver er) m₁)
        (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver er) m₂)
          (H.tensorSquare (H.toPseudofunctor.idOver er) m₃)))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver er) l₁)
        (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver er) l₂)
          (H.tensorSquare (H.toPseudofunctor.idOver er) l₃)))
      (S'.tensorLeftIso3 r i).hom (S.tensorLeftIso3 R I).hom :=
  ((overCell_tensorator _ _ _ _).whiskerLeft _).comp <| (overCell_tensorator _ _ _ _).comp <|
    (overCell_tensor (Pseudofunctor.OverCell.refl _) h).comp <|
      (overCell_tensorator_inv _ _ _ _).comp ((overCell_tensorator_inv _ _ _ _).whiskerLeft _)

end CategoryTheory.Bicategory.MonoidalHomomorphismData
