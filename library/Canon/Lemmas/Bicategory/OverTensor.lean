/-
The tensor product of cells lying over cells along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2

/-!
# Tensors of cells over cells

For homomorphism data `H` the squares of `OverCell` are tensored by
`MonoidalHomomorphismData.tensorSquare`; the relation is preserved by the tensor product of
2-cells, by the tensorators and by the unit comparisons of the tensor product.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}
  {P P' P'' Q Q' Q'' : M'} {A A' A'' B B' B'' : M}
  {X : P ⟶ H.obj A} {X' : P' ⟶ H.obj A'} {X'' : P'' ⟶ H.obj A''}
  {Y : Q ⟶ H.obj B} {Y' : Q' ⟶ H.obj B'} {Y'' : Q'' ⟶ H.obj B''}

section

variable {u u₂ : P ⟶ P'} {v v₂ : Q ⟶ Q'} {p p₂ : A ⟶ A'} {q q₂ : B ⟶ B'}
  {n : u ≫ X' ≅ X ≫ H.map p} {n₂ : u₂ ≫ X' ≅ X ≫ H.map p₂} {m : v ≫ Y' ≅ Y ≫ H.map q}
  {m₂ : v₂ ≫ Y' ≅ Y ≫ H.map q₂}

/-- Tensored 2-cells lie over tensored 2-cells. -/
theorem overCell_tensor {t : u ⟶ u₂} {t' : v ⟶ v₂} {s : p ⟶ p₂} {s' : q ⟶ q₂}
    (h : H.toPseudofunctor.OverCell n n₂ t s) (h' : H.toPseudofunctor.OverCell m m₂ t' s') :
    H.toPseudofunctor.OverCell (H.tensorSquare n m) (H.tensorSquare n₂ m₂)
      (S'.tensor.map₂ (t ×ₘ t')) (S.tensor.map₂ (s ×ₘ s')) := by
  have hT : LegsComm (S'.tensorNat n m) (S'.tensorNat n₂ m₂) (S'.tensor.map₂ (t ×ₘ t'))
      (S'.tensor.map₂ (H.map₂ s ×ₘ H.map₂ s')) :=
    S'.tensorNat_legs h h'
  have hχ : LegsComm (tensorComparisonNat H.χ.hom p q) (tensorComparisonNat H.χ.hom p₂ q₂)
      (S'.tensor.map₂ (H.map₂ s ×ₘ H.map₂ s')) (H.map₂ (S.tensor.map₂ (s ×ₘ s'))) :=
    H.χ.hom.naturality_naturality (f := p ×ₘ q) (g := p₂ ×ₘ q₂) (s ×ₘ s')
  exact hT.pasteNat hχ

/-- Tensored invertible 2-cells lie over tensored ones. -/
theorem overCell_tensorHomIso {t : u ≅ u₂} {t' : v ≅ v₂} {s : p ≅ p₂} {s' : q ≅ q₂}
    (h : H.toPseudofunctor.OverCell n n₂ t.hom s.hom)
    (h' : H.toPseudofunctor.OverCell m m₂ t'.hom s'.hom) :
    H.toPseudofunctor.OverCell (H.tensorSquare n m) (H.tensorSquare n₂ m₂)
      (S'.tensorHomIso t t').hom (S.tensorHomIso s s').hom :=
  overCell_tensor h h'

/-- Tensored inverses lie over tensored inverses. -/
theorem overCell_tensorHomIso_inv {t : u₂ ≅ u} {t' : v₂ ≅ v} {s : p₂ ≅ p} {s' : q₂ ≅ q}
    (h : H.toPseudofunctor.OverCell n n₂ t.inv s.inv)
    (h' : H.toPseudofunctor.OverCell m m₂ t'.inv s'.inv) :
    H.toPseudofunctor.OverCell (H.tensorSquare n m) (H.tensorSquare n₂ m₂)
      (S'.tensorHomIso t t').inv (S.tensorHomIso s s').inv :=
  overCell_tensor h h'

end

/-- The tensorator lies over the tensorator. -/
theorem overCell_tensorator {u : P ⟶ P'} {u₂ : P' ⟶ P''} {v : Q ⟶ Q'} {v₂ : Q' ⟶ Q''}
    {p : A ⟶ A'} {p₂ : A' ⟶ A''} {q : B ⟶ B'} {q₂ : B' ⟶ B''}
    (n : u ≫ X' ≅ X ≫ H.map p) (n₂ : u₂ ≫ X'' ≅ X' ≫ H.map p₂)
    (m : v ≫ Y' ≅ Y ≫ H.map q) (m₂ : v₂ ≫ Y'' ≅ Y' ≫ H.map q₂) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare n m) (H.tensorSquare n₂ m₂))
      (H.tensorSquare (H.toPseudofunctor.compOver n n₂) (H.toPseudofunctor.compOver m m₂))
      (tensorator S'.tensor u u₂ v v₂).hom (tensorator S.tensor p p₂ q q₂).hom := by
  have hT : LegsComm (Bicategory.sqVPaste (S'.tensorNat n m) (S'.tensorNat n₂ m₂))
      (S'.tensorNat (Bicategory.sqVPaste n n₂) (Bicategory.sqVPaste m m₂))
      (tensorator S'.tensor u u₂ v v₂).hom
      (tensorator S'.tensor (H.map p) (H.map p₂) (H.map q) (H.map q₂)).hom :=
    S'.tensorNat_sqVPaste n n₂ m m₂
  have hC : LegsComm (S'.tensorNat (Bicategory.sqVPaste n n₂) (Bicategory.sqVPaste m m₂))
      (S'.tensorNat (H.toPseudofunctor.compOver n n₂) (H.toPseudofunctor.compOver m m₂))
      (S'.tensor.map₂ (𝟙 (u ≫ u₂) ×ₘ 𝟙 (v ≫ v₂)))
      (S'.tensor.map₂ ((H.mapComp p p₂).inv ×ₘ (H.mapComp q q₂).inv)) :=
    S'.tensorNat_legs (Pseudofunctor.OverCell.compOver_legsComm n n₂)
      (Pseudofunctor.OverCell.compOver_legsComm m m₂)
  have hχ : LegsComm
      (Bicategory.sqVPaste (tensorComparisonNat H.χ.hom p q) (tensorComparisonNat H.χ.hom p₂ q₂))
      (tensorComparisonNat H.χ.hom (p ≫ p₂) (q ≫ q₂))
      ((tensorator S'.tensor (H.map p) (H.map p₂) (H.map q) (H.map q₂)).hom ≫
        S'.tensor.map₂ ((H.mapComp p p₂).inv ×ₘ (H.mapComp q q₂).inv))
      ((H.mapComp (S.tensorHom p q) (S.tensorHom p₂ q₂)).inv ≫
        H.map₂ (tensorator S.tensor p p₂ q q₂).hom) :=
    H.χ.hom.naturality_sqVPaste (p ×ₘ q : (A, B) ⟶ (A', B')) (p₂ ×ₘ q₂ : (A', B') ⟶ (A'', B''))
  have hK := (hT.comp hC).pasteNat hχ
  erw [pasteNat_sqVPaste] at hK
  have h := (LegsComm.inv (Iso.refl _) (H.mapComp _ _).symm
    (Pseudofunctor.OverCell.compOver_legsComm (H.tensorSquare n m) (H.tensorSquare n₂ m₂))).comp hK
  refine LegsComm.of_eq h ?_ ?_
  · erw [S'.tensor.map₂_id]
    simp
  · simp

/-- The inverse tensorator lies over the inverse tensorator. -/
theorem overCell_tensorator_inv {u : P ⟶ P'} {u₂ : P' ⟶ P''} {v : Q ⟶ Q'} {v₂ : Q' ⟶ Q''}
    {p : A ⟶ A'} {p₂ : A' ⟶ A''} {q : B ⟶ B'} {q₂ : B' ⟶ B''}
    (n : u ≫ X' ≅ X ≫ H.map p) (n₂ : u₂ ≫ X'' ≅ X' ≫ H.map p₂)
    (m : v ≫ Y' ≅ Y ≫ H.map q) (m₂ : v₂ ≫ Y'' ≅ Y' ≫ H.map q₂) :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.compOver n n₂) (H.toPseudofunctor.compOver m m₂))
      (H.toPseudofunctor.compOver (H.tensorSquare n m) (H.tensorSquare n₂ m₂))
      (tensorator S'.tensor u u₂ v v₂).inv (tensorator S.tensor p p₂ q q₂).inv :=
  (overCell_tensorator n n₂ m m₂).inv

/-- A unit comparison of the tensor lies over a unit comparison. -/
theorem overCell_tensorIdIso :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.idOver X) (H.toPseudofunctor.idOver Y))
      (H.toPseudofunctor.idOver (H.tensorEnd X Y)) (S'.tensorIdIso P Q).hom
      (S.tensorIdIso A B).hom := by
  have h₁ : LegsComm (Bicategory.unitSquare X) (H.toPseudofunctor.idOver X) (𝟙 (𝟙 P))
      (H.mapId A).inv := by
    simp [LegsComm, Bicategory.unitSquare, Pseudofunctor.idOver]
  have h₂ : LegsComm (Bicategory.unitSquare Y) (H.toPseudofunctor.idOver Y) (𝟙 (𝟙 Q))
      (H.mapId B).inv := by
    simp [LegsComm, Bicategory.unitSquare, Pseudofunctor.idOver]
  have h₃ : LegsComm (Bicategory.unitSquare (H.tensorEnd X Y))
      (H.toPseudofunctor.idOver (H.tensorEnd X Y)) (𝟙 (𝟙 _))
      (H.mapId (S.tensorObj A B)).inv := by
    simp [LegsComm, Bicategory.unitSquare, Pseudofunctor.idOver]
  have hC : LegsComm (S'.tensorNat (Bicategory.unitSquare X) (Bicategory.unitSquare Y))
      (S'.tensorNat (H.toPseudofunctor.idOver X) (H.toPseudofunctor.idOver Y))
      (S'.tensorHomIso (Iso.refl (𝟙 P)) (Iso.refl (𝟙 Q))).hom
      (S'.tensorHomIso (H.mapId A).symm (H.mapId B).symm).hom :=
    S'.tensorNat_legs h₁ h₂
  have hT : LegsComm (S'.tensorNat (Bicategory.unitSquare X) (Bicategory.unitSquare Y))
      (Bicategory.unitSquare (S'.tensorHom X Y)) (S'.tensorIdIso P Q).hom
      (S'.tensorIdIso (H.obj A) (H.obj B)).hom :=
    mapSquare_unitSquare S'.tensor (X ×ₘ Y : (P, Q) ⟶ (H.obj A, H.obj B))
  have hχ : LegsComm (tensorComparisonNat H.χ.hom (𝟙 A) (𝟙 B))
      (Bicategory.unitSquare (H.χApp A B))
      (S'.tensorHomIso (H.mapId A) (H.mapId B) ≪≫ S'.tensorIdIso _ _).hom
      (H.map₂Iso (S.tensorIdIso A B) ≪≫ H.mapId _).hom := by
    unfold LegsComm
    simp only [Bicategory.unitSquare, Iso.trans_hom, Iso.symm_hom]
    exact (H.χ.hom.naturality_id (A, B)).symm
  have hK := (LegsComm.pasteNat
      (LegsComm.comp (LegsComm.inv _ _ hC) hT)
      (w := H.map (S.tensorHom (𝟙 A) (𝟙 B))) (w₂ := 𝟙 _)
      (t := (H.map₂Iso (S.tensorIdIso A B) ≪≫ H.mapId _).hom) (n' := tensorComparisonNat H.χ.hom (𝟙 A) (𝟙 B))
      (m' := Bicategory.unitSquare (H.χApp A B)) hχ)
  erw [pasteNat_unitSquare] at hK
  have h := LegsComm.comp hK h₃
  refine LegsComm.of_eq h ?_ ?_
  · have e : (S'.tensorHomIso (Iso.refl (𝟙 P)) (Iso.refl (𝟙 Q))).inv = 𝟙 _ :=
      S'.tensor.map₂_id _
    erw [e, Category.id_comp, Category.comp_id]
  · simp

/-- An inverse unit comparison of the tensor lies over an inverse unit comparison. -/
theorem overCell_tensorIdIso_inv :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd X Y))
      (H.tensorSquare (H.toPseudofunctor.idOver X) (H.toPseudofunctor.idOver Y))
      (S'.tensorIdIso P Q).inv (S.tensorIdIso A B).inv :=
  overCell_tensorIdIso.inv

end CategoryTheory.Bicategory.MonoidalHomomorphismData
