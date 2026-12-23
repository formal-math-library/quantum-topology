/-
Loops pass the structure equivalences of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder

/-!
# Loops through the structure equivalences

A loop at one end of a structure 1-cell is a loop at the other end, and then so it is at the ends
of any inverse of that 1-cell.

* `BordismPresentation.Signature.inLoop_lApp`, `inLoop_rightUnit`: loops pass the two unitors.
* `BordismPresentation.Signature.inLoop_of_inverse`: loops that pass a 1-cell pass an inverse.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar

section

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Loops that pass a 1-cell pass an inverse of it in the opposite direction. -/
theorem inLoop_of_inverse (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) {x : 𝟙 a ⟶ 𝟙 a} {y : 𝟙 b ⟶ 𝟙 b}
    (h : inLoop x f = outLoop f y) : inLoop y g = outLoop g x := by
  refine whiskerRight_injective f g η ?_
  rw [outLoop_whiskerRight, h, ← outLoop_comp₂, ← inLoop_comp₁]
  have h₁ := inLoop_natural y ε.hom
  have h₂ := outLoop_natural ε.hom y
  rw [outLoop_one, ← h₁, cancel_mono] at h₂
  exact h₂.symm

end

variable {N : SymMonBicat.{w, v, u}} {X : N.carrier}

/-- A loop of the second factor passes the left unitor. -/
theorem inLoop_lApp (x : 𝟙 X ⟶ 𝟙 X) :
    inLoop (pairLoop _ (𝟙 (𝟙 _)) x) (N.monoidal.tensorUnit.lApp X) =
      outLoop (N.monoidal.tensorUnit.lApp X) x := by
  have hn := N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (a := X) (b := X)
    (f := 𝟙 X) (g := 𝟙 X) x
  have hi := N.monoidal.tensorUnit.leftUnitor.hom.naturality_id X
  refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (N.monoidal.tensorUnit.lApp X)
    (((Bicategory.Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
      N.monoidal.tensor).mapId X) ((Pseudofunctor.id N.carrier).mapId X)
    (N.monoidal.tensorUnit.leftUnitor.hom.naturality (𝟙 X)) hi hn).trans ?_)
  · congr 1
    change _ = ((N.monoidal.tensor.mapId _).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) (𝟙 (𝟙 X))) ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) x ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) (𝟙 (𝟙 X)) ≫
            (N.monoidal.tensor.mapId _).hom
    simp [pairLoop, TensorAssociator.tensorIdIso, tensorMap₂_id]
  · erw [Category.id_comp, Category.comp_id]
    rfl

/-- A loop of the first factor passes the right unitor. -/
theorem inLoop_rightUnit (x : 𝟙 X ⟶ 𝟙 X) :
    inLoop (pairLoop _ x (𝟙 (𝟙 _))) (N.monoidal.tensorUnit.rApp X) =
      outLoop (N.monoidal.tensorUnit.rApp X) x := by
  have hn := N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality (a := X) (b := X)
    (f := 𝟙 X) (g := 𝟙 X) x
  have hi := N.monoidal.tensorUnit.rightUnitor.hom.naturality_id X
  refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (N.monoidal.tensorUnit.rApp X)
    (((Bicategory.Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
      N.monoidal.tensor).mapId X) ((Pseudofunctor.id N.carrier).mapId X)
    (N.monoidal.tensorUnit.rightUnitor.hom.naturality (𝟙 X)) hi hn).trans ?_)
  · congr 1
    change _ = ((N.monoidal.tensor.mapId _).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 X)) (𝟙 (𝟙 _))) ≫
        tensorMap₂ N.monoidal.tensor x (𝟙 (𝟙 _)) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 X)) (𝟙 (𝟙 _)) ≫
            (N.monoidal.tensor.mapId _).hom
    simp [pairLoop, TensorAssociator.tensorIdIso, tensorMap₂_id]
  · erw [Category.id_comp, Category.comp_id]
    rfl

end BordismPresentation.Signature
