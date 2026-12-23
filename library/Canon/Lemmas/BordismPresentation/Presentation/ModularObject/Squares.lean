/-
The left and right squares of the multiplication at pure tensors.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Frobeniusators

/-!
# The squares at pure tensors

At a pure tensor `u ⊠ v` multiplication by `x` on the left is `(x ⊗ u) ⊠ v` (`leftActPure`) and
the left square is the associator of `A` (`leftSquare_app`); on the right multiplication by
`z` is `v ⊠ (w ⊗ z)` and the right square is the inverse associator.
-/

universe w v u

open CategoryTheory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- The identification `a⁻¹ (x ⊠ (y ⊠ z)) ≅ (x ⊠ y) ⊠ z` is natural. -/
theorem assocInvPure_natural {x x' y y' z z' : A} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (V.monoidal.assocInvApp A A A).functor.map (V.box.pureHom f (V.box.pureHom g h)) ≫
        (V.box.assocInvPure (V.assocPure x' y' z')).hom =
      (V.box.assocInvPure (V.assocPure x y z)).hom ≫ V.box.pureHom (V.box.pureHom f g) h := by
  have h1 : V.box.pureHom f (V.box.pureHom g h) ≫ (V.assocPure x' y' z').inv =
      (V.assocPure x y z).inv ≫
        (V.monoidal.assocApp A A A).functor.map (V.box.pureHom (V.box.pureHom f g) h) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, V.assocPure_natural]
  have h2 := NatTrans.naturality (V.monoidal.assocUnitIso A A A).inv
    (V.box.pureHom (V.box.pureHom f g) h)
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_map,
    Functor.id_map] at h2
  simp only [DeligneBox.assocInvPure, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, appIso_inv,
    Category.assoc]
  rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc]
  exact congrArg (_ ≫ ·) h2

variable [MonoidalCategory A] [BraidedCategory A] (K : V.BraidedCells A)

open MonoidalCategoryStruct in
/-- Multiplication by `x` on the left at a pure tensor. -/
def leftActPure (x u v : A) :
    (V.monoidal.tensorHom K.m (𝟙 A)).functor.obj ((V.monoidal.assocInvApp A A A).functor.obj
      (V.box.pure x (V.box.pure u v))) ≅ V.box.pure (tensorObj x u) v :=
  (V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso (V.box.assocInvPure (V.assocPure x u v)) ≪≫
    V.box.mapPure K.m (𝟙 A) (V.box.pure x u) v ≪≫ V.pureIso (K.μ x u).symm (Iso.refl v)

open MonoidalCategoryStruct in
/-- Multiplication by `z` on the right at a pure tensor. -/
def rightActPure (z v w : A) :
    (V.monoidal.tensorHom (𝟙 A) K.m).functor.obj ((V.monoidal.assocApp A A A).functor.obj
      (V.box.pure (V.box.pure v w) z)) ≅ V.box.pure v (tensorObj w z) :=
  (V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso (V.assocPure v w z) ≪≫
    V.box.mapPure (𝟙 A) K.m v (V.box.pure w z) ≪≫ V.pureIso (Iso.refl v) (K.μ w z).symm

open MonoidalCategoryStruct in
/-- Multiplication by `x` on the left is natural at pure tensors. -/
theorem leftActPure_natural (x : A) {u u' v v' : A} (f : u ⟶ u') (g : v ⟶ v') :
    (leftAct K x).map (V.box.pureHom f g) ≫ (leftActPure K x u' v').hom =
      (leftActPure K x u v).hom ≫ V.box.pureHom (whiskerLeft x f) g := by
  have h1 := congrArg (V.monoidal.tensorHom K.m (𝟙 A)).functor.map
    (assocInvPure_natural (V := V) (𝟙 x) f g)
  have h2 := V.mapPure_natural K.m (𝟙 A) (V.box.pureHom (𝟙 x) f) g
  have h3 : V.box.pureHom (K.m.functor.map (V.box.pureHom (𝟙 x) f)) g ≫
        V.box.pureHom (K.μ x u').inv (𝟙 v') =
      V.box.pureHom (K.μ x u).inv (𝟙 v) ≫ V.box.pureHom (whiskerLeft x f) g := by
    rw [← DeligneBox.pureHom_comp, ← DeligneBox.pureHom_comp, Category.comp_id, Category.id_comp,
      ← MonoidalCategory.id_tensorHom]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, K.μ_natural, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp] at h1
  change (V.monoidal.tensorHom K.m (𝟙 A)).functor.map ((V.monoidal.assocInvApp A A A).functor.map
      (V.box.pureHom (𝟙 x) (V.box.pureHom f g))) ≫ (leftActPure K x u' v').hom =
    (leftActPure K x u v).hom ≫ V.box.pureHom (whiskerLeft x f) g
  simp only [leftActPure, Iso.trans_hom, Functor.mapIso_hom, pureIso, Iso.symm_hom, Iso.refl_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h3)

open MonoidalCategoryStruct in
/-- Multiplication by `z` on the right is natural at pure tensors. -/
theorem rightActPure_natural (z : A) {v v' w w' : A} (f : v ⟶ v') (g : w ⟶ w') :
    (rightAct K z).map (V.box.pureHom f g) ≫ (rightActPure K z v' w').hom =
      (rightActPure K z v w).hom ≫ V.box.pureHom f (whiskerRight g z) := by
  have h1 := congrArg (V.monoidal.tensorHom (𝟙 A) K.m).functor.map
    (V.assocPure_natural f g (𝟙 z))
  have h2 := V.mapPure_natural (𝟙 A) K.m f (V.box.pureHom g (𝟙 z))
  have h3 : V.box.pureHom f (K.m.functor.map (V.box.pureHom g (𝟙 z))) ≫
        V.box.pureHom (𝟙 v') (K.μ w' z).inv =
      V.box.pureHom (𝟙 v) (K.μ w z).inv ≫ V.box.pureHom f (whiskerRight g z) := by
    rw [← DeligneBox.pureHom_comp, ← DeligneBox.pureHom_comp, Category.comp_id, Category.id_comp,
      ← MonoidalCategory.tensorHom_id]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, K.μ_natural, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp] at h1
  change (V.monoidal.tensorHom (𝟙 A) K.m).functor.map ((V.monoidal.assocApp A A A).functor.map
      (V.box.pureHom (V.box.pureHom f g) (𝟙 z))) ≫ (rightActPure K z v' w').hom =
    (rightActPure K z v w).hom ≫ V.box.pureHom f (whiskerRight g z)
  simp only [rightActPure, Iso.trans_hom, Functor.mapIso_hom, pureIso, Iso.symm_hom, Iso.refl_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h3)

open MonoidalCategoryStruct in
/-- The left square at a pure tensor is the associator. -/
theorem leftSquare_app (x u v : A) :
    (leftSquare K x).app (V.box.pure u v) =
      K.m.functor.mapIso (leftActPure K x u v) ≪≫ (K.μ (tensorObj x u) v).symm ≪≫
        associator x u v ≪≫ K.μ x (tensorObj u v) ≪≫
          K.m.functor.mapIso (V.pureIso (Iso.refl x) (K.μ u v)) := by
  change (appIso (Bicategory.Pseudomonoid.assocInv K.m K.α) (V.box.pure x (V.box.pure u v))).symm ≪≫
    K.m.functor.mapIso (V.box.mapPure (𝟙 A) K.m x (V.box.pure u v)) = _
  rw [K.appIso_assocInv]
  simp only [BraidedCells.assocIso, leftActPure, Functor.mapIso_trans, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc]
  erw [Iso.symm_self_id, Iso.trans_refl]

open MonoidalCategoryStruct in
/-- The right square at a pure tensor is the inverse of the associator. -/
theorem rightSquare_app (z v w : A) :
    (rightSquare K z).app (V.box.pure v w) =
      K.m.functor.mapIso (rightActPure K z v w) ≪≫ (K.μ v (tensorObj w z)).symm ≪≫
        (associator v w z).symm ≪≫ K.μ (tensorObj v w) z ≪≫
          K.m.functor.mapIso (V.pureIso (K.μ v w) (Iso.refl z)) := by
  change (appIso K.α (V.box.pure (V.box.pure v w) z)).symm ≪≫
    K.m.functor.mapIso (V.box.mapPure K.m (𝟙 A) (V.box.pure v w) z) = _
  rw [K.appIso_assoc]
  simp only [BraidedCells.assocIso, rightActPure, Functor.mapIso_trans, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc]
  erw [Iso.symm_self_id, Iso.trans_refl]
  rfl

end ModularObjectOfCategory

end BordismPresentation
