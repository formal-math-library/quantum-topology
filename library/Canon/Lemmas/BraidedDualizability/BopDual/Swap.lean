/-
Exchange of the two factors of the regular central functor.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.PrTensor.RegularAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exchanging the two factors of the regular central functor

For monoidal functors `F` and `G` into a braided category whose images centralize each other,
the functors `(y, x) ↦ F x ⊗ G y` and `(y, x) ↦ G y ⊗ F x` are isomorphic as monoidal functors,
by the braiding. In particular the regular central functor of a braided tensor category, with
its two arguments exchanged, is that of the braiding reverse.

* `BraidedDualizability.swapTensorIso`: the isomorphism given by the braiding.
* `BraidedDualizability.regularSwapIso`: the regular central functors of `A` and of `A.bop`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₃ u₁ u₃ u

attribute [local instance] TensorCat.monoidalProdSwap BrDual.regularPairMonoidal

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z] [BraidedCategory Z]

/-- If `X'` centralizes `Y`, the middle interchange followed by the braiding of the two products
is the product of the braidings followed by the middle interchange. -/
theorem tensorμ_braiding_of_centralize (X X' Y Y' : Z)
    (h : (β_ X' Y).hom ≫ (β_ Y X').hom = 𝟙 _) :
    tensorμ X Y X' Y' ≫ (β_ (X ⊗ X') (Y ⊗ Y')).hom =
      ((β_ X Y).hom ⊗ₘ (β_ X' Y').hom) ≫ tensorμ Y X Y' X' := by
  have h' : (β_ Y X').hom ≫ (β_ X' Y).hom = 𝟙 _ := by
    rw [← cancel_epi (β_ X' Y).hom, reassoc_of% h, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y X').hom ≫ (β_ X' Y).hom) ▷ Y' ⊗≫ (β_ X Y).hom ▷ (X' ⊗ Y') ⊗≫
        (Y ⊗ X) ◁ (β_ X' Y').hom ⊗≫ Y ◁ (β_ X Y').hom ▷ X' ⊗≫ 𝟙 _ := by
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by
      rw [h', tensorμ, tensorHom_def]; monoidal

variable (F : C ⥤ Z) (G : D ⥤ Z)

/-- The functors `(y, x) ↦ F x ⊗ G y` and `(y, x) ↦ G y ⊗ F x`, identified by the braiding. -/
def swapTensorIso :
    CategoryTheory.Prod.swap D C ⋙ F.prod G ⋙ tensor Z ≅ G.prod F ⋙ tensor Z :=
  NatIso.ofComponents (fun p => β_ (F.obj p.2) (G.obj p.1)) fun f =>
    BraidedCategory.braiding_naturality (F.map f.2) (G.map f.1)

variable [F.Monoidal] [G.Monoidal]

/-- The identification by the braiding is monoidal when the images centralize each other. -/
theorem isMonoidal_swapTensorIso
    (h : ∀ (x : C) (y : D), (β_ (F.obj x) (G.obj y)).hom ≫ (β_ (G.obj y) (F.obj x)).hom = 𝟙 _) :
    NatTrans.IsMonoidal (swapTensorIso F G).hom where
  unit := by
    change (((λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G)) ≫ (F.map (𝟙 _) ⊗ₘ G.map (𝟙 _))) ≫
        (β_ (F.obj (𝟙_ C)) (G.obj (𝟙_ D))).hom = (λ_ (𝟙_ Z)).inv ≫ (ε G ⊗ₘ ε F)
    rw [F.map_id, G.map_id, id_tensorHom_id, Category.comp_id, Category.assoc,
      BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
    simp [unitors_equal, unitors_inv_equal]
  tensor p q := by
    change ((tensorμ (F.obj p.2) (G.obj p.1) (F.obj q.2) (G.obj q.1) ≫
          (μ F p.2 q.2 ⊗ₘ μ G p.1 q.1)) ≫ (F.map (𝟙 _) ⊗ₘ G.map (𝟙 _))) ≫
        (β_ (F.obj (p.2 ⊗ q.2)) (G.obj (p.1 ⊗ q.1))).hom =
      ((β_ (F.obj p.2) (G.obj p.1)).hom ⊗ₘ (β_ (F.obj q.2) (G.obj q.1)).hom) ≫
        tensorμ (G.obj p.1) (F.obj p.2) (G.obj q.1) (F.obj q.2) ≫ (μ G p.1 q.1 ⊗ₘ μ F p.2 q.2)
    rw [F.map_id, G.map_id, id_tensorHom_id, Category.comp_id, Category.assoc,
      BraidedCategory.braiding_naturality, ← Category.assoc,
      tensorμ_braiding_of_centralize _ _ _ _ (h q.2 p.1), Category.assoc]

end

section Regular

open PrTensor

variable {k : Type u} [Field k]

/-- The regular central functor of `A` with its arguments exchanged is that of `A.bop`. -/
noncomputable def regularSwapIso (A : BrTensCat k) :
    CategoryTheory.Prod.swap A.carrier A.carrier ⋙ BrDual.regularPair A ≅
      BrDual.regularPair A.bop :=
  swapTensorIso (Center.ofBraided A.carrier) (Center.ofBraided A.bop.carrier)

/-- The exchange of the arguments of the regular central functor is monoidal. -/
theorem isMonoidal_regularSwapIso (A : BrTensCat k) :
    NatTrans.IsMonoidal (regularSwapIso A).hom :=
  isMonoidal_swapTensorIso _ _
    (PrTensorLemmas.centralize_ofBraided_ofBraided_reverse A.carrier)

end Regular

end BraidedDualizability
