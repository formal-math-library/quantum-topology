/-
The module transformations between tensor functors of bimodules.
-/
import Canon.Lemmas.Bimod.TensorFunctorHom

/-!
# Right module transformations

A natural transformation of right module functors is a module transformation if it respects the
isomorphisms `F (m ⊙ c) ≅ F m ⊙ c`. Between the tensor functors of two bimodules the module
transformations are the maps of the bimodules.

* `CategoryTheory.NatTrans.isRightLinear_iff_comp_eq`: the condition on the isomorphisms.
* `Bimod.TensorFunctorData.isRightLinear_iff_existsUnique`: the transformations of tensor functors.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor
open Functor.LaxRightLinear Functor.OplaxRightLinear

/-- **Module transformations respect the isomorphisms `F (m ⊙ c) ≅ F m ⊙ c`.** -/
theorem CategoryTheory.NatTrans.isRightLinear_iff_comp_eq {C M N : Type*} [Category* C]
    [MonoidalCategory C] [Category* M] [Category* N] [MonoidalRightAction C M]
    [MonoidalRightAction C N] {F G : M ⥤ N} [F.RightLinear C] [G.RightLinear C] (η : F ⟶ G) :
    NatTrans.IsRightLinear C η ↔
      ∀ (m : M) (c : C), δᵣ F m c ≫ η.app m ⊵ᵣ c = η.app (m ⊙ᵣ c) ≫ δᵣ G m c :=
  forall₂_congr fun m c => by
    refine .trans ?_ (Iso.inv_comp_eq (RightLinear.μᵣIso F m c)).symm
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (RightLinear.μᵣIso G m c)).symm

namespace Bimod.TensorFunctorData

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A} {N N' : Bimod S R}
  {G G' : Mod A R.X ⥤ Mod A S.X} [G.RightLinear A] [G'.RightLinear A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The module transformations between the functors `N ⊗ -` and `N' ⊗ -`** are the maps of
bimodules from `N` to `N'`. -/
theorem isRightLinear_iff_existsUnique (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
    (α : G ⟶ G') : NatTrans.IsRightLinear A α ↔ ∃! f : N ⟶ N', map T T' f = α :=
  ⟨fun h => existsUnique_of_exists_of_unique (exists_map_eq T T' α h) fun _ _ hf hg =>
    map_injective T T' (hf.trans hg.symm), fun ⟨f, hf, _⟩ => hf ▸ isRightLinear_map T T' f⟩

end Bimod.TensorFunctorData
