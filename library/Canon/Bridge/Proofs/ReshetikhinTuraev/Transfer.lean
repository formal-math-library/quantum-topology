/-
Kirby sums of braid words along a functor that preserves the twists.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.ReshetikhinTuraev.Invariant
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Values of closed braids under twist-preserving functors

A braided linear functor that preserves the twists and is faithful preserves the invariants of
coloured closed braids, hence the Kirby sum of a family of objects and the Gauss sum of its
inverse twists. This is how values computed in one model of a ribbon category are read in another.

## Main results

* `ReshetikhinTuraev.kirbySum_map`: the Kirby sum of the image family.
* `ReshetikhinTuraev.gaussSumInv_map`: the Gauss sum of the image family.
-/

universe w v₁ v₂ u₁ u₂

noncomputable section

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal functor carries the tensor product of a family of endomorphisms to that of their
images. -/
theorem map_tensorPowMap (F : C ⥤ D) [F.Monoidal] (X : C) :
    ∀ (n : ℕ) (f : Fin n → (X ⟶ X)),
      (BraidRep.tensorPowIso F X n).hom ≫ F.map (braidClosureValue.tensorPowMap n f) =
        braidClosureValue.tensorPowMap n (fun j => F.map (f j)) ≫
          (BraidRep.tensorPowIso F X n).hom
  | 0, _ => by
    change (Functor.Monoidal.εIso F).hom ≫ F.map (𝟙 (𝟙_ C)) =
      𝟙 (𝟙_ D) ≫ (Functor.Monoidal.εIso F).hom
    rw [F.map_id, Category.id_comp, Category.comp_id]
  | n + 1, f => by
    change (F.obj X ◁ (BraidRep.tensorPowIso F X n).hom ≫ μ F X (BraidRep.tensorPow X n)) ≫
        F.map (f 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => f j.succ) =
      (F.map (f 0) ⊗ₘ braidClosureValue.tensorPowMap n fun j => F.map (f j.succ)) ≫
        F.obj X ◁ (BraidRep.tensorPowIso F X n).hom ≫ μ F X (BraidRep.tensorPow X n)
    rw [Category.assoc, ← μ_natural, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, map_tensorPowMap F X n fun j => f j.succ,
      Category.id_comp, Category.comp_id]

/-- An isomorphism that intertwines two families of endomorphisms intertwines their tensor
products. -/
theorem tensorPowMap_conj {X Y : C} (e : X ≅ Y) :
    ∀ (n : ℕ) (f : Fin n → (X ⟶ X)) (g : Fin n → (Y ⟶ Y)),
      (∀ j, f j ≫ e.hom = e.hom ≫ g j) →
      braidClosureValue.tensorPowMap n f ≫ (BraidRep.tensorPowCongr e n).hom =
        (BraidRep.tensorPowCongr e n).hom ≫ braidClosureValue.tensorPowMap n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change (f 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => f j.succ) ≫
        (e.hom ⊗ₘ (BraidRep.tensorPowCongr e n).hom) =
      (e.hom ⊗ₘ (BraidRep.tensorPowCongr e n).hom) ≫
        (g 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => g j.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h 0,
      tensorPowMap_conj e n _ _ fun j => h j.succ]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [BraidedCategory C] [BraidedCategory D] [RightRigidCategory C] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A twist-preserving braided linear functor that is faithful preserves the scalar of a
coloured closed braid. -/
theorem endScalar_colouredTrace_map (h : PreservesTwist F θ θ') {I : Type*} (V : I → C)
    [HasBiproduct V] [HasBiproduct fun i => F.obj (V i)] [PreservesBiproduct V F] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    endScalar k (braidClosureValue.colouredTrace θ' (fun i => F.obj (V i)) w col) =
      endScalar k (braidClosureValue.colouredTrace θ V w col) := by
  set b := Braid.BraidGroup.mk n (FreeGroup.mk w)
  set e : F.obj (⨁ V) ≅ ⨁ fun i => F.obj (V i) := F.mapBiproduct V
  have hcut : ∀ i, F.map (biproduct.π V i ≫ biproduct.ι V i) ≫ e.hom =
      e.hom ≫ biproduct.π (fun i => F.obj (V i)) i ≫ biproduct.ι (fun i => F.obj (V i)) i := by
    intro i
    have h₁ : e.hom ≫ biproduct.π (fun i => F.obj (V i)) i = F.map (biproduct.π V i) :=
      biproduct.lift_π _ _
    have h₂ : biproduct.ι (fun i => F.obj (V i)) i ≫ e.inv = F.map (biproduct.ι V i) :=
      biproduct.ι_desc _ _
    rw [reassoc_of% h₁, F.map_comp, Category.assoc, ← h₂, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  set p : Fin n → (⨁ V ⟶ ⨁ V) := fun a =>
    biproduct.π V (col (Component.mk w a)) ≫ biproduct.ι V (col (Component.mk w a))
  set q : Fin n → ((⨁ fun i => F.obj (V i)) ⟶ ⨁ fun i => F.obj (V i)) := fun a =>
    biproduct.π (fun i => F.obj (V i)) (col (Component.mk w a)) ≫
      biproduct.ι (fun i => F.obj (V i)) (col (Component.mk w a))
  have hrep : (BraidRep.rep (⨁ fun i => F.obj (V i)) n b).hom =
      (BraidRep.tensorPowCongr e n).inv ≫ (BraidRep.rep (F.obj (⨁ V)) n b).hom ≫
        (BraidRep.tensorPowCongr e n).hom := by
    rw [← BraidRep.conjAut_comp_rep e n]
    rfl
  have hT : braidClosureValue.tensorPowMap n q ≫ (BraidRep.rep (⨁ fun i => F.obj (V i)) n b).hom =
      (BraidRep.tensorPowCongr e n).inv ≫
        (braidClosureValue.tensorPowMap n (fun a => F.map (p a)) ≫
          (BraidRep.rep (F.obj (⨁ V)) n b).hom) ≫ (BraidRep.tensorPowCongr e n).hom := by
    rw [hrep, ← Category.assoc (BraidRep.tensorPowCongr e n).inv]
    have := tensorPowMap_conj e n (fun a => F.map (p a)) q fun a => hcut _
    rw [Category.assoc, ← cancel_epi (BraidRep.tensorPowCongr e n).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% this, Iso.hom_inv_id_assoc]
  have hF : braidClosureValue.tensorPowMap n (fun a => F.map (p a)) ≫
      (BraidRep.rep (F.obj (⨁ V)) n b).hom =
      (BraidRep.tensorPowIso F (⨁ V) n).hom ≫
        F.map (braidClosureValue.tensorPowMap n p ≫ (BraidRep.rep (⨁ V) n b).hom) ≫
          (BraidRep.tensorPowIso F (⨁ V) n).inv := by
    rw [F.map_comp, Category.assoc, reassoc_of% map_tensorPowMap F (⨁ V) n p,
      ← BraidRep.mapAutTensorPow_rep F (⨁ V) n b, BraidRep.mapAutTensorPow_hom]
  rw [braidClosureValue.colouredTrace, braidClosureValue.colouredTrace, hT, ribbonTrace_conj, hF]
  have hc := ribbonTrace_conj θ' (BraidRep.tensorPowIso F (⨁ V) n).symm
    (F.map (braidClosureValue.tensorPowMap n p ≫ (BraidRep.rep (⨁ V) n b).hom))
  rw [Iso.symm_inv, Iso.symm_hom] at hc
  rw [hc, ribbonTrace_map F h, endScalar_unit_map]

/-- An additive functor preserves the direct sum of a finite family in any universe. -/
theorem preservesBiproduct_of_additive {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (F : C ⥤ D) [F.Additive] {I : Type*}
    [Fintype I] (V : I → C) : PreservesBiproduct V F where
  preserves := fun {b} hb => ⟨isBilimitOfTotal _ (by
    refine ((Finset.sum_congr rfl fun x _ => (F.map_comp (b.π x) (b.ι x)).symm).trans
      (F.map_sum _ _).symm).trans ?_
    exact (congrArg F.map (IsBilimit.total hb)).trans (F.map_id _))⟩

/-- A twist-preserving braided linear functor that is faithful preserves Kirby sums. -/
theorem kirbySum_map (h : PreservesTwist F θ θ') {I : Type*} [Fintype I] (V : I → C)
    [HasBiproduct V] [HasBiproduct fun i => F.obj (V i)] [PreservesBiproduct V F] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue.kirbySum k θ' (fun i => F.obj (V i)) w =
      braidClosureValue.kirbySum k θ V w := by
  simp only [braidClosureValue.kirbySum, ribbonScalarDim_map k F h,
    endScalar_colouredTrace_map k F h V w]

/-- A twist-preserving braided linear functor that is faithful preserves the Gauss sum of the
inverse twists. -/
theorem gaussSumInv_map (h : PreservesTwist F θ θ') {I : Type*} [Fintype I] (V : I → C) :
    braidClosureValue.gaussSumInv k θ' (fun i => F.obj (V i)) =
      braidClosureValue.gaussSumInv k θ V := by
  simp only [braidClosureValue.gaussSumInv, ribbonScalarDim_map k F h, twistScalar_map k F h]

end ReshetikhinTuraev

end
