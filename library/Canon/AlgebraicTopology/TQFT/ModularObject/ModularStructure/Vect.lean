/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Mat.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.TQFT.ModularObject.ModularStructure
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.Contraction

noncomputable section

universe w

namespace Bordism

open CategoryTheory MonoidalCategory Limits Idempotents
open scoped CategoryTheory.Mat_ CategoryTheory.Idempotents.Karoubi

section MatLift

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [HasFiniteBiproducts D] (F : C ⥤ D) [F.Additive]

attribute [local simp] biproduct.lift_desc in
def matLift : Mat_ C ⥤ D where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

instance : (matLift F).Additive where
  map_add {X Y f g} := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j + g i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (biproduct.matrix (fun i j => F.map (f i j)) +
        biproduct.matrix (fun i j => F.map (g i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc,
      biproduct.matrix_π, biproduct.ι_desc, F.map_add]

instance [F.Faithful] : (matLift F).Faithful where
  map_injective {X Y f g} h := Mat_.hom_ext _ _ fun i j => F.map_injective (by
    have h' := congrArg (fun m => biproduct.ι (fun i => F.obj (X.X i)) i ≫ m ≫
      biproduct.π (fun j => F.obj (Y.X j)) j) h
    change biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j)) ≫ biproduct.π _ j =
      biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (g i j)) ≫ biproduct.π _ j at h'
    rwa [biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc] at h')

instance [F.Full] : (matLift F).Full where
  map_surjective {X Y} g := ⟨fun i j => F.preimage
    (biproduct.ι (fun i => F.obj (X.X i)) i ≫ g ≫ biproduct.π (fun j => F.obj (Y.X j)) j), by
    change biproduct.matrix _ = _
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc, Functor.map_preimage]
    exact (Category.assoc _ _ _).symm⟩

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

instance [F.Linear k] : (matLift F).Linear k where
  map_smul {X Y} f r := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (r • f i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (r • biproduct.matrix (fun i j => F.map (f i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Linear.smul_comp, Linear.comp_smul, biproduct.matrix_π,
      biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc, F.map_smul]

end MatLift

section Extension

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [IsIdempotentComplete D] (G : C ⥤ D)

instance [G.Additive] : ((functorExtension C D).obj G).Additive := by
  have : ((functorExtension₂ C D).obj G).Additive :=
    ⟨fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f))⟩
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Additive
  infer_instance

instance [G.Faithful] : ((functorExtension C D).obj G).Faithful := by
  have : ((functorExtension₂ C D).obj G).Faithful :=
    ⟨fun h => Karoubi.hom_ext _ _ (G.map_injective (congrArg Karoubi.Hom.f h))⟩
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Faithful
  infer_instance

instance [G.Full] [G.Faithful] : ((functorExtension C D).obj G).Full := by
  have : ((functorExtension₂ C D).obj G).Full := ⟨fun {P Q} g => ⟨⟨G.preimage g.f,
    G.map_injective (by rw [G.map_comp, G.map_comp]; erw [G.map_preimage]; exact g.comm)⟩,
    Karoubi.hom_ext _ _ (G.map_preimage g.f)⟩⟩
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Full
  infer_instance

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

instance [G.Additive] [G.Linear k] : ((functorExtension C D).obj G).Linear k := by
  have : (toKaroubiEquivalence D).functor.Linear k := ⟨fun _ _ => Karoubi.hom_ext _ _ rfl⟩
  have : ((functorExtension₂ C D).obj G).Linear k :=
    ⟨fun f r => Karoubi.hom_ext _ _ (Functor.Linear.map_smul f.f r)⟩
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Linear k
  infer_instance

instance asEquivalence_functor_additive (F : C ⥤ D) [F.IsEquivalence] [F.Additive] :
    F.asEquivalence.functor.Additive := ‹F.Additive›

instance asEquivalence_functor_linear (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    F.asEquivalence.functor.Linear k := ‹F.Linear k›

def rescaleAdj {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (adj : F ⊣ G) (c c' : k) (h : c * c' = 1) : F ⊣ G where
  unit := c • adj.unit
  counit := c' • adj.counit
  left_triangle_components X := by
    rw [NatTrans.app_smul, NatTrans.app_smul, F.map_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, adj.left_triangle_components, h, one_smul]
  right_triangle_components Y := by
    rw [NatTrans.app_smul, NatTrans.app_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, adj.right_triangle_components, h, one_smul]

end Extension

section Vect

variable (k : Type w) [Field k]

instance FGModuleCat.isCauchyComplete : IsCauchyComplete (FGModuleCat.{w} k) :=
  { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

instance : (tensorUnitFunctor k (FGModuleCat.{w} k)).Faithful where
  map_injective {_ _ a b} h := by
    have h' : (a : k) * 1 = (b : k) * 1 := congrArg
      (fun f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k) => (f.hom.hom (1 : k) : k)) h
    exact (mul_one _).symm.trans (h'.trans (mul_one _))

instance : (tensorUnitFunctor k (FGModuleCat.{w} k)).Full where
  map_surjective {_ _} g := ⟨(g.hom.hom (1 : k) : k), by
    ext
    exact mul_one (show k from g.hom.hom (1 : k))⟩

def vectUnit : (unitCategory k).carrier ⥤ FGModuleCat.{w} k :=
  (functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))

instance : (vectUnit k).Additive :=
  inferInstanceAs ((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Additive

instance : (vectUnit k).Linear k :=
  inferInstanceAs (((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Linear k)

instance : (vectUnit k).IsEquivalence :=
  have hsum : ∀ (V W : FGModuleCat.{w} k) {ι : Type} (s : Finset ι) (f : ι → (V ⟶ W)) (v : V),
      (∑ j ∈ s, f j).hom.hom v = ∑ j ∈ s, (f j).hom.hom v := by
    intro V W ι s f v
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  let b : ∀ V : FGModuleCat.{w} k,
      Bicone fun _ : Fin (Module.finrank k V) => 𝟙_ (FGModuleCat.{w} k) := fun V =>
    { pt := V
      π := fun i => ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis k V).coord i))
      ι := fun i => ObjectProperty.homMk (ModuleCat.ofHom
        (LinearMap.toSpanSingleton k V (Module.finBasis k V i)))
      ι_π := fun i j => by
        ext
        by_cases h : i = j
        · subst h; simp
        · rw [dif_neg h]; simp [h] }
  let hb : ∀ V, (b V).IsBilimit := fun V => isBilimitOfTotal _ (by
    ext v
    refine (hsum V V Finset.univ (fun j => (b V).π j ≫ (b V).ι j) v).trans ?_
    change ∑ x, (Module.finBasis k V).repr v x • Module.finBasis k V x = v
    exact (Module.finBasis k V).sum_repr v)
  let e : toKaroubi (Mat_ (SingleObj k)) ⋙ vectUnit k ≅
      matLift (tensorUnitFunctor k (FGModuleCat.{w} k)) :=
    Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso
        (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).app
          (matLift (tensorUnitFunctor k (FGModuleCat.{w} k))))
        (toKaroubiEquivalence (FGModuleCat.{w} k)).inverse ≪≫
      Functor.isoWhiskerLeft (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))
        (toKaroubiEquivalence (FGModuleCat.{w} k)).unitIso.symm ≪≫ Functor.rightUnitor _
  { faithful := inferInstanceAs ((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
      (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Faithful
    full := inferInstanceAs ((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
      (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Full
    essSurj := ⟨fun V => ⟨(toKaroubi _).obj ⟨Fin (Module.finrank k V), fun _ => SingleObj.star k⟩,
      ⟨e.app _ ≪≫ (biproduct.uniqueUpToIso _ (hb V)).symm⟩⟩⟩ }

instance : (tensorPure k (FGModuleCat.{w} k)).Linear k where
  map_smul {_ _} f r := by dsimp only [tensorPure]; exact map_smul _ _ _

instance : (tensorLift k (FGModuleCat.{w} k)).Linear k := by
  change ((functorExtension (Mat_ (LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)))
    (FGModuleCat.{w} k)).obj (matLift (tensorPure k (FGModuleCat.{w} k)))).Linear k
  infer_instance

instance : (tensorLift k (FGModuleCat.{w} k)).IsEquivalence :=
  let e : ∀ V W : FGModuleCat.{w} k, (V ⟶ W) ≃ₗ[k] (V →ₗ[k] W) := fun _ _ =>
    { toFun := fun f => f.hom.hom
      invFun := fun g => ObjectProperty.homMk (ModuleCat.ofHom g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqv : ∀ X Y : LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k), (X ⟶ Y) ≃ₗ[k]
      ((tensorPure k (FGModuleCat.{w} k)).obj X ⟶ (tensorPure k (FGModuleCat.{w} k)).obj Y) :=
    fun X Y => TensorProduct.congr (e _ _) (e _ _) ≪≫ₗ
      homTensorHomEquiv k X.fst X.snd Y.fst Y.snd ≪≫ₗ (e (X.fst ⊗ X.snd) (Y.fst ⊗ Y.snd)).symm
  have hmap : ∀ X Y (f : X ⟶ Y), (tensorPure k (FGModuleCat.{w} k)).map f = eqv X Y f := by
    intro X Y f
    induction f using TensorProduct.induction_on with
    | zero => exact (Functor.map_zero _ _ _).trans (map_zero _).symm
    | add f g hf hg => rw [Functor.map_add, hf, hg, map_add]
    | tmul a b =>
      apply FGModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      change (a.hom ⊗ₘ b.hom).hom (x ⊗ₜ y) =
        (homTensorHomEquiv k X.fst X.snd Y.fst Y.snd (a.hom.hom ⊗ₜ b.hom.hom)) (x ⊗ₜ y)
      rw [homTensorHomEquiv_apply, ModuleCat.hom_tensorHom]
      exact TensorProduct.map_tmul _ _ _ _
  haveI : (tensorPure k (FGModuleCat.{w} k)).Faithful :=
    ⟨fun {X Y f g} h => (eqv X Y).injective (by rw [← hmap, ← hmap, h])⟩
  haveI : (tensorPure k (FGModuleCat.{w} k)).Full :=
    ⟨fun {X Y} g => ⟨(eqv X Y).symm g, by rw [hmap, LinearEquiv.apply_symm_apply]⟩⟩
  { faithful := inferInstanceAs ((functorExtension (Mat_ (LinearTensor k (FGModuleCat.{w} k)
      (FGModuleCat.{w} k))) (FGModuleCat.{w} k)).obj
        (matLift (tensorPure k (FGModuleCat.{w} k)))).Faithful
    full := inferInstanceAs ((functorExtension (Mat_ (LinearTensor k (FGModuleCat.{w} k)
      (FGModuleCat.{w} k))) (FGModuleCat.{w} k)).obj
        (matLift (tensorPure k (FGModuleCat.{w} k)))).Full
    essSurj := ⟨fun V => ⟨cauchyTensor.pure k V (𝟙_ _),
      ⟨(cauchyCompletion.liftIso k _ (tensorPure k _)).app ⟨V, 𝟙_ _⟩ ≪≫ ρ_ V⟩⟩⟩ }

variable [IsAlgClosed k]

abbrev ModularData.vect (p : k) (hp : p ≠ 0) : ModularData.{w, w + 1} k where
  S := { carrier := FGModuleCat.{w} k }
  monoidal := inferInstanceAs (MonoidalCategory (FGModuleCat.{w} k))
  monoidalPreadditive := inferInstanceAs (MonoidalPreadditive (FGModuleCat.{w} k))
  monoidalLinear := inferInstanceAs (MonoidalLinear k (FGModuleCat.{w} k))
  braided := inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))
  balanced := show BalancedCategory (FGModuleCat.{w} k) from
    { twist := fun X => Iso.refl X
      twist_naturality := fun f => by simp
      twist_tensor := fun X Y => by simp }
  copants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse
  cap := (vectUnit k).asEquivalence.inverse
  unit := vectUnit k
  unitIso := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Mat_.embedding _)
      (Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso
          (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).app
            (matLift (tensorUnitFunctor k (FGModuleCat.{w} k))))
          (toKaroubiEquivalence (FGModuleCat.{w} k)).inverse ≪≫
        Functor.isoWhiskerLeft (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))
          (toKaroubiEquivalence (FGModuleCat.{w} k)).unitIso.symm ≪≫ Functor.rightUnitor _) ≪≫
    NatIso.ofComponents (fun X => show (⨁ fun _ : PUnit.{1} =>
        (tensorUnitFunctor k (FGModuleCat.{w} k)).obj X) ≅ _ from
      { hom := biproduct.desc fun _ => 𝟙 _
        inv := biproduct.lift fun _ => 𝟙 _
        hom_inv_id := by
          refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
          cases i; cases j; simp
        inv_hom_id := by rw [biproduct.lift_desc]; simp }) (fun {X Y} f => by
      change biproduct.matrix (fun _ _ => (tensorUnitFunctor k (FGModuleCat.{w} k)).map f) ≫
          biproduct.desc (fun _ => 𝟙 _) = biproduct.desc (fun _ => 𝟙 _) ≫
        (tensorUnitFunctor k (FGModuleCat.{w} k)).map f
      refine biproduct.hom_ext' _ _ fun i => ?_
      cases i
      simp only [biproduct.matrix_desc]
      erw [biproduct.ι_desc, biproduct.ι_desc_assoc, Category.id_comp]
      simp)
  copantsAdditive :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Additive)
  copantsLinear :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Linear k)
  capAdditive := (inferInstance : (vectUnit k).asEquivalence.inverse.Additive)
  capLinear := (inferInstance : (vectUnit k).asEquivalence.inverse.Linear k)
  unitAdditive := (inferInstance : (vectUnit k).Additive)
  unitLinear := (inferInstance : (vectUnit k).Linear k)
  mulCopants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.toAdjunction
  copantsMul := rescaleAdj k (F := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse)
    (G := tensorLift k (FGModuleCat.{w} k))
    (tensorLift k (FGModuleCat.{w} k)).asEquivalence.symm.toAdjunction p⁻¹ p (inv_mul_cancel₀ hp)
  unitCap := (vectUnit k).asEquivalence.toAdjunction
  capUnit := rescaleAdj k (F := (vectUnit k).asEquivalence.inverse) (G := vectUnit k)
    (vectUnit k).asEquivalence.symm.toAdjunction p p⁻¹ (mul_inv_cancel₀ hp)

private theorem phi_phiInv_of_scalars (M : ModularData.{w, w + 1} k) (a b : k) (hab : a * b = 1)
    (h₁ : ∀ X, M.mulCopants.counit.app X ≫ M.copantsMul.unit.app X = a • 𝟙 _)
    (h₂ : ∀ Y, M.mulCopants.unit.app Y ≫ M.copantsMul.counit.app Y = b • 𝟙 _)
    (h₃ : ∀ X, M.copantsMul.unit.app X ≫ M.mulCopants.counit.app X = a • 𝟙 _)
    (h₄ : ∀ Y, M.copantsMul.counit.app Y ≫ M.mulCopants.unit.app Y = b • 𝟙 _)
    {F : (cauchyTensor k M.S.carrier M.S.carrier).carrier ⥤
      (cauchyTensor k M.S.carrier M.S.carrier).carrier}
    {G : M.S.carrier ⥤ M.S.carrier} [G.Additive] [G.Linear k]
    (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G) :
    M.phi e ≫ M.phiInv e = 𝟙 _ ∧ M.phiInv e ≫ M.phi e = 𝟙 _ := by
  constructor <;> ext X <;>
    simp only [ModularData.phi, ModularData.phiInv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_map, NatTrans.id_app, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp, h₁, h₂, h₃,
      reassoc_of% h₄, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_app,
      Iso.inv_hom_id_app_assoc, smul_smul, hab, mul_comm b a, one_smul] <;>
    rfl

def ModularStructure.vect (p : k) (hp : p * p = 1) : ModularStructure.{w, w + 1} k :=
  have e₂ : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.toAdjunction.counit =
      (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom := rfl
  have e₃ : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.symm.toAdjunction.unit =
      (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv := rfl
  have e₁ : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.toAdjunction.unit =
      (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom := rfl
  have e₄ : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.symm.toAdjunction.counit =
      (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv := rfl
  have u₁ : (vectUnit k).asEquivalence.toAdjunction.counit =
      (vectUnit k).asEquivalence.counitIso.hom := rfl
  have u₂ : (vectUnit k).asEquivalence.symm.toAdjunction.unit =
      (vectUnit k).asEquivalence.counitIso.inv := rfl
  have hendo : ∀ {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] (a b : k)
      (τ σ : 𝟭 C ⟶ 𝟭 C), (∀ X, τ.app X = a • 𝟙 X) → (∀ X, σ.app X = b • 𝟙 X) →
      ∀ P : (cauchyTensor k C C).carrier, (cauchyTensor.endo k τ σ).app P = (a * b) • 𝟙 P := by
    intro C _ _ _ a b τ σ hτ hσ P
    change Karoubi (Mat_ (LinearTensor k C C)) at P
    refine Karoubi.hom_ext _ _ ?_
    have hM : (fun i j => 𝟙 P.X i j ≫ τ.app (P.X.X j).fst ⊗ₜ[k] σ.app (P.X.X j).snd :
        P.X ⟶ P.X) = (a * b) • 𝟙 P.X := Mat_.hom_ext _ _ fun i j => by
      change 𝟙 P.X i j ≫ τ.app (P.X.X j).fst ⊗ₜ[k] σ.app (P.X.X j).snd = (a * b) • 𝟙 P.X i j
      rw [hτ, hσ, TensorProduct.smul_tmul_smul, ← LinearTensor.id_def, Linear.comp_smul,
        Category.comp_id]
    change P.p ≫ (fun i j => 𝟙 P.X i j ≫ τ.app (P.X.X j).fst ⊗ₜ[k] σ.app (P.X.X j).snd :
      P.X ⟶ P.X) = (a * b) • P.p
    rw [hM, Linear.comp_smul, Category.comp_id]
  have hhandle : ∀ (q : k) (hq : q ≠ 0), q * q = 1 → ∀ (a b : k)
      (τ σ : 𝟭 (FGModuleCat.{w} k) ⟶ 𝟭 (FGModuleCat.{w} k)),
      (∀ X, τ.app X = a • 𝟙 X) → (∀ X, σ.app X = b • 𝟙 X) →
      ∀ A, (ModularData.vect k q hq).handle τ σ A = (q⁻¹ * (a * b)) • 𝟙 A := by
    intro q hq hq2 a b τ σ hτ hσ A
    simp only [ModularData.handle, rescaleAdj, e₂, e₃, hendo a b τ σ hτ hσ, Functor.map_smul,
      Linear.smul_comp, Linear.comp_smul, inv_eq_of_mul_eq_one_right hq2]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.app_smul, Linear.smul_comp,
      Iso.inv_hom_id_app, smul_smul, mul_comm]
    rfl
  have hpmu : ∀ (q : k) (hq : q ≠ 0), q * q = 1 → ∀ X,
      (ModularData.vect k q hq).pmu.app X = q⁻¹ • 𝟙 X := by
    intro q hq hq2 X
    simp only [ModularData.pmu, rescaleAdj, u₁, u₂, inv_eq_of_mul_eq_one_right hq2]
    erw [NatTrans.comp_app, NatTrans.app_smul, Linear.smul_comp, Iso.inv_hom_id_app]
    rfl
  have hphi : ∀ (q : k) (hq : q ≠ 0), q * q = 1 → ∀ {F : (cauchyTensor k (FGModuleCat.{w} k)
      (FGModuleCat.{w} k)).carrier ⥤ (cauchyTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)).carrier}
      {G : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k} [G.Additive] [G.Linear k]
      (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G),
      (ModularData.vect k q hq).phi e ≫ (ModularData.vect k q hq).phiInv e = 𝟙 _ ∧
        (ModularData.vect k q hq).phiInv e ≫ (ModularData.vect k q hq).phi e = 𝟙 _ := by
    intro q hq _ F G _ _ e
    exact phi_phiInv_of_scalars k (ModularData.vect k q hq) q⁻¹ q (inv_mul_cancel₀ hq)
      (fun X => (Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg _ ((tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom_inv_id_app X)))
      (fun Y => (Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg _ ((tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom_inv_id_app Y)))
      (fun X => (Linear.smul_comp _ _ _ _ _ _).trans
        (congrArg _ ((tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app X)))
      (fun Y => (Linear.smul_comp _ _ _ _ _ _).trans
        (congrArg _ ((tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv_hom_id_app Y))) e
  have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have h1 : ∀ X : FGModuleCat.{w} k, 𝟙 X = (1 : k) • 𝟙 X := fun X => (one_smul k _).symm
  { toModularData := ModularData.vect k p hp0
    phiL_phiInv A := (hphi p hp0 hp _).1
    phiInv_phiL A := (hphi p hp0 hp _).2
    phiR_phiInv B := (hphi p hp0 hp _).1
    phiInv_phiR B := (hphi p hp0 hp _).2
    ribbon A B := congrArg _ (by
      change 𝟙 A ▷ B = A ◁ 𝟙 B
      rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id])
    pivotal := by
      rw [hhandle p hp0 hp 1 _ (𝟙 _) _ h1 (hpmu p hp0 hp), one_mul,
        inv_eq_of_mul_eq_one_right hp, hp, one_smul]
      exact (ModularData.vect k p hp0).cap.map_id _
    pivotal' := by
      rw [hhandle p hp0 hp _ 1 _ (𝟙 _) (hpmu p hp0 hp) h1, mul_one,
        inv_eq_of_mul_eq_one_right hp, hp, one_smul]
      exact (ModularData.vect k p hp0).cap.map_id _
    modular A := by
      rw [hhandle p hp0 hp 1 1 _ _ h1 h1, hpmu p hp0 hp, mul_one, mul_one]
    modular' A := by
      rw [hhandle p hp0 hp 1 1 _ _ h1 h1, hpmu p hp0 hp, mul_one, mul_one] }

end Vect

end Bordism
