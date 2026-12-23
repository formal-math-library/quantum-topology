/-
Tensoring with a bimodule, as a functor; invertible bimodules.
-/
import Canon.Lemmas.Bimod.TensorPi

/-!
# Tensoring with a bimodule

* `Bimod.tensorLeftFunctor M T`: the functor `N ↦ M ⊗_S N` from `S`-`T`-bimodules to
  `R`-`T`-bimodules, and `Bimod.tensorRightFunctor N R`: the functor `M ↦ M ⊗_S N`.  They are
  additive, and linear when the category is.
* `Bimod.bijective_map_tensorLeftFunctor`, `Bimod.bijective_map_tensorRightFunctor`: tensoring
  with an invertible bimodule is bijective on morphisms.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor `N ↦ M ⊗_S N` on `S`-`T`-bimodules. -/
noncomputable def tensorLeftFunctor {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    Bimod S T ⥤ Bimod R T where
  obj N := M.tensorBimod N
  map f := whiskerLeft M f
  map_id _ := whiskerLeft_id_bimod
  map_comp f g := whiskerLeft_comp_bimod M f g

/-- The functor `M ↦ M ⊗_S N` on `R`-`S`-bimodules. -/
noncomputable def tensorRightFunctor {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    Bimod R S ⥤ Bimod R T where
  obj M := M.tensorBimod N
  map f := whiskerRight f N
  map_id _ := id_whiskerRight_bimod
  map_comp f g := comp_whiskerRight_bimod f g N

/-- An endofunctor isomorphic to the identity is bijective on morphisms. -/
theorem bijective_map_of_iso_id {𝒜 : Type*} [Category 𝒜] {F : 𝒜 ⥤ 𝒜} (e : F ≅ 𝟭 𝒜) (X Y : 𝒜) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  have : F.IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.FullyFaithful.map_bijective (Functor.FullyFaithful.ofFullyFaithful F) X Y

/-- A functor with a functor inverse to it on both sides, up to isomorphism, is bijective on
morphisms. -/
theorem bijective_map_of_inverse {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒜)
    (e₁ : F ⋙ G ≅ 𝟭 𝒜) (e₂ : G ⋙ F ≅ 𝟭 ℬ) (X Y : 𝒜) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  have h₁ := bijective_map_of_iso_id e₁ X Y
  have h₂ := bijective_map_of_iso_id e₂ (F.obj X) (F.obj Y)
  refine ⟨Function.Injective.of_comp (f := G.map) h₁.1, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h₁.2 (G.map y)
  exact ⟨x, Function.Injective.of_comp (f := F.map) h₂.1 hx⟩

/-- Tensoring on the left with an invertible bimodule is bijective on morphisms. -/
theorem bijective_map_tensorLeftFunctor {R S : Mon C} (M : Bimod R S) (N : Bimod S R)
    (e : M.tensorBimod N ≅ regular R) (e' : N.tensorBimod M ≅ regular S) (T : Mon C)
    (X Y : Bimod S T) :
    Function.Bijective ((tensorLeftFunctor M T).map :
      (X ⟶ Y) → (M.tensorBimod X ⟶ M.tensorBimod Y)) :=
  bijective_map_of_inverse (tensorLeftFunctor M T) (tensorLeftFunctor N T)
    (NatIso.ofComponents (fun X => (associatorBimod N M X).symm ≪≫
        (tensorRightFunctor X S).mapIso e' ≪≫ leftUnitorBimod X) (fun {X Y} f => by
      change whiskerLeft N (whiskerLeft M f) ≫ (associatorBimod N M Y).inv ≫
          whiskerRight e'.hom Y ≫ (leftUnitorBimod Y).hom =
        ((associatorBimod N M X).inv ≫ whiskerRight e'.hom X ≫ (leftUnitorBimod X).hom) ≫ f
      rw [← cancel_epi (associatorBimod N M X).hom, ← Category.assoc, ← Category.assoc,
        Category.assoc _ (whiskerLeft N (whiskerLeft M f)), ← comp_whiskerLeft_bimod,
        Category.assoc, ← Category.assoc (whiskerLeft _ f), whisker_exchange_bimod,
        Category.assoc, id_whiskerLeft_bimod, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      simp))
    (NatIso.ofComponents (fun X => (associatorBimod M N X).symm ≪≫
        (tensorRightFunctor X R).mapIso e ≪≫ leftUnitorBimod X) (fun {X Y} f => by
      change whiskerLeft M (whiskerLeft N f) ≫ (associatorBimod M N Y).inv ≫
          whiskerRight e.hom Y ≫ (leftUnitorBimod Y).hom =
        ((associatorBimod M N X).inv ≫ whiskerRight e.hom X ≫ (leftUnitorBimod X).hom) ≫ f
      rw [← cancel_epi (associatorBimod M N X).hom, ← Category.assoc, ← Category.assoc,
        Category.assoc _ (whiskerLeft M (whiskerLeft N f)), ← comp_whiskerLeft_bimod,
        Category.assoc, ← Category.assoc (whiskerLeft _ f), whisker_exchange_bimod,
        Category.assoc, id_whiskerLeft_bimod, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      simp)) X Y

/-- Tensoring on the right with an invertible bimodule is bijective on morphisms. -/
theorem bijective_map_tensorRightFunctor {R S : Mon C} (M : Bimod R S) (N : Bimod S R)
    (e : M.tensorBimod N ≅ regular R) (e' : N.tensorBimod M ≅ regular S) (W : Mon C)
    (X Y : Bimod W R) :
    Function.Bijective ((tensorRightFunctor M W).map :
      (X ⟶ Y) → (X.tensorBimod M ⟶ Y.tensorBimod M)) :=
  bijective_map_of_inverse (tensorRightFunctor M W) (tensorRightFunctor N W)
    (NatIso.ofComponents (fun X => associatorBimod X M N ≪≫
        (tensorLeftFunctor X R).mapIso e ≪≫ rightUnitorBimod X) (fun {X Y} f => by
      change whiskerRight (whiskerRight f M) N ≫ (associatorBimod Y M N).hom ≫
          whiskerLeft Y e.hom ≫ (rightUnitorBimod Y).hom =
        ((associatorBimod X M N).hom ≫ whiskerLeft X e.hom ≫ (rightUnitorBimod X).hom) ≫ f
      rw [← cancel_epi (associatorBimod X M N).inv, ← Category.assoc, ← Category.assoc,
        Category.assoc _ (whiskerRight (whiskerRight f M) N), ← whiskerRight_comp_bimod,
        ← Category.assoc (whiskerRight f _), ← whisker_exchange_bimod,
        Category.assoc, whiskerRight_id_bimod, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      simp))
    (NatIso.ofComponents (fun X => associatorBimod X N M ≪≫
        (tensorLeftFunctor X S).mapIso e' ≪≫ rightUnitorBimod X) (fun {X Y} f => by
      change whiskerRight (whiskerRight f N) M ≫ (associatorBimod Y N M).hom ≫
          whiskerLeft Y e'.hom ≫ (rightUnitorBimod Y).hom =
        ((associatorBimod X N M).hom ≫ whiskerLeft X e'.hom ≫ (rightUnitorBimod X).hom) ≫ f
      rw [← cancel_epi (associatorBimod X N M).inv, ← Category.assoc, ← Category.assoc,
        Category.assoc _ (whiskerRight (whiskerRight f N) M), ← whiskerRight_comp_bimod,
        ← Category.assoc (whiskerRight f _), ← whisker_exchange_bimod,
        Category.assoc, whiskerRight_id_bimod, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      simp)) X Y

section Linear

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensoring on the left with a bimodule is additive. -/
instance tensorLeftFunctor_additive {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    (tensorLeftFunctor M T).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    change (whiskerLeft M (f + g)).hom = (whiskerLeft M f).hom + (whiskerLeft M g).hom
    rw [← cancel_epi (tensorπ M X), Preadditive.comp_add, tensorπ_whiskerLeft_hom,
      tensorπ_whiskerLeft_hom, tensorπ_whiskerLeft_hom, ← Preadditive.add_comp]
    exact congrArg (· ≫ _) (MonoidalPreadditive.whiskerLeft_add ..)

/-- Tensoring on the right with a bimodule is additive. -/
instance tensorRightFunctor_additive {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    (tensorRightFunctor N R).Additive where
  map_add {X Y f g} := by
    apply hom_ext
    change (whiskerRight (f + g) N).hom = (whiskerRight f N).hom + (whiskerRight g N).hom
    rw [← cancel_epi (tensorπ X N), Preadditive.comp_add, tensorπ_whiskerRight_hom,
      tensorπ_whiskerRight_hom, tensorπ_whiskerRight_hom, ← Preadditive.add_comp]
    exact congrArg (· ≫ _) (MonoidalPreadditive.add_whiskerRight ..)

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Tensoring on the left with a bimodule is linear. -/
instance tensorLeftFunctor_linear {R S : Mon C} (M : Bimod R S) (T : Mon C) :
    (tensorLeftFunctor M T).Linear k where
  map_smul {X Y} f r := by
    apply hom_ext
    change (whiskerLeft M (r • f)).hom = r • (whiskerLeft M f).hom
    rw [← cancel_epi (tensorπ M X), Linear.comp_smul, tensorπ_whiskerLeft_hom,
      tensorπ_whiskerLeft_hom, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (MonoidalLinear.whiskerLeft_smul ..)

/-- Tensoring on the right with a bimodule is linear. -/
instance tensorRightFunctor_linear {S T : Mon C} (N : Bimod S T) (R : Mon C) :
    (tensorRightFunctor N R).Linear k where
  map_smul {X Y} f r := by
    apply hom_ext
    change (whiskerRight (r • f) N).hom = r • (whiskerRight f N).hom
    rw [← cancel_epi (tensorπ X N), Linear.comp_smul, tensorπ_whiskerRight_hom,
      tensorπ_whiskerRight_hom, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (MonoidalLinear.smul_whiskerRight ..)

end Linear

end Bimod
