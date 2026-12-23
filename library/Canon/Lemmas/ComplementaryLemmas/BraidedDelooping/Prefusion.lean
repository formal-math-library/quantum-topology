import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.MonoidalDelooping
import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.Bicategory.Presemisimple.RepPresemisimple

/-!
# The delooping of a braided fusion category is a prefusion 2-category

The delooping of a braided fusion category is a linear monoidal 2-category, its underlying
2-category is finite presemisimple, its object has a dual and the identity of its unit is simple.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits HigherFusion TensorCat

namespace ComplementaryLemmas.BraidedDelooping

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

section Linear

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [MonoidalCategory B] [Preadditive B]
  [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

/-- The delooping of a linear braided category with finite-dimensional spaces of morphisms is a
linear monoidal 2-category. -/
theorem isLinear (h : ∀ X Y : B, FiniteDimensional k (X ⟶ Y)) : (braidedDelooping B).IsLinear k where
  toLocallyLinear := MonoidalSingleObj.locallyLinear k B h
  map₂_add_smul_right {_ _ _ _ f g f' g'} η θ θ' c := by
    change ((η : (f : B) ⟶ g) ⊗ₘ ((θ : (f' : B) ⟶ g') + c • (θ' : (f' : B) ⟶ g'))) =
      ((η : (f : B) ⟶ g) ⊗ₘ (θ : (f' : B) ⟶ g')) + c • ((η : (f : B) ⟶ g) ⊗ₘ (θ' : (f' : B) ⟶ g'))
    rw [MonoidalPreadditive.tensor_add]
    simp [MonoidalCategory.tensorHom_def]
  map₂_add_smul_left {_ _ _ _ f g f' g'} η η' θ c := by
    change (((η : (f : B) ⟶ g) + c • (η' : (f : B) ⟶ g)) ⊗ₘ (θ : (f' : B) ⟶ g')) =
      ((η : (f : B) ⟶ g) ⊗ₘ (θ : (f' : B) ⟶ g')) + c • ((η' : (f : B) ⟶ g) ⊗ₘ (θ : (f' : B) ⟶ g'))
    rw [MonoidalPreadditive.add_tensor]
    simp [MonoidalCategory.tensorHom_def]

end Linear

section Dual

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- Every object of the delooping is its own dual. -/
theorem exists_dualPair (X : MonoidalSingleObj B) :
    ∃ P : (braidedDelooping B).DualPair, P.left = X ∧ P.right = X :=
  let u : 𝟙_ B ⊗ (𝟙_ B ⊗ 𝟙_ B) ⊗ 𝟙_ B ⊗ (𝟙_ B ⊗ 𝟙_ B) ⊗ 𝟙_ B ≅ 𝟙_ B :=
    λ_ _ ≪≫ (λ_ _ ⊗ᵢ (λ_ _ ≪≫ (λ_ _ ⊗ᵢ Iso.refl _) ≪≫ λ_ _)) ≪≫ λ_ _
  ⟨{ left := X
     right := X
     ev := (𝟙_ B : B)
     coev := (𝟙_ B : B)
     cuspLeft := u
     cuspRight := u }, rfl, rfl⟩

/-- Its underlying 2-category is the delooping of the monoidal category `B`, for which composition
is written in the other order: the braiding exchanges the two. -/
theorem exists_isBiequivalence :
    ∃ F : Pseudofunctor (MonoidalSingleObj B) (Bicategory.MonoidalDelooping B),
      F.IsBiequivalence ∧ ∀ {X Y : MonoidalSingleObj B} (f : X ⟶ Y),
        (F.map f : Bᴹᵒᵖ) = MonoidalOpposite.mop (f : B) :=
  ⟨{ obj := fun _ => Bicategory.MonoidalDelooping.star B
     map := fun f => (mopFunctor B).obj f
     map₂ := fun η => (mopFunctor B).map η
     map₂_id := fun _ => (mopFunctor B).map_id _
     map₂_comp := fun _ _ => (mopFunctor B).map_comp _ _
     mapId := fun _ => (Functor.Monoidal.εIso (mopFunctor B)).symm
     mapComp := fun f g => (Functor.Monoidal.μIso (mopFunctor B) f g).symm
     map₂_whisker_left := fun f _ _ η => Functor.Monoidal.map_whiskerLeft (mopFunctor B) f η
     map₂_whisker_right := fun η g => Functor.Monoidal.map_whiskerRight (mopFunctor B) η g
     map₂_associator := fun f g h => Functor.Monoidal.map_associator (mopFunctor B) f g h
     map₂_left_unitor := fun f => Functor.Monoidal.map_leftUnitor (mopFunctor B) f
     map₂_right_unitor := fun f => Functor.Monoidal.map_rightUnitor (mopFunctor B) f },
    ⟨fun _ => ⟨MonoidalSingleObj.star B, ⟨Bicategory.Equivalence.id _⟩⟩,
      fun _ _ => inferInstanceAs (MonoidalOpposite.mopEquiv B).functor.IsEquivalence⟩, fun _ => rfl⟩

end Dual

section Fusion

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [MonoidalCategory B] [Preadditive B]
  [Linear k B] [IsFusion k B]

include k in
/-- A fusion category is a semisimple category. -/
theorem isSemisimpleCategory : IsSemisimpleCategory B := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  exact
    { isSemisimpleObject := fun X => by
        obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
        exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
      comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
        have := isIso_of_hom_simple hf
        exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
      toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
      toIsIdempotentComplete := inferInstance }

variable [MonoidalPreadditive B] [BraidedCategory B]

/-- The underlying 2-category of the delooping of a braided fusion category is finite
presemisimple. -/
theorem isFinitePresemisimple [Bicategory.LocallyLinear k (MonoidalSingleObj B)] :
    Bicategory.IsFinitePresemisimple k (MonoidalSingleObj B) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := B)
  have := isSemisimpleCategory k B
  have hu : Simple (𝟙_ B) := IsFusion.simple_unit k B
  have hs := MonoidalSingleObj.isSimple_of_not_isZero_unit (C := B) (Simple.not_isZero _)
  have := MonoidalSingleObj.isLocallyAdditive B
  have := MonoidalSingleObj.subsingleton B
  have : Finite (SimpleClass B) := SimpleClass.finite_of_isFiniteAbelian k _
  exact
    { presemisimple :=
        Bicategory.Presemisimple.mk_of_isLocallySemisimple
          (MonoidalSingleObj.isLocallySemisimple B)
          (fun f => MonoidalSingleObj.isLeftAdjoint_of_hasRightDual (C := B) f)
          (fun f => MonoidalSingleObj.isRightAdjoint_of_hasLeftDual (C := B) f)
          (fun X => Bicategory.exists_isDirectSum_of_isSimple (hs X)) fun _ => hu
      isFiniteSemisimple := fun _ _ =>
        Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses (isSemisimpleCategory k B)
          (fun X Y => IsLocallyFinite.finite_hom (k := k) (C := B) X Y)
          (Finite.of_equiv _ (nonempty_simple_equiv_simpleClass B).some.symm)
      finite_equivalenceClasses := Finite.of_surjective _ Quot.mk_surjective }

variable [MonoidalLinear k B]

/-- **The delooping of a braided fusion category is a prefusion 2-category**: a linear monoidal
2-category, finite presemisimple, with duals and with simple unit. -/
theorem isPrefusion :
    ∃ h : (braidedDelooping B).IsLinear k,
      (haveI := h.toLocallyLinear; Bicategory.IsFinitePresemisimple k (MonoidalSingleObj B)) ∧
      (∀ X, ∃ P : (braidedDelooping B).DualPair, P.left = X ∧ P.right = X) ∧
      Simple (𝟙 (braidedDelooping B).tensorUnit.unit) :=
  ⟨isLinear k B IsLocallyFinite.finite_hom,
    haveI := (isLinear k B IsLocallyFinite.finite_hom).toLocallyLinear
    isFinitePresemisimple k B, exists_dualPair, IsFusion.simple_unit k B⟩

end Fusion

end ComplementaryLemmas.BraidedDelooping
