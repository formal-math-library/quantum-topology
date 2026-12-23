import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Discrete

universe u

namespace CategoryTheory.FiniteModuleWideningLax

open MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear
  Functor.LaxRightLinear

variable (k : Type u) [Field k]

/-- The declaration `NatTrans.IsLeftLinear` holds at a lax left linear functor that is not strong:
`Discrete (Multiplicative ℕ)` acts trivially on the left on `Vect_k`, the identity functor of
`Vect_k` carries the lax lineator `μ_n = 0ⁿ • 𝟙`, and for it every natural endotransformation of
the identity is a left module transformation; yet `μ` at `n = 1` on the line `k` is not an
isomorphism, so the functor is not a left module functor in the source's (strong) sense.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
theorem exists_laxLeftLinear_not_strong :
    ∃ (_ : MonoidalLeftAction (Discrete (Multiplicative ℕ)) (ModuleCat.{u} k))
      (_ : (𝟭 (ModuleCat.{u} k)).LaxLeftLinear (Discrete (Multiplicative ℕ))),
      (∀ (c : Discrete (Multiplicative ℕ)) (m : ModuleCat.{u} k), c ⊙ₗ m = m) ∧
      (∀ η : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k),
        NatTrans.IsLeftLinear (Discrete (Multiplicative ℕ)) η) ∧
      ¬ IsIso (μₗ (𝟭 (ModuleCat.{u} k)) (Discrete.mk (Multiplicative.ofAdd (1 : ℕ)))
        (ModuleCat.of k k)) := by
  let A :MonoidalLeftAction (Discrete (Multiplicative ℕ)) (ModuleCat.{u} k) :=
    { actionObj := fun _ m => m
      actionHomLeft := fun _ m => 𝟙 m
      actionHomRight := fun _ _ _ g => g
      actionAssocIso := fun _ _ m => Iso.refl m
      actionUnitIso := fun m => Iso.refl m }
  let L :(𝟭 (ModuleCat.{u} k)).LaxLeftLinear (Discrete (Multiplicative ℕ)) :=
    { μₗ := fun c m => ((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m
      μₗ_naturality_left := fun {c c'} f m => by
        change 𝟙 m ≫ (((0 : k) ^ Multiplicative.toAdd c'.as) • 𝟙 m) =
          (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ 𝟙 m
        rw [Category.id_comp, Category.comp_id, Discrete.eq_of_hom f]
      μₗ_naturality_right := fun c {m m'} f => by
        change f ≫ (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m') =
          (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      μₗ_associativity := fun c c' m => by
        change (((0 : k) ^ Multiplicative.toAdd (c.as * c'.as)) • 𝟙 m) ≫ 𝟙 m =
          𝟙 m ≫ (((0 : k) ^ Multiplicative.toAdd c'.as) • 𝟙 m) ≫
            (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m)
        rw [Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
          Category.comp_id, smul_smul, toAdd_mul, pow_add, mul_comm]
      μₗ_unitality := fun m => by
        change 𝟙 m = (((0 : k) ^ Multiplicative.toAdd (1 : Multiplicative ℕ)) • 𝟙 m) ≫ 𝟙 m
        rw [toAdd_one, pow_zero, one_smul, Category.comp_id] }
  refine ⟨A, L, fun _ _ => rfl, fun η c m => ?_, ?_⟩
  · change η.app m ≫ (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) =
      (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ η.app m
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
    exact congrArg (fun f => ((0 : k) ^ Multiplicative.toAdd c.as) • f)
      (Category.comp_id (η.app m))
  · intro h
    have hi := @IsIso.hom_inv_id _ _ _ _ _ h
    change (((0 : k) ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℕ))) •
        𝟙 (ModuleCat.of k k)) ≫ _ = _ at hi
    rw [toAdd_ofAdd, pow_one, zero_smul, Limits.zero_comp] at hi
    have h1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) hi
    change (0 : k) = 1 at h1
    exact zero_ne_one h1

/-- The declaration `NatTrans.IsRightLinear` holds at a lax right linear functor that is not
strong: `Discrete (Multiplicative ℕ)` acts trivially on the right on `Vect_k`, the identity
functor carries the lax lineator `μ_n = 0ⁿ • 𝟙`, and for it every natural endotransformation of
the identity is a right module transformation; yet `μ` at `n = 1` on the line `k` is not an
isomorphism.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8.
Catalogue: qt-def-module-natural-transformation. -/
theorem exists_laxRightLinear_not_strong :
    ∃ (_ : MonoidalRightAction (Discrete (Multiplicative ℕ)) (ModuleCat.{u} k))
      (_ : (𝟭 (ModuleCat.{u} k)).LaxRightLinear (Discrete (Multiplicative ℕ))),
      (∀ (m : ModuleCat.{u} k) (c : Discrete (Multiplicative ℕ)), m ⊙ᵣ c = m) ∧
      (∀ η : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k),
        NatTrans.IsRightLinear (Discrete (Multiplicative ℕ)) η) ∧
      ¬ IsIso (μᵣ (𝟭 (ModuleCat.{u} k)) (ModuleCat.of k k)
        (Discrete.mk (Multiplicative.ofAdd (1 : ℕ)))) := by
  let A :MonoidalRightAction (Discrete (Multiplicative ℕ)) (ModuleCat.{u} k) :=
    { actionObj := fun m _ => m
      actionHomLeft := fun f _ => f
      actionHomRight := fun m _ _ _ => 𝟙 m
      actionAssocIso := fun m _ _ => Iso.refl m
      actionUnitIso := fun m => Iso.refl m }
  let L :(𝟭 (ModuleCat.{u} k)).LaxRightLinear (Discrete (Multiplicative ℕ)) :=
    { μᵣ := fun m c => ((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m
      μᵣ_naturality_right := fun m {c c'} f => by
        change 𝟙 m ≫ (((0 : k) ^ Multiplicative.toAdd c'.as) • 𝟙 m) =
          (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ 𝟙 m
        rw [Category.id_comp, Category.comp_id, Discrete.eq_of_hom f]
      μᵣ_naturality_left := fun {m m'} f c => by
        change f ≫ (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m') =
          (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      μᵣ_associativity := fun m c c' => by
        change (((0 : k) ^ Multiplicative.toAdd (c.as * c'.as)) • 𝟙 m) ≫ 𝟙 m =
          𝟙 m ≫ (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫
            (((0 : k) ^ Multiplicative.toAdd c'.as) • 𝟙 m)
        rw [Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
          Category.comp_id, smul_smul, toAdd_mul, pow_add]
      μᵣ_unitality := fun m => by
        change 𝟙 m = (((0 : k) ^ Multiplicative.toAdd (1 : Multiplicative ℕ)) • 𝟙 m) ≫ 𝟙 m
        rw [toAdd_one, pow_zero, one_smul, Category.comp_id] }
  refine ⟨A, L, fun _ _ => rfl, fun η m c => ?_, ?_⟩
  · change η.app m ≫ (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) =
      (((0 : k) ^ Multiplicative.toAdd c.as) • 𝟙 m) ≫ η.app m
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
    exact congrArg (fun f => ((0 : k) ^ Multiplicative.toAdd c.as) • f)
      (Category.comp_id (η.app m))
  · intro h
    have hi := @IsIso.hom_inv_id _ _ _ _ _ h
    change (((0 : k) ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℕ))) •
        𝟙 (ModuleCat.of k k)) ≫ _ = _ at hi
    rw [toAdd_ofAdd, pow_one, zero_smul, Limits.zero_comp] at hi
    have h1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) hi
    change (0 : k) = 1 at h1
    exact zero_ne_one h1

end CategoryTheory.FiniteModuleWideningLax
