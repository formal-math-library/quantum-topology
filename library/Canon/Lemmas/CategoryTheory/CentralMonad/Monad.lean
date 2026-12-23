/-
The monad of a choice of conjugation coends.
-/
import Canon.Lemmas.Center.ConjCoend
import Mathlib.CategoryTheory.Monad.Basic

/-!
# The monad of conjugation coends

A choice `K V` of a conjugation coend for every object `V` of a monoidal category `C` makes
`V ↦ (K V).T` functorial, with the laws of a monad: the unit is the inclusion `(K V).ι`, and the
multiplication is the morphism induced by the half-braiding of `(K V).T`.

* `CentralMonad.map`: the action on morphisms, with `CentralMonad.map_id`, `CentralMonad.map_comp`.
* `CentralMonad.mu`: the multiplication, with `CentralMonad.u_mu` and the three monad laws
  `CentralMonad.mu_assoc`, `CentralMonad.ι_mu`, `CentralMonad.map_ι_mu`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : ∀ V : C, ConjCoend V)

/-- The family `f ▷ Z ≫ u Z` inducing the action on a morphism is natural in `Z`. -/
theorem map_natural {V V' : C} (f : V ⟶ V') {Z Z' : C} (g : Z ⟶ Z') :
    V ◁ g ≫ f ▷ Z' ≫ (K V').u Z' = (f ▷ Z ≫ (K V').u Z) ≫ g ▷ (K V').T := by
  rw [whisker_exchange_assoc, (K V').u_natural, Category.assoc]

/-- The action on morphisms of a choice of conjugation coends. -/
noncomputable def map {V V' : C} (f : V ⟶ V') : (K V).T ⟶ (K V').T :=
  (K V).desc₀ (fun Z => f ▷ Z ≫ (K V').u Z) (map_natural K f)

/-- The defining property of the action on morphisms. -/
@[reassoc]
theorem u_map {V V' : C} (f : V ⟶ V') (Z : C) :
    (K V).u Z ≫ Z ◁ map K f = f ▷ Z ≫ (K V').u Z :=
  (K V).u_desc₀ _ (map_natural K f) Z

/-- The action on morphisms preserves identities. -/
theorem map_id (V : C) : map K (𝟙 V) = 𝟙 (K V).T := by
  apply (K V).hom_ext₀
  intro Z
  simp [u_map]

/-- The action on morphisms preserves composites. -/
theorem map_comp {V V' V'' : C} (f : V ⟶ V') (g : V' ⟶ V'') :
    map K (f ≫ g) = map K f ≫ map K g := by
  apply (K V).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_map, u_map, comp_whiskerRight,
    Category.assoc]

/-- The inclusions `ι` are natural. -/
@[reassoc]
theorem ι_naturality {V V' : C} (f : V ⟶ V') : f ≫ (K V').ι = (K V).ι ≫ map K f := by
  dsimp only [ConjCoend.ι]
  calc
    _ = (ρ_ V).inv ≫ (f ▷ 𝟙_ C ≫ (K V').u (𝟙_ C)) ≫ (λ_ (K V').T).hom := by
      monoidal
    _ = (ρ_ V).inv ≫ ((K V).u (𝟙_ C) ≫ 𝟙_ C ◁ map K f) ≫ (λ_ (K V').T).hom := by
      rw [u_map]
    _ = _ := by
      monoidal

/-- The multiplication: the morphism `T (T V) ⟶ T V` induced by the half-braiding of `T V`. -/
noncomputable def mu (V : C) : (K (K V).T).T ⟶ (K V).T :=
  (K (K V).T).desc₀ (K V).β fun f => (K V).β_natural f

/-- The defining property of the multiplication. -/
@[reassoc]
theorem u_mu (V Z : C) : (K (K V).T).u Z ≫ Z ◁ mu K V = (K V).β Z :=
  (K (K V).T).u_desc₀ _ (fun f => (K V).β_natural f) Z

/-- The action on morphisms commutes with the half-braidings. -/
@[reassoc]
theorem map_β {V V' : C} (f : V ⟶ V') (U : C) :
    map K f ▷ U ≫ (K V').β U = (K V).β U ≫ U ◁ map K f := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ≫ Z ◁ map K f) ▷ U ⊗≫ Z ◁ (K V').β U := by
      monoidal
    _ = 𝟙 _ ⊗≫ f ▷ Z ▷ U ⊗≫ ((K V').u Z ▷ U ≫ (α_ Z (K V').T U).hom ≫ Z ◁ (K V').β U) := by
      rw [u_map]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (Z ⊗ U) ≫ (K V').u (Z ⊗ U)) ⊗≫ 𝟙 _ := by
      rw [(K V').u_β]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u (Z ⊗ U) ≫ (Z ⊗ U) ◁ map K f) ⊗≫ 𝟙 _ := by
      rw [u_map]
    _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ (α_ Z U (K V).T).hom) ⊗≫
          Z ◁ U ◁ map K f := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ (K V).β U) ⊗≫
          Z ◁ U ◁ map K f := by
      rw [(K V).u_β]
    _ = _ := by
      monoidal

/-- The multiplication is natural. -/
theorem mu_naturality {V V' : C} (f : V ⟶ V') :
    map K (map K f) ≫ mu K V' = mu K V ≫ map K f := by
  apply (K (K V).T).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mu, MonoidalCategory.whiskerLeft_comp,
    u_mu_assoc, map_β]

/-- The multiplication commutes with the half-braidings. -/
@[reassoc]
theorem mu_β (V U : C) :
    mu K V ▷ U ≫ (K V).β U = (K (K V).T).β U ≫ U ◁ mu K V := by
  apply (K (K V).T).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u Z ≫ Z ◁ mu K V) ▷ U ⊗≫ Z ◁ (K V).β U := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((K V).β Z ▷ U ⊗≫ Z ◁ (K V).β U) := by
      rw [u_mu]
    _ = 𝟙 _ ⊗≫ (K V).β (Z ⊗ U) ⊗≫ 𝟙 _ := by
      rw [(K V).β_monoidal]; monoidal
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u (Z ⊗ U) ≫ (Z ⊗ U) ◁ mu K V) ⊗≫ 𝟙 _ := by
      rw [u_mu]
    _ = 𝟙 _ ⊗≫ ((α_ (K V).T Z U).hom ≫ (K (K V).T).u (Z ⊗ U) ≫
          (α_ Z U (K (K V).T).T).hom) ⊗≫ Z ◁ U ◁ mu K V := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u Z ▷ U ≫ (α_ Z (K (K V).T).T U).hom ≫
          Z ◁ (K (K V).T).β U) ⊗≫ Z ◁ U ◁ mu K V := by
      rw [(K (K V).T).u_β]
    _ = _ := by
      monoidal

/-- The multiplication is associative. -/
theorem mu_assoc (V : C) : map K (mu K V) ≫ mu K V = mu K (K V).T ≫ mu K V := by
  apply (K (K (K V).T).T).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mu, MonoidalCategory.whiskerLeft_comp,
    u_mu_assoc, mu_β]

/-- The inclusion of `T V` into `T (T V)` is a right inverse of the multiplication. -/
theorem ι_mu (V : C) : (K (K V).T).ι ≫ mu K V = 𝟙 _ := by
  dsimp only [ConjCoend.ι]
  calc
    _ = (ρ_ (K V).T).inv ≫ ((K (K V).T).u (𝟙_ C) ≫ 𝟙_ C ◁ mu K V) ≫ (λ_ (K V).T).hom := by
      monoidal
    _ = _ := by
      rw [u_mu, (K V).β_unit]; monoidal

/-- The image of the inclusion of `V` is a right inverse of the multiplication. -/
theorem map_ι_mu (V : C) : map K (K V).ι ≫ mu K V = 𝟙 _ := by
  apply (K V).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mu, (K V).ι_β,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The two-step universal family composed with the multiplication is the family at a tensor
product. -/
theorem u_u_mu (V Z U : C) :
    (K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ ((K (K V).T).u U ≫ U ◁ mu K V) =
      (α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ (α_ Z U (K V).T).hom := by
  rw [u_mu, (K V).u_β]

/-- Morphisms out of `T (T V)` are determined by their composites with the two-step universal
family. -/
theorem u_u_hom_ext {V W : C} (g g' : (K (K V).T).T ⟶ W)
    (h : ∀ Z U, (K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ ((K (K V).T).u U ≫ U ◁ g) =
      (K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ ((K (K V).T).u U ≫ U ◁ g')) : g = g' :=
  (K (K V).T).hom_ext₀ g g' fun U => (K V).hom_ext _ _ fun Z => h Z U

end CategoryTheory.CentralMonad
