/-
A functor with a coherent tensorator and an idempotent unit isomorphism is monoidal.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Monoidal functors from tensorators

For isomorphisms `F x ⊗ F y ≅ F (x ⊗ y)` that are natural and commute with the associators, the
unit laws follow from one equation at the unit object.

* `CategoryTheory.Functor.coreMonoidalOfTensorator`.
* `CategoryTheory.Functor.exists_coreMonoidal_of_tensorator`: the equation holds for some
  isomorphism of the units, if there is any.
-/

namespace CategoryTheory

open MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) (μ : ∀ x y, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
  (natL : ∀ {x x' : A} (f : x ⟶ x') (y : A),
    F.map f ▷ F.obj y ≫ (μ x' y).hom = (μ x y).hom ≫ F.map (f ▷ y))
  (natR : ∀ (x : A) {y y' : A} (f : y ⟶ y'),
    F.obj x ◁ F.map f ≫ (μ x y').hom = (μ x y).hom ≫ F.map (x ◁ f))
  (assoc : ∀ x y z, (μ x y).hom ▷ F.obj z ≫ (μ (x ⊗ y) z).hom ≫ F.map (α_ x y z).hom =
    (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ (μ y z).hom ≫ (μ x (y ⊗ z)).hom)
  (e : 𝟙_ B ≅ F.obj (𝟙_ A))
  (he : (e.hom ⊗ₘ e.hom) ≫ (μ (𝟙_ A) (𝟙_ A)).hom ≫ F.map (λ_ (𝟙_ A)).hom =
    (λ_ (𝟙_ B)).hom ≫ e.hom)

namespace Functor

include natL natR assoc he in
theorem left_unitality_of_tensorator (x : A) :
    (λ_ (F.obj x)).hom = e.hom ▷ F.obj x ≫ (μ (𝟙_ A) x).hom ≫ F.map (λ_ x).hom := by
  let L : 𝟙_ B ⊗ F.obj x ≅ F.obj x :=
    whiskerRightIso e _ ≪≫ μ (𝟙_ A) x ≪≫ F.mapIso (λ_ x)
  suffices h : (α_ (𝟙_ B) (𝟙_ B) (F.obj x)).hom ≫ 𝟙_ B ◁ L.hom =
      (λ_ (𝟙_ B)).hom ▷ F.obj x by
    have h' : (α_ (𝟙_ B) (𝟙_ B) (F.obj x)).hom ≫ 𝟙_ B ◁ L.hom =
        (α_ (𝟙_ B) (𝟙_ B) (F.obj x)).hom ≫ 𝟙_ B ◁ (λ_ (F.obj x)).hom := by
      rw [h, MonoidalCategory.triangle, unitors_equal]
    rw [cancel_epi] at h'
    simpa [L] using ((MonoidalCategory.whiskerLeft_iff _ _).1 h').symm
  rw [← cancel_mono L.hom, Category.assoc]
  have key := congrArg (fun t => (e.hom ⊗ₘ e.hom) ▷ F.obj x ≫ t ≫ F.map (λ_ (𝟙_ A ⊗ x)).hom ≫
    F.map (λ_ x).hom) (assoc (𝟙_ A) (𝟙_ A) x)
  have h₁ : F.map (α_ (𝟙_ A) (𝟙_ A) x).hom ≫ F.map (λ_ (𝟙_ A ⊗ x)).hom =
      F.map ((λ_ (𝟙_ A)).hom ▷ x) := by
    rw [← F.map_comp]
    exact congrArg F.map (by monoidal)
  simp only [Category.assoc, reassoc_of% h₁, ← reassoc_of% natL] at key
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, he,
    comp_whiskerRight_assoc] at key
  simp only [L, Iso.trans_hom, whiskerRightIso_hom, mapIso_hom]
  rw [key, show (λ_ (𝟙_ A ⊗ x)).hom = 𝟙_ A ◁ (λ_ x).hom by monoidal]
  rw [← reassoc_of% natR, tensorHom_def', comp_whiskerRight_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, associator_naturality_middle_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc]

include natL natR assoc he in
theorem right_unitality_of_tensorator (x : A) :
    (ρ_ (F.obj x)).hom = F.obj x ◁ e.hom ≫ (μ x (𝟙_ A)).hom ≫ F.map (ρ_ x).hom := by
  let R : F.obj x ⊗ 𝟙_ B ≅ F.obj x :=
    whiskerLeftIso _ e ≪≫ μ x (𝟙_ A) ≪≫ F.mapIso (ρ_ x)
  suffices h : (α_ (F.obj x) (𝟙_ B) (𝟙_ B)).inv ≫ R.hom ▷ 𝟙_ B =
      F.obj x ◁ (λ_ (𝟙_ B)).hom by
    have h' : (α_ (F.obj x) (𝟙_ B) (𝟙_ B)).inv ≫ R.hom ▷ 𝟙_ B =
        (α_ (F.obj x) (𝟙_ B) (𝟙_ B)).inv ≫ (ρ_ (F.obj x)).hom ▷ 𝟙_ B := by
      rw [h, triangle_assoc_comp_right]
    rw [cancel_epi] at h'
    simpa [R] using ((MonoidalCategory.whiskerRight_iff _ _).1 h').symm
  rw [← cancel_mono R.hom, Category.assoc]
  have key := congrArg (fun t => F.obj x ◁ (e.hom ⊗ₘ e.hom) ≫ (α_ _ _ _).inv ≫ t ≫
    F.map (x ◁ (λ_ (𝟙_ A)).hom) ≫ F.map (ρ_ x).hom) (assoc x (𝟙_ A) (𝟙_ A))
  have h₁ : F.map (α_ x (𝟙_ A) (𝟙_ A)).hom ≫ F.map (x ◁ (λ_ (𝟙_ A)).hom) =
      F.map ((ρ_ x).hom ▷ 𝟙_ A) := by
    rw [← F.map_comp, MonoidalCategory.triangle]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₁, ← reassoc_of% natR,
    ← reassoc_of% natL] at key
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, he, MonoidalCategory.whiskerLeft_comp_assoc] at key
  simp only [R, Iso.trans_hom, whiskerLeftIso_hom, mapIso_hom]
  rw [← key, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  simp only [← whisker_exchange_assoc]

/-- The monoidal structure of a functor with a coherent tensorator and an idempotent unit
isomorphism. -/
@[instance_reducible]
def coreMonoidalOfTensorator : F.CoreMonoidal where
  εIso := e
  μIso := μ
  μIso_hom_natural_left := natL
  μIso_hom_natural_right x f := natR x f
  associativity := assoc
  left_unitality := left_unitality_of_tensorator F μ natL natR assoc e he
  right_unitality := right_unitality_of_tensorator F μ natL natR assoc e he

include natL natR assoc in
/-- **A functor with a coherent tensorator that preserves the unit up to isomorphism is
monoidal**, with this tensorator. -/
theorem exists_coreMonoidal_of_tensorator (i : 𝟙_ B ≅ F.obj (𝟙_ A)) :
    ∃ h : F.CoreMonoidal, h.μIso = μ := by
  let m : 𝟙_ B ≅ 𝟙_ B := (λ_ (𝟙_ B)).symm ≪≫ (i ⊗ᵢ i) ≪≫ μ (𝟙_ A) (𝟙_ A) ≪≫
    F.mapIso (λ_ (𝟙_ A)) ≪≫ i.symm
  have hm : (i.hom ⊗ₘ i.hom) ≫ (μ (𝟙_ A) (𝟙_ A)).hom ≫ F.map (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ m.hom ≫ i.hom := by
    simp [m]
  refine ⟨F.coreMonoidalOfTensorator μ natL natR assoc (m.symm ≪≫ i) ?_, rfl⟩
  have h : (m.inv ⊗ₘ m.inv) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ m.inv ≫ m.inv := by
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality, ← unitors_equal,
      ← Category.assoc, leftUnitor_naturality, Category.assoc]
  rw [Iso.trans_hom, Iso.symm_hom, ← tensorHom_comp_tensorHom, Category.assoc, hm,
    ← Category.assoc, h]
  simp

end Functor

end CategoryTheory
