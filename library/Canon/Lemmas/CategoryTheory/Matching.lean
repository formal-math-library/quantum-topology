import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Symmetric monoidal equivalences from matched morphisms

Let the objects of two symmetric monoidal categories be matched by markings, and let markings of
the ends match the morphisms bijectively, compatibly with composition, identities, tensor products
and the coherence morphisms.  Then the categories are equivalent.  The matching may relate an object
to many others, as when the objects of one category triangulate those of the other.

## Main definitions

* `CategoryTheory.Marking 𝒜 ℬ`: markings and a relation of the morphisms.
* `CategoryTheory.Matching 𝒜 ℬ`: such a matching.

## Main results

* `CategoryTheory.Matching.exists_equivalence`: the equivalence.
-/

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

/-- A marking of two symmetric monoidal categories: markings of pairs of objects, and for marked
ends a relation between the morphisms, compatible with the structure. -/
structure Marking (𝒜 : Type u₁) [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
    (ℬ : Type u₂) [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ] where
  /-- The markings of a pair of objects. -/
  Mark : 𝒜 → ℬ → Type w
  /-- The relation between the morphisms with marked ends. -/
  Rel : ∀ {A A' : 𝒜} {B B' : ℬ}, Mark A B → Mark A' B' → (A ⟶ A') → (B ⟶ B') → Prop
  id : ∀ {A : 𝒜} {B : ℬ} (s : Mark A B), Rel s s (𝟙 A) (𝟙 B)
  comp : ∀ {A A' A'' : 𝒜} {B B' B'' : ℬ} {s : Mark A B} {t : Mark A' B'} {r : Mark A'' B''}
    {f : A ⟶ A'} {f' : A' ⟶ A''} {g : B ⟶ B'} {g' : B' ⟶ B''},
    Rel s t f g → Rel t r f' g' → Rel s r (f ≫ f') (g ≫ g')
  /-- The marking of the units. -/
  unit : Mark (𝟙_ 𝒜) (𝟙_ ℬ)
  /-- The marking of tensor products. -/
  tensor : ∀ {A A' : 𝒜} {B B' : ℬ}, Mark A B → Mark A' B' → Mark (A ⊗ A') (B ⊗ B')
  tensorHom : ∀ {A A' C C' : 𝒜} {B B' D D' : ℬ} {s : Mark A B} {t : Mark A' B'} {r : Mark C D}
    {q : Mark C' D'} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} {k : D ⟶ D'},
    Rel s t f g → Rel r q h k → Rel (tensor s r) (tensor t q) (f ⊗ₘ h) (g ⊗ₘ k)
  associator : ∀ {A A' A'' : 𝒜} {B B' B'' : ℬ} (s : Mark A B) (t : Mark A' B') (r : Mark A'' B''),
    Rel (tensor (tensor s t) r) (tensor s (tensor t r)) (α_ A A' A'').hom (α_ B B' B'').hom
  leftUnitor : ∀ {A : 𝒜} {B : ℬ} (s : Mark A B), Rel (tensor unit s) s (λ_ A).hom (λ_ B).hom
  rightUnitor : ∀ {A : 𝒜} {B : ℬ} (s : Mark A B), Rel (tensor s unit) s (ρ_ A).hom (ρ_ B).hom
  braiding : ∀ {A A' : 𝒜} {B B' : ℬ} (s : Mark A B) (t : Mark A' B'),
    Rel (tensor s t) (tensor t s) (β_ A A').hom (β_ B B').hom

/-- A matching of two symmetric monoidal categories: a marking in which every object is marked and
marked ends match the morphisms bijectively. -/
structure Matching (𝒜 : Type u₁) [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
    (ℬ : Type u₂) [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ] extends
    Marking.{w} 𝒜 ℬ where
  exists_right : ∀ A, ∃ B, Nonempty (Mark A B)
  exists_left : ∀ B, ∃ A, Nonempty (Mark A B)
  exists_hom_right : ∀ {A A' : 𝒜} {B B' : ℬ} (s : Mark A B) (t : Mark A' B') (f : A ⟶ A'),
    ∃ g, Rel s t f g
  exists_hom_left : ∀ {A A' : 𝒜} {B B' : ℬ} (s : Mark A B) (t : Mark A' B') (g : B ⟶ B'),
    ∃ f, Rel s t f g
  right_unique : ∀ {A A' : 𝒜} {B B' : ℬ} {s : Mark A B} {t : Mark A' B'} {f : A ⟶ A'}
    {g g' : B ⟶ B'}, Rel s t f g → Rel s t f g' → g = g'
  left_unique : ∀ {A A' : 𝒜} {B B' : ℬ} {s : Mark A B} {t : Mark A' B'} {f f' : A ⟶ A'}
    {g : B ⟶ B'}, Rel s t f g → Rel s t f' g → f = f'

namespace Matching

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ]
  (M : Matching.{w} 𝒜 ℬ)

variable {A A' A'' : 𝒜} {B B' B'' : ℬ}

/-- The morphism matched with `f`. -/
noncomputable def hom (s : M.Mark A B) (t : M.Mark A' B') (f : A ⟶ A') : B ⟶ B' :=
  (M.exists_hom_right s t f).choose

theorem rel_hom (s : M.Mark A B) (t : M.Mark A' B') (f : A ⟶ A') : M.Rel s t f (M.hom s t f) :=
  (M.exists_hom_right s t f).choose_spec

theorem hom_eq {s : M.Mark A B} {t : M.Mark A' B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (h : M.Rel s t f g) : M.hom s t f = g :=
  M.right_unique (M.rel_hom s t f) h

theorem hom_id (s : M.Mark A B) : M.hom s s (𝟙 A) = 𝟙 B :=
  M.hom_eq (M.id s)

theorem hom_comp (s : M.Mark A B) (t : M.Mark A' B') (r : M.Mark A'' B'') (f : A ⟶ A')
    (g : A' ⟶ A'') : M.hom s t f ≫ M.hom t r g = M.hom s r (f ≫ g) :=
  (M.hom_eq (M.comp (M.rel_hom s t f) (M.rel_hom t r g))).symm

theorem hom_tensorHom {C C' : 𝒜} {D D' : ℬ} (s : M.Mark A B) (t : M.Mark A' B') (r : M.Mark C D)
    (q : M.Mark C' D') (f : A ⟶ A') (h : C ⟶ C') :
    M.hom s t f ⊗ₘ M.hom r q h = M.hom (M.tensor s r) (M.tensor t q) (f ⊗ₘ h) :=
  (M.hom_eq (M.tensorHom (M.rel_hom s t f) (M.rel_hom r q h))).symm

/-- Two objects marked by one object are isomorphic. -/
@[simps]
noncomputable def iso (s : M.Mark A B) (t : M.Mark A B') : B ≅ B' where
  hom := M.hom s t (𝟙 A)
  inv := M.hom t s (𝟙 A)
  hom_inv_id := by rw [hom_comp, Category.comp_id, hom_id]
  inv_hom_id := by rw [hom_comp, Category.comp_id, hom_id]

/-- The functor that sends an object to one that marks it and a morphism to the matched one. -/
noncomputable def functor : 𝒜 ⥤ ℬ where
  obj A := (M.exists_right A).choose
  map f := M.hom (M.exists_right _).choose_spec.some (M.exists_right _).choose_spec.some f
  map_id _ := M.hom_id _
  map_comp _ _ := (M.hom_comp _ _ _ _ _).symm

/-- The marking of an object and its image. -/
noncomputable def mark (A : 𝒜) : M.Mark A (M.functor.obj A) := (M.exists_right A).choose_spec.some

theorem functor_map (f : A ⟶ A') : M.functor.map f = M.hom (M.mark A) (M.mark A') f := rfl

/-- The functor is monoidal: the coherence morphisms are matched with identities. -/
noncomputable def coreMonoidal : M.functor.CoreMonoidal where
  εIso := M.iso M.unit (M.mark _)
  μIso X Y := M.iso (M.tensor (M.mark X) (M.mark Y)) (M.mark (X ⊗ Y))
  μIso_hom_natural_left {X Y} f X' := by
    rw [functor_map, functor_map, ← tensorHom_id, ← M.hom_id (M.mark X'), hom_tensorHom]
    simp only [iso_hom, hom_comp, tensorHom_id, Category.comp_id, Category.id_comp]
  μIso_hom_natural_right {X Y} X' f := by
    rw [functor_map, functor_map, ← id_tensorHom, ← M.hom_id (M.mark X'), hom_tensorHom]
    simp only [iso_hom, hom_comp, id_tensorHom, Category.comp_id, Category.id_comp]
  associativity X Y Z := by
    rw [functor_map, ← tensorHom_id, ← id_tensorHom, ← M.hom_id (M.mark Z), ← M.hom_id (M.mark X),
      ← M.hom_eq (M.associator (M.mark X) (M.mark Y) (M.mark Z))]
    simp only [iso_hom, hom_tensorHom, hom_comp, tensorHom_id, id_whiskerRight, Category.comp_id,
      Category.id_comp]
  left_unitality X := by
    rw [functor_map, ← tensorHom_id, ← M.hom_id (M.mark X),
      ← M.hom_eq (M.leftUnitor (M.mark X))]
    simp only [iso_hom, hom_tensorHom, hom_comp, tensorHom_id, id_whiskerRight,
      Category.id_comp]
  right_unitality X := by
    rw [functor_map, ← id_tensorHom, ← M.hom_id (M.mark X),
      ← M.hom_eq (M.rightUnitor (M.mark X))]
    simp only [iso_hom, hom_tensorHom, hom_comp, id_tensorHom, whiskerLeft_id,
      Category.id_comp]

noncomputable instance : M.functor.Monoidal := M.coreMonoidal.toMonoidal

theorem μ_eq (X Y : 𝒜) : Functor.LaxMonoidal.μ M.functor X Y =
    M.hom (M.tensor (M.mark X) (M.mark Y)) (M.mark (X ⊗ Y)) (𝟙 (X ⊗ Y)) :=
  rfl

/-- The functor respects the braidings. -/
noncomputable instance : M.functor.Braided where
  braided X Y := by
    rw [μ_eq, μ_eq, functor_map, ← M.hom_eq (M.braiding (M.mark X) (M.mark Y)), hom_comp, hom_comp,
      Category.id_comp, Category.comp_id]

instance : M.functor.Full where
  map_surjective {A A'} g := by
    obtain ⟨f, hf⟩ := M.exists_hom_left (M.mark A) (M.mark A') g
    exact ⟨f, M.hom_eq hf⟩

instance : M.functor.Faithful where
  map_injective {A A'} f f' h := by
    have h' := M.rel_hom (M.mark A) (M.mark A') f'
    rw [← functor_map, ← h] at h'
    exact M.left_unique (M.rel_hom _ _ f) h'

instance : M.functor.EssSurj where
  mem_essImage B := by
    obtain ⟨A, ⟨s⟩⟩ := M.exists_left B
    exact ⟨A, ⟨M.iso (M.mark A) s⟩⟩

instance : M.functor.IsEquivalence where

/-- Matched symmetric monoidal categories are equivalent by a symmetric monoidal functor that
matches each object with its image and each morphism with its image. -/
theorem exists_equivalence (M : Matching.{w} 𝒜 ℬ) :
    ∃ (F : 𝒜 ⥤ ℬ) (_ : F.Braided) (m : ∀ A, M.Mark A (F.obj A)), F.IsEquivalence ∧
      ∀ {A A' : 𝒜} (f : A ⟶ A'), M.Rel (m A) (m A') f (F.map f) :=
  ⟨M.functor, inferInstance, M.mark, inferInstance, fun f => M.rel_hom _ _ f⟩

end Matching

end CategoryTheory
