import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests of strong monoidal functors

* the conditions of the definition, as the source states them: naturality of `ψ₂` in both
  variables, the associativity condition and the two unit conditions;
* a strong monoidal functor is the same as a functor with Mathlib's class `Functor.Monoidal`;
* examples: the identity, composites, and the functor between discrete monoidal categories
  given by a homomorphism of monoids; every strong monoidal functor between discrete monoidal
  categories is a homomorphism of monoids on objects;
* non-examples: a map of monoids that does not preserve the unit, and a constant functor on
  types with a two-element value, which is both lax and oplax monoidal but not strong.
-/

namespace CategoryTheory.StrongMonoidalFunctor

universe v₁ v₂ v₃ u₁ u₂ u₃

open MonoidalCategory

section Conditions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : StrongMonoidalFunctor C D)

/-- Property. The isomorphisms `ψ₂` are natural in both variables. -/
theorem μIso_hom_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ (F.core.μIso X' Y').hom = (F.core.μIso X Y).hom ≫ F.map (f ⊗ₘ g) :=
  @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F.toFunctor F.core.toLaxMonoidal _ _ _ _ f g

/-- Property. The associativity condition: the two morphisms
`(ψ X ⊗ ψ Y) ⊗ ψ Z ⟶ ψ (X ⊗ (Y ⊗ Z))` agree. -/
theorem associativity (X Y Z : C) :
    ((F.core.μIso X Y).hom ⊗ₘ 𝟙 (F.obj Z)) ≫ (F.core.μIso (X ⊗ Y) Z).hom ≫
        F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (𝟙 (F.obj X) ⊗ₘ (F.core.μIso Y Z).hom) ≫
        (F.core.μIso X (Y ⊗ Z)).hom := by
  rw [tensorHom_id, id_tensorHom]
  exact F.core.associativity X Y Z

/-- Property. The left unit condition, as morphisms `𝟙_ D ⊗ ψ X ⟶ ψ X`. -/
theorem left_unitality (X : C) :
    (λ_ (F.obj X)).hom =
      (F.core.εIso.hom ⊗ₘ 𝟙 (F.obj X)) ≫ (F.core.μIso (𝟙_ C) X).hom ≫ F.map (λ_ X).hom := by
  rw [tensorHom_id]
  exact F.core.left_unitality X

/-- Property. The right unit condition, as morphisms `ψ X ⊗ 𝟙_ D ⟶ ψ X`. -/
theorem right_unitality (X : C) :
    (ρ_ (F.obj X)).hom =
      (𝟙 (F.obj X) ⊗ₘ F.core.εIso.hom) ≫ (F.core.μIso X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom := by
  rw [id_tensorHom]
  exact F.core.right_unitality X

/-- Property. A strong monoidal functor sends the unit object to an object isomorphic to the
unit, and tensor products to objects isomorphic to the tensor products of the images. -/
theorem nonempty_iso (X Y : C) :
    Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) ∧ Nonempty (F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) :=
  ⟨⟨F.core.εIso⟩, ⟨F.core.μIso X Y⟩⟩

end Conditions

section Mathlib

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The strong monoidal functor given by a functor with Mathlib's class `Functor.Monoidal`; its
isomorphisms are the structure morphisms `ε` and `μ` of the class. -/
def ofMonoidal (G : C ⥤ D) [G.Monoidal] : StrongMonoidalFunctor C D where
  toFunctor := G
  core :=
    { εIso := Functor.Monoidal.εIso G
      μIso := Functor.Monoidal.μIso G
      μIso_hom_natural_left := fun f X' => Functor.LaxMonoidal.μ_natural_left G f X'
      μIso_hom_natural_right := fun X' f => Functor.LaxMonoidal.μ_natural_right G X' f
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity G X Y Z
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality G X
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality G X }

/-- Property. The underlying functor of a strong monoidal functor carries Mathlib's class
`Functor.Monoidal`, and bundling it again gives the strong monoidal functor back. -/
theorem ofMonoidal_toMonoidal (F : StrongMonoidalFunctor C D) :
    @ofMonoidal _ _ _ _ _ _ F.toFunctor F.core.toMonoidal = F :=
  rfl

/-- Property. Conversely, a class `Functor.Monoidal` on a functor is recovered from the strong
monoidal functor that it gives. -/
theorem toMonoidal_ofMonoidal (G : C ⥤ D) [inst : G.Monoidal] :
    (ofMonoidal G).core.toMonoidal = inst :=
  Functor.Monoidal.toLaxMonoidal_injective G rfl

end Mathlib

section Examples

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

variable (C) in
/-- Example. The identity functor of a monoidal category is strong monoidal. -/
def id : StrongMonoidalFunctor C C :=
  ofMonoidal (𝟭 C)

/-- Value. For the identity functor, `ψ₀` and `ψ₂` are identities. -/
theorem id_εIso_μIso (X Y : C) :
    (id C).core.εIso.hom = 𝟙 (𝟙_ C) ∧ ((id C).core.μIso X Y).hom = 𝟙 (X ⊗ Y) :=
  ⟨rfl, rfl⟩

/-- Example. The composite of two strong monoidal functors is strong monoidal. -/
def comp (F : StrongMonoidalFunctor C D) (G : StrongMonoidalFunctor D E) :
    StrongMonoidalFunctor C E :=
  letI := F.core.toMonoidal
  letI := G.core.toMonoidal
  ofMonoidal (F.toFunctor ⋙ G.toFunctor)

/-- Value. For a composite, `ψ₀` is `ψ₀` of the second functor followed by the image of `ψ₀` of
the first, and likewise for `ψ₂`. -/
theorem comp_εIso_μIso (F : StrongMonoidalFunctor C D) (G : StrongMonoidalFunctor D E)
    (X Y : C) :
    (F.comp G).core.εIso.hom = G.core.εIso.hom ≫ G.map F.core.εIso.hom ∧
      ((F.comp G).core.μIso X Y).hom =
        (G.core.μIso (F.obj X) (F.obj Y)).hom ≫ G.map (F.core.μIso X Y).hom :=
  ⟨rfl, rfl⟩

/-- Example. A homomorphism of monoids gives a strong monoidal functor between the discrete
monoidal categories of the two monoids. -/
def ofMonoidHom {M N : Type u₁} [Monoid M] [Monoid N] (f : M →* N) :
    StrongMonoidalFunctor (Discrete M) (Discrete N) :=
  ofMonoidal (Discrete.monoidalFunctor f)

/-- Value. On objects, the functor of a homomorphism of monoids is the homomorphism. -/
theorem ofMonoidHom_obj {M N : Type u₁} [Monoid M] [Monoid N] (f : M →* N) (x : M) :
    ((ofMonoidHom f).obj ⟨x⟩).as = f x :=
  rfl

/-- Property. Every strong monoidal functor between the discrete monoidal categories of two
monoids preserves the unit and products of objects: on objects it is a homomorphism. -/
theorem discrete_obj_one_mul {M N : Type u₁} [Monoid M] [Monoid N]
    (F : StrongMonoidalFunctor (Discrete M) (Discrete N)) (x y : M) :
    (F.obj ⟨1⟩).as = 1 ∧ (F.obj ⟨x * y⟩).as = (F.obj ⟨x⟩).as * (F.obj ⟨y⟩).as :=
  ⟨(Discrete.eq_of_hom F.core.εIso.hom).symm, (Discrete.eq_of_hom (F.core.μIso ⟨x⟩ ⟨y⟩).hom).symm⟩

/-- Non-example. On the natural numbers under multiplication, the constant map `0` preserves
products but not the unit, and no strong monoidal functor of the discrete monoidal category
has it as its map on objects. -/
theorem not_exists_discrete_zero :
    ¬ ∃ F : @StrongMonoidalFunctor (Discrete ℕ) _ (Discrete.monoidal ℕ) (Discrete ℕ) _
        (Discrete.monoidal ℕ), ∀ n : ℕ, (F.obj ⟨n⟩).as = 0 := by
  rintro ⟨F, hF⟩
  have h := (discrete_obj_one_mul F 1 1).1
  rw [hF 1] at h
  exact zero_ne_one h

/-- Non-example. On types with the cartesian product, the constant functor with a two-element
value is not the functor of a strong monoidal functor: its value on the one-element unit would
have one element. With conjunction it is lax monoidal, and with the diagonal oplax monoidal. -/
theorem not_exists_const_bool :
    ¬ ∃ F : StrongMonoidalFunctor Type Type, F.toFunctor = (Functor.const Type).obj Bool := by
  rintro ⟨⟨_, core⟩, rfl⟩
  have hs : Subsingleton (𝟙_ Type) := inferInstanceAs (Subsingleton PUnit)
  have h : core.εIso.inv true = core.εIso.inv false := Subsingleton.elim _ _
  have h' := congrArg core.εIso.hom h
  simp at h'

end Examples

end CategoryTheory.StrongMonoidalFunctor
