/-
The locally discrete bicategory of a thin category with all morphisms: a zero 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteLinear

/-!
# The locally discrete bicategory of a thin category is a zero 2-category

In the locally discrete bicategory of a thin category there is exactly one 2-morphism between
two parallel 1-morphisms, so every 1-morphism is a zero object of its category of 1-morphisms.
When there is a morphism between any two objects of the thin category, every category of
1-morphisms is a zero category: the bicategory is locally semisimple, every 1-morphism has both
adjoints, no object is simple and every object is zero.

## Main results

* `CategoryTheory.LocallyDiscrete.isZero_hom`: every 1-morphism is a zero object.
* `CategoryTheory.LocallyDiscrete.not_isSimple`: no object is simple.
* `CategoryTheory.LocallyDiscrete.isLocallyFiniteSemisimple`: the bicategory is locally finite
  semisimple when every category of 1-morphisms has an object.
* `CategoryTheory.LocallyDiscrete.adjunction`: any two 1-morphisms in opposite directions are
  adjoint.
* `CategoryTheory.LocallyDiscrete.preadditiveHomUnit`,
  `CategoryTheory.LocallyDiscrete.linearHomUnit`: the zero 2-category, the locally discrete
  bicategory of the category with one object and one morphism.
-/

namespace CategoryTheory.LocallyDiscrete

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

attribute [local instance] unique2Hom preadditiveHom

/-- Every 1-morphism of the locally discrete bicategory of a thin category is a zero object. -/
theorem isZero_hom {a b : LocallyDiscrete C} (f : a ⟶ b) : IsZero f :=
  ⟨fun g => ⟨unique2Hom f g⟩, fun g => ⟨unique2Hom g f⟩⟩

/-- No object of the locally discrete bicategory of a thin category is simple: every object is
a zero object, all of its 1-endomorphisms being zero. -/
theorem not_isSimple (a : LocallyDiscrete C) : ¬ Bicategory.IsSimple a :=
  fun h => h.1 (Bicategory.isZeroObject_of_forall_isZero isZero_hom)

/-- A category of 1-morphisms of the locally discrete bicategory of a thin category has finite
direct sums as soon as it has an object: each of its objects is the direct sum of any family. -/
theorem hasFiniteBiproducts_hom {a b : LocallyDiscrete C} (f : a ⟶ b) :
    HasFiniteBiproducts (a ⟶ b) :=
  ⟨fun _ => ⟨fun _ => ⟨⟨⟨
    { pt := f
      π := fun _ => default
      ι := fun _ => default
      ι_π := fun _ _ => Subsingleton.elim _ _ },
    isBilimitOfTotal _ (Subsingleton.elim _ _)⟩⟩⟩⟩⟩

/-- A category of 1-morphisms of the locally discrete bicategory of a thin category is
semisimple as soon as it has an object: each of its objects is the direct sum of the empty
family, and none is simple. -/
theorem isSemisimpleCategory_of_hom {a b : LocallyDiscrete C} (f : a ⟶ b) :
    IsSemisimpleCategory (a ⟶ b) :=
  { isSemisimpleObject := fun g =>
      ⟨0, Fin.elim0,
        { pt := g
          π := fun i => i.elim0
          ι := fun i => i.elim0
          ι_π := fun i => i.elim0 },
        fun i => i.elim0, ⟨isBilimitOfTotal _ (Subsingleton.elim _ _)⟩, ⟨Iso.refl g⟩⟩
    comp_ne_zero := fun hf _ => absurd (Subsingleton.elim _ _) hf
    toHasFiniteBiproducts := hasFiniteBiproducts_hom f
    toIsIdempotentComplete :=
      ⟨fun g _ _ => ⟨g, 𝟙 g, 𝟙 g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }

/-- A category of 1-morphisms of the locally discrete bicategory of a thin category has no simple
object, so its simple objects fall into finitely many isomorphism classes. -/
theorem finite_simpleClasses_hom (a b : LocallyDiscrete C) :
    Finite {x : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple x.out} :=
  haveI : IsEmpty {x : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple x.out} :=
    ⟨fun x => haveI := x.2; Simple.not_isZero x.1.out (isZero_hom _)⟩
  Finite.of_subsingleton

/-- The locally discrete bicategory of a thin category in which any two objects are joined by a
morphism is locally finite semisimple. -/
theorem isLocallyFiniteSemisimple (h : ∀ a b : LocallyDiscrete C, Nonempty (a ⟶ b)) :
    Bicategory.IsLocallyFiniteSemisimple (LocallyDiscrete C) :=
  { homBiproducts := fun a b => hasFiniteBiproducts_hom (h a b).some
    whiskerLeft_add := fun _ _ _ _ _ => Subsingleton.elim _ _
    add_whiskerRight := fun _ _ _ => Subsingleton.elim _ _
    isSemisimpleCategory := fun a b => isSemisimpleCategory_of_hom (h a b).some
    finite_simpleClasses := finite_simpleClasses_hom }

/-- In the locally discrete bicategory of a thin category, any two 1-morphisms in opposite
directions are adjoint. -/
def adjunction {a b : LocallyDiscrete C} (f : a ⟶ b) (g : b ⟶ a) : Bicategory.Adjunction f g where
  unit := default
  counit := default
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-! ### The zero 2-category -/

/-- The zero groups of 2-morphisms of the zero 2-category: the locally discrete bicategory of the
category with one object and one morphism. -/
abbrev preadditiveHomUnit (a b : LocallyDiscrete (Discrete Unit)) : Preadditive (a ⟶ b) :=
  preadditiveHom a b

attribute [local instance] preadditiveHomUnit

/-- The zero vector spaces of 2-morphisms of the zero 2-category. -/
abbrev linearHomUnit (k : Type*) [Field k] (a b : LocallyDiscrete (Discrete Unit)) :
    Linear k (a ⟶ b) :=
  linearHom k a b

/-- Any two objects of the zero 2-category are joined by a 1-morphism. -/
theorem nonempty_hom_unit (a b : LocallyDiscrete (Discrete Unit)) : Nonempty (a ⟶ b) :=
  ⟨⟨⟨⟨Subsingleton.elim _ _⟩⟩⟩⟩

end CategoryTheory.LocallyDiscrete
