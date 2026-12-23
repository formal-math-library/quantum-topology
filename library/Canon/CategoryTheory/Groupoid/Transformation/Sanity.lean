import Canon.CategoryTheory.Groupoid.Transformation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests of the transformation groupoid

* the objects are the elements of the set, the morphisms from `x` to `y` are the group elements
  carrying `x` to `y`, composition is multiplication, identities are `1` and inverses are
  inverses in the group;
* the set of all morphisms is `G × X`, a pair `(g, x)` having source `x` and target `g • x`;
* two objects are joined by a morphism exactly if they lie in one orbit, and the automorphisms
  of an object are its stabiliser;
* examples: a group acting on itself by left translation (exactly one morphism between any two
  objects), the trivial group (no morphisms between distinct objects), and the permutations of
  three points (each object has two automorphisms).
-/

namespace CategoryTheory.TransformationGroupoid

universe v u

section Structure

variable (G : Type v) [Group G] (X : Type u) [MulAction G X]

/-- The objects of the transformation groupoid are the elements of `X`. -/
def objEquiv : X ≃ TransformationGroupoid G X :=
  ActionCategory.objEquiv G X

/-- The morphisms from `x` to `y` are the elements `g` of the group with `g • x = y`. -/
def homEquiv (x y : X) : (objEquiv G X x ⟶ objEquiv G X y) ≃ {g : G // g • x = y} :=
  Equiv.refl _

variable {G X}

/-- Property. Composition multiplies group elements: the composite of `g : x ⟶ y` and
`h : y ⟶ z` is `h * g`. -/
theorem homEquiv_comp {x y z : X} (f : objEquiv G X x ⟶ objEquiv G X y)
    (f' : objEquiv G X y ⟶ objEquiv G X z) :
    (homEquiv G X x z (f ≫ f') : G) = (homEquiv G X y z f' : G) * (homEquiv G X x y f : G) :=
  rfl

/-- Property. The identity of `x` is the identity of the group. -/
theorem homEquiv_id (x : X) : (homEquiv G X x x (𝟙 (objEquiv G X x)) : G) = 1 :=
  rfl

/-- Property. The inverse of the morphism `g : x ⟶ y` is `g⁻¹ : y ⟶ x`. -/
theorem homEquiv_inv {x y : X} (f : objEquiv G X x ⟶ objEquiv G X y) :
    (homEquiv G X y x (Groupoid.inv f) : G) = (homEquiv G X x y f : G)⁻¹ :=
  rfl

/-- Property. The transformation groupoid is a groupoid: every morphism is invertible, with
inverse the morphism of the inverse group element. -/
theorem inv_comp_comp_inv {p q : TransformationGroupoid G X} (f : p ⟶ q) :
    Groupoid.inv f ≫ f = 𝟙 q ∧ f ≫ Groupoid.inv f = 𝟙 p ∧ (Groupoid.inv f).val = (f.val : G)⁻¹ :=
  ⟨Groupoid.inv_comp f, Groupoid.comp_inv f, rfl⟩

variable (G X)

/-- The set of all morphisms of the transformation groupoid is `G × X`: the morphism `g` from
`x` to `y` corresponds to the pair `(g, x)`, and a pair `(g, x)` to `g : x ⟶ g • x`. -/
def arrowEquiv :
    (Σ p q : TransformationGroupoid G X, (p ⟶ q)) ≃ G × X where
  toFun a := (a.2.2.val, a.1.back)
  invFun a := ⟨objEquiv G X a.2, objEquiv G X (a.1 • a.2), (homEquiv G X _ _).symm ⟨a.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, (x : X)⟩, ⟨⟨⟩, (y : X)⟩, ⟨(g : G), (hg : g • x = y)⟩⟩
    subst hg
    rfl
  right_inv _ := rfl

variable {G X}

/-- Property. The pair `(g, x)` has source `x` and target `g • x`. -/
theorem arrowEquiv_symm_source_target (g : G) (x : X) :
    ((arrowEquiv G X).symm (g, x)).1 = objEquiv G X x ∧
      ((arrowEquiv G X).symm (g, x)).2.1 = objEquiv G X (g • x) :=
  ⟨rfl, rfl⟩

/-- Property. The identity of `x` is the pair `(1, x)`. -/
theorem arrowEquiv_id (x : X) :
    arrowEquiv G X ⟨objEquiv G X x, objEquiv G X x, 𝟙 _⟩ = (1, x) :=
  rfl

/-- Property. The inverse of the pair `(g, x)` is the pair `(g⁻¹, g • x)`. -/
theorem arrowEquiv_inv (g : G) (x : X) :
    arrowEquiv G X ⟨_, _, Groupoid.inv ((arrowEquiv G X).symm (g, x)).2.2⟩ = (g⁻¹, g • x) :=
  rfl

/-- Property. There is a morphism from `x` to `y` exactly if `y` lies in the orbit of `x`. -/
theorem nonempty_hom_iff (x y : X) :
    Nonempty (objEquiv G X x ⟶ objEquiv G X y) ↔ y ∈ MulAction.orbit G x :=
  ⟨fun ⟨f⟩ => ⟨homEquiv G X x y f, (homEquiv G X x y f).property⟩,
    fun ⟨g, hg⟩ => ⟨(homEquiv G X x y).symm ⟨g, hg⟩⟩⟩

/-- Property. The automorphisms of the object `x` are the elements of the stabiliser of `x`. -/
theorem homEquiv_self_mem_stabilizer (x : X) (g : G) :
    (∃ f : objEquiv G X x ⟶ objEquiv G X x, (homEquiv G X x x f : G) = g) ↔
      g ∈ MulAction.stabilizer G x :=
  ⟨fun ⟨f, hf⟩ => hf ▸ (homEquiv G X x x f).property,
    fun hg => ⟨(homEquiv G X x x).symm ⟨g, hg⟩, rfl⟩⟩

end Structure

section Examples

/-- Example. For a group acting on itself by left translation there is exactly one morphism
between any two objects, namely `y * x⁻¹ : x ⟶ y`. -/
theorem existsUnique_hom_translation (G : Type u) [Group G] (x y : G) :
    ∃! f : objEquiv G G x ⟶ objEquiv G G y, (homEquiv G G x y f : G) = y * x⁻¹ := by
  refine ⟨(homEquiv G G x y).symm ⟨y * x⁻¹, by simp⟩, rfl, fun f hf => Subtype.ext hf⟩

/-- Example. For a group acting on itself by left translation any two morphisms with the same
source and target are equal. -/
theorem hom_subsingleton_translation (G : Type u) [Group G] (x y : G) :
    Subsingleton (objEquiv G G x ⟶ objEquiv G G y) :=
  ⟨fun f f' => Subtype.ext (mul_right_cancel
    ((homEquiv G G x y f).property.trans (homEquiv G G x y f').property.symm))⟩

/-- Non-example. The trivial group gives a groupoid without morphisms between distinct
objects. -/
theorem hom_isEmpty_of_ne (X : Type u) [MulAction PUnit.{1} X] {x y : X} (h : x ≠ y) :
    IsEmpty (objEquiv PUnit.{1} X x ⟶ objEquiv PUnit.{1} X y) :=
  ⟨fun f => h (by
    have hf := (homEquiv PUnit.{1} X x y f).property
    rwa [Subsingleton.elim (homEquiv PUnit.{1} X x y f).val 1, one_smul] at hf)⟩

/-- Value. For the permutations of three points acting on these points, the object `0` has
exactly two automorphisms, and there is a morphism from `0` to `1` that swaps the two. -/
theorem perm_three :
    Fintype.card {g : Equiv.Perm (Fin 3) // g • (0 : Fin 3) = 0} = 2 ∧
      ∃ f : objEquiv (Equiv.Perm (Fin 3)) (Fin 3) 0 ⟶ objEquiv (Equiv.Perm (Fin 3)) (Fin 3) 1,
        (homEquiv _ _ 0 1 f : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 :=
  ⟨by decide, (homEquiv _ _ 0 1).symm ⟨Equiv.swap 0 1, by decide⟩, rfl⟩

end Examples

end CategoryTheory.TransformationGroupoid
