/-
Tests of the diagrams indexed by the classifying category of a group.
-/
import Canon.CategoryTheory.ClassifyingCategory
import Mathlib.Algebra.Group.Action.End
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests of `BG`-diagrams

* A `BG`-diagram takes the same value on every object of `BG`, sends the unit of `G` to the
  identity, and sends a product `g * h` to the composite "first `h`, then `g`": the group acts on
  the left.
* The `BG`-diagrams in `M` are in bijection with the pairs of an object `X` of `M` and a monoid
  homomorphism from `G` to the endomorphisms of `X`, and the category of `BG`-diagrams is
  equivalent to Mathlib's category of actions of `G` on objects of `M`.
* Examples: a set with an action of `G`, in particular `G` acting on itself by left translations,
  where `g` is sent to the map `h ↦ g * h`; the trivial action on any object.
* For the permutations of three letters acting on themselves, the images of two elements are not
  composed in the other order, so that the action is not a right action.
-/

namespace CategoryTheory.BGDiagram

universe u v w

open SingleObj

variable {G : Type u} [Group G] {M : Type v} [Category.{w} M]

/-- Property. `BG` has a single object: a `BG`-diagram takes the same value on every object. -/
theorem obj_eq_obj_star (F : BGDiagram G M) (x : SingleObj G) :
    F.obj x = F.obj (SingleObj.star G) :=
  rfl

/-- Property. A `BG`-diagram sends the unit of the group to the identity. -/
theorem map_one (F : BGDiagram G M) :
    F.map (X := SingleObj.star G) (Y := SingleObj.star G) (1 : G) = 𝟙 (F.obj (SingleObj.star G)) :=
  F.map_id _

/-- Property. A `BG`-diagram sends the product `g * h` to the composite of the image of `h`
followed by the image of `g`: the group acts on the left. -/
theorem map_mul (F : BGDiagram G M) (g h : G) :
    F.map (X := SingleObj.star G) (Y := SingleObj.star G) (g * h) =
      F.map (X := SingleObj.star G) (Y := SingleObj.star G) h ≫
        F.map (X := SingleObj.star G) (Y := SingleObj.star G) g :=
  F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g

/-- The object with a monoid homomorphism from `G` to its endomorphisms that a `BG`-diagram
amounts to: its value on the object of `BG`, with the images of the elements of `G`. -/
def toSigma (F : BGDiagram G M) : Σ X : M, G →* End X :=
  ⟨F.obj (SingleObj.star G),
    { toFun := fun g => F.map (X := SingleObj.star G) (Y := SingleObj.star G) g
      map_one' := F.map_id _
      map_mul' := fun g h =>
        F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g }⟩

/-- The `BG`-diagram given by an object and a monoid homomorphism from `G` to its
endomorphisms. -/
def ofSigma (p : Σ X : M, G →* End X) : BGDiagram G M :=
  SingleObj.functor p.2

/-- Value. The pair attached to a `BG`-diagram consists of its value on the object of `BG` and of
the images of the elements of `G`. -/
theorem toSigma_fst_and_snd_apply (F : BGDiagram G M) :
    (toSigma F).1 = F.obj (SingleObj.star G) ∧
      ∀ g : G, (toSigma F).2 g = F.map (X := SingleObj.star G) (Y := SingleObj.star G) g :=
  ⟨rfl, fun _ => rfl⟩

/-- Value. The `BG`-diagram attached to an object `X` and a homomorphism `ρ` takes the value `X`
and sends `g` to `ρ g`. -/
theorem ofSigma_obj_and_map (X : M) (ρ : G →* End X) :
    (ofSigma ⟨X, ρ⟩ : BGDiagram G M).obj (SingleObj.star G) = X ∧
      ∀ g : G, (ofSigma ⟨X, ρ⟩ : BGDiagram G M).map (X := SingleObj.star G)
        (Y := SingleObj.star G) g = ρ g :=
  ⟨rfl, fun _ => rfl⟩

/-- Property. Passing from a `BG`-diagram to its pair and back gives the diagram again. -/
theorem ofSigma_toSigma (F : BGDiagram G M) : ofSigma (toSigma F) = F :=
  rfl

/-- Property. Passing from a pair to its `BG`-diagram and back gives the pair again. -/
theorem toSigma_ofSigma (p : Σ X : M, G →* End X) : toSigma (ofSigma p : BGDiagram G M) = p :=
  rfl

/-- Property. A `BG`-diagram in `M` amounts to an object `X` of `M` with a monoid homomorphism
from `G` to the endomorphisms of `X`: the two constructions are inverse bijections. -/
theorem bijective_toSigma :
    Function.Bijective (toSigma : BGDiagram G M → Σ X : M, G →* End X) :=
  ⟨fun F F' h => by rw [← ofSigma_toSigma F, h, ofSigma_toSigma],
    fun p => ⟨ofSigma p, toSigma_ofSigma p⟩⟩

/-- Property. The category of `BG`-diagrams in `M` is equivalent to the category of objects of
`M` with an action of `G`. -/
theorem nonempty_equivalence_action : Nonempty (BGDiagram G M ≌ Action M G) :=
  ⟨(Action.functorCategoryEquivalence M G).symm⟩

/-- The `BG`-diagram of sets given by a set `X` on which `G` acts. -/
def ofMulAction (G : Type u) [Group G] (X : Type u) [MulAction G X] : BGDiagram G (Type u) :=
  ofSigma ⟨X,
    { toFun := fun g => ↾fun x : X => g • x
      map_one' := ConcreteCategory.hom_ext _ _ fun x => one_smul G x
      map_mul' := fun g h => ConcreteCategory.hom_ext _ _ fun x => mul_smul g h x }⟩

/-- Example. A set on which `G` acts is a `BG`-diagram of sets: its value is the set, and `g` is
sent to the map `x ↦ g • x`. -/
theorem ofMulAction_map_apply (X : Type u) [MulAction G X] (g : G) (x : X) :
    (ofMulAction G X).map (X := SingleObj.star G) (Y := SingleObj.star G) g x = g • x :=
  rfl

/-- Example. The group acting on itself by left translations: `g` is sent to `h ↦ g * h`. -/
theorem ofMulAction_self_map_apply (g h : G) :
    (ofMulAction G G).map (X := SingleObj.star G) (Y := SingleObj.star G) g h = g * h :=
  rfl

/-- Example. The trivial action on an object `X`: the diagram with value `X` that sends every
element of the group to the identity. -/
theorem ofSigma_one_map (X : M) (g : G) :
    (ofSigma ⟨X, 1⟩ : BGDiagram G M).map (X := SingleObj.star G) (Y := SingleObj.star G) g =
      𝟙 X :=
  rfl

/-- Property. In a `BG`-diagram of sets the group acts on the left:
`(g * h) • x = g • (h • x)`. -/
theorem map_mul_apply (F : BGDiagram G (Type u)) (g h : G) (x : F.obj (SingleObj.star G)) :
    F.map (X := SingleObj.star G) (Y := SingleObj.star G) (g * h) x =
      F.map (X := SingleObj.star G) (Y := SingleObj.star G) g
        (F.map (X := SingleObj.star G) (Y := SingleObj.star G) h x) := by
  rw [map_mul]
  rfl

/-- Non-example. The images are not composed in the other order: for the permutations of three
letters acting on themselves by left translations, the image of `g * h` is not the image of `g`
followed by the image of `h`, for the transpositions `g = (0 1)` and `h = (1 2)`. -/
theorem ofMulAction_perm_map_mul_ne :
    (ofMulAction (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).map
        (X := SingleObj.star (Equiv.Perm (Fin 3))) (Y := SingleObj.star (Equiv.Perm (Fin 3)))
        (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
      (ofMulAction (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).map
          (X := SingleObj.star (Equiv.Perm (Fin 3))) (Y := SingleObj.star (Equiv.Perm (Fin 3)))
          (Equiv.swap 0 1) ≫
        (ofMulAction (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).map
          (X := SingleObj.star (Equiv.Perm (Fin 3))) (Y := SingleObj.star (Equiv.Perm (Fin 3)))
          (Equiv.swap 1 2) := by
  intro h
  have h1 := congrArg (fun f : Equiv.Perm (Fin 3) ⟶ Equiv.Perm (Fin 3) => f 1 0) h
  revert h1
  decide

end CategoryTheory.BGDiagram
