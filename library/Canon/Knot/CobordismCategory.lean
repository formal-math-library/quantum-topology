/-
The category of oriented links and link cobordisms.
-/
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category of link cobordisms

The objects of `Knot.LinkCob` are the oriented links of `ℝ³`, and its morphisms are the oriented
link cobordisms in `ℝ³ × [0, 1]` up to isotopy relative to the boundary.  Cobordisms are composed
by stacking, and the identities are the product cobordisms.

## Main definitions

* `Knot.LinkCob`: the category of oriented links and link cobordisms.
* `Knot.LinkCob.homMk`: the morphism given by a link cobordism.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The category of oriented links and link cobordisms.

* An object is an oriented link of `ℝ³`: a number `n` of components together with a link with
  `n` components.
* A morphism from `L₀` to `L₁` is a class of oriented link cobordisms from `L₀` to `L₁`, two
  cobordisms being in the same class as soon as they are isotopic relative to the boundary.
* The identity of `L` is the class of the product cobordism of `L`.
* The composite of the classes of `S` from `L₀` to `L₁` and of `S'` from `L₁` to `L₂` is the
  class of the stack of `S` and `S'`.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: khovanov-rozansky-matrix-factorizations-i p.101
See more: clark-morrison-walker-functoriality p.3
Convention: the objects are parametrized links with numbered components; the product cobordism of `L` is the cylinder `L × ℝ`, and in a stack the first cobordism occupies the heights from `0` to `1 / 2` and the second one the heights from `1 / 2` to `1`, each by an affine change of height. -/
noncomputable def LinkCob : CategoryTheory.Cat.{0, 0} :=
  @CategoryTheory.Cat.of
    (Σ n : ℕ, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    { Hom := fun X Y => Quot (LinkCobordism.IsotopicB (L₀ := X.2) (L₁ := Y.2))
      id := fun X => Quot.mk _ (LinkCobordism.cylinder X.2)
      comp := fun f g => Quot.map₂ LinkCobordism.stack (fun S _ _ h => h.stack_right S)
        (fun _ _ T h => h.stack_left T) f g
      id_comp := by
        rintro X Y ⟨S⟩
        exact (Quot.sound (LinkCobordism.isotopic_cylinder_stack S)).symm
      comp_id := by
        rintro X Y ⟨S⟩
        exact (Quot.sound (LinkCobordism.isotopic_stack_cylinder S)).symm
      assoc := by
        rintro W X Y Z ⟨S₁⟩ ⟨S₂⟩ ⟨S₃⟩
        exact Quot.sound (LinkCobordism.isotopic_stack_assoc S₁ S₂ S₃) }

/-- The morphism given by a link cobordism: its class up to isotopy relative to the boundary. -/
noncomputable def LinkCob.homMk {X Y : LinkCob} (S : LinkCobordism X.2 Y.2) : X ⟶ Y :=
  Quot.mk _ S

end Knot
