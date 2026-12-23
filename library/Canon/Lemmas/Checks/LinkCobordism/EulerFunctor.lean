/-
The Euler characteristic is a functor on link cobordisms.
-/
import Canon.Knot.CobordismCategory
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Mathlib.CategoryTheory.SingleObj

/-!
# The Euler characteristic of link cobordisms

The map of link homology of a link cobordism `S` shifts a degree by `(1 - n) χ(S)`, so for a functor
`χ(S)` has to depend on the isotopy class of `S` alone and to be additive.
It is: the Euler characteristic of the surfaces is a functor from the category of link cobordisms
to the group of the integers.

## Main result

* `Checks.LinkCobordism.exists_eulerFunctor`
-/

open CategoryTheory Knot AlgebraicTopology

noncomputable section

namespace Checks.LinkCobordism

/-- The Euler characteristic of the surface of a morphism. -/
def euler {X Y : LinkCob} (f : X ⟶ Y) : ℤ :=
  Quot.lift (r := Knot.LinkCobordism.IsotopicB) (fun S => eulerCharacteristic S.surface)
    (fun _ _ h => Knot.LinkCobordism.eulerCharacteristic_congr h) f

/-- The Euler characteristic of the morphism of a link cobordism is that of its surface. -/
theorem euler_homMk {X Y : LinkCob} (S : Knot.LinkCobordism X.2 Y.2) :
    euler (LinkCob.homMk S : X ⟶ Y) = eulerCharacteristic S.surface := rfl

/-- The Euler characteristic of a composition is the sum of the Euler characteristics. -/
theorem euler_comp {X Y Z : LinkCob} (f : X ⟶ Y) (g : Y ⟶ Z) :
    euler (f ≫ g) = euler f + euler g := by
  obtain ⟨S⟩ := f
  obtain ⟨T⟩ := g
  exact Knot.LinkCobordism.eulerCharacteristic_surface_stack S T

/-- The Euler characteristic of an identity is zero. -/
theorem euler_id (X : LinkCob) : euler (𝟙 X) = 0 := by
  have h := euler_comp (𝟙 X) (𝟙 X)
  rw [Category.comp_id] at h
  linarith

/-- The Euler characteristic of the surfaces is a functor from the category of link cobordisms to
the group of the integers. -/
theorem exists_eulerFunctor :
    ∃ F : LinkCob ⥤ SingleObj (Multiplicative ℤ),
      ∀ (X Y : LinkCob) (S : Knot.LinkCobordism X.2 Y.2),
        F.map (LinkCob.homMk S : X ⟶ Y) =
          Multiplicative.ofAdd (eulerCharacteristic S.surface) :=
  ⟨{  obj := fun _ => SingleObj.star _
      map := fun f => Multiplicative.ofAdd (euler f)
      map_id := fun X => congrArg Multiplicative.ofAdd (euler_id X)
      map_comp := fun f g =>
        congrArg Multiplicative.ofAdd ((euler_comp f g).trans (add_comm _ _)) },
    fun _ _ S => congrArg Multiplicative.ofAdd (euler_homMk S)⟩

end Checks.LinkCobordism
