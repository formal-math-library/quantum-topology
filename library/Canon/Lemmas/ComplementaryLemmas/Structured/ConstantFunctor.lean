import Canon.Geometry.Manifold.WithInclusions
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The constant pseudofunctor on manifolds

For a category `C` the constant pseudofunctor with value `C` gives every manifold the objects of `C`
as its structures, and restrictions do nothing. With the one-object groupoid of a group `G` for `C`
these are trivial principal `G`-bundles and their constant gauge transformations.
-/

open CategoryTheory Opposite

universe v u

noncomputable section

namespace ComplementaryLemmas.Structured

/-- The structure whose values on all manifolds are the objects of `C`. -/
def constant (d : ℕ) (C : Type u) [Category.{v} C] :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u} :=
  ((Functor.const _).obj (Cat.of C)).toPseudofunctor'

variable {d : ℕ} {C : Type u} [Category.{v} C]

theorem toNatIso_eqToIso_app {D E : Cat.{v, u}} {f g : D ⟶ E} (h : f = g) (x : D) :
    (Cat.Hom.toNatIso (eqToIso h)).app x = eqToIso (by rw [h]) := by
  subst h
  rfl

/-- Restricting a constant structure twice is restricting it once, by the identity. -/
theorem constant_mapComp_app {a b c : LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : C) :
    (Cat.Hom.toNatIso ((constant d C).mapComp' f g (f ≫ g) rfl)).app x = Iso.refl x := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact toNatIso_eqToIso_app (D := Cat.of C) (E := Cat.of C) (f := (constant d C).map (f ≫ g))
    (g := (constant d C).map f ≫ (constant d C).map g) rfl x

end ComplementaryLemmas.Structured
