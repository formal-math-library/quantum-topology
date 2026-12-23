import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs

/-!
# Functions on sets as sheaves

The sheaves of this formalism on a set are its rational functions, with no morphisms but the
identities. The inverse image is composition with the map, the direct image is the sum over the
fibres. A group object acts on itself by translations, and these move the skyscrapers.

* `ComplementaryLemmas.functionSheaves`: the formalism.
* `ComplementaryLemmas.skyscraper`: the function that is one at a point and zero elsewhere.
* `ComplementaryLemmas.grpObjOfAddGroup`: an additive group as a group object of the category of sets.
-/

namespace ComplementaryLemmas

open CategoryTheory

/-- Composition with a map, as a homomorphism for the pointwise product of functions. -/
def functionPull {X Y : Type} (f : X ⟶ Y) : (Y → ℚ) →* (X → ℚ) :=
  MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x)

/-- The formalism whose sheaves on a set are the rational functions. -/
noncomputable def functionSheaves : ShriekSheafFormalism Type where
  D X := Discrete (X → ℚ)
  monoidal X := Discrete.monoidal (X → ℚ)
  hasShift X := hasShiftMk _ _
    { F := fun _ => 𝟭 (Discrete (X → ℚ)), zero := Iso.refl _, add := fun _ _ => Iso.refl _ }
  pull f := Discrete.monoidalFunctor (functionPull f)
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (functionPull f)
  pushShriek f := Discrete.functor fun φ => ⟨fun y => ∑ᶠ x ∈ {x | f x = y}, φ x⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun _ => eqToIso (Discrete.ext (funext fun y => by simp))

/-- The function that is one at `a` and zero elsewhere. -/
noncomputable def skyscraper {X : Type} [DecidableEq X] (a : X) : functionSheaves.D X :=
  (⟨fun x => if x = a then 1 else 0⟩ : Discrete (X → ℚ))

/-- An additive group as a group object of the category of sets. -/
@[reducible]
def grpObjOfAddGroup (G : Type) [AddGroup G] : GrpObj G where
  one := TypeCat.ofHom fun _ => 0
  mul := TypeCat.ofHom fun p => p.1 + p.2
  inv := TypeCat.ofHom fun x => -x
  one_mul := by ext ⟨_, x⟩; exact zero_add x
  mul_one := by ext ⟨x, _⟩; exact add_zero x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z
  left_inv := by ext x; exact neg_add_cancel x
  right_inv := by ext x; exact add_neg_cancel x

end ComplementaryLemmas
