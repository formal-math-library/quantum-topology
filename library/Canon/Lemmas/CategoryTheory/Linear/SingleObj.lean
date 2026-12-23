import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Algebra.Defs

/-!
# The one-object category of an algebra is linear

For a commutative ring `k` and a `k`-algebra `A`, the category `SingleObj A`, whose endomorphisms
of the single object are the elements of `A` with `f ≫ g = g * f`, is `k`-linear.
-/

namespace CategoryTheory

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The one-object category of a `k`-algebra is `k`-linear. A definition, to be made a local
instance where it is used. -/
abbrev SingleObj.linearOfAlgebra : Linear k (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := Algebra.mul_smul_comm r (show A from g) (show A from f)
  comp_smul _ _ _ f r g := Algebra.smul_mul_assoc r (show A from g) (show A from f)

end CategoryTheory
