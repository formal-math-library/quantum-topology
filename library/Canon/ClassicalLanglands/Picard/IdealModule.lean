import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# The ideal sheaf of a morphism as a module
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The ideal sheaf of `i : Z ⟶ Y` as an `𝒪_Y`-module: the kernel of `𝒪_Y ⟶ i_*𝒪_Z`. For the
inclusion of a point `y` of a smooth curve it is the line bundle `𝒪(-y)`.

See more: standard textbooks -/
noncomputable def idealModule {Z Y : Scheme.{u}} (i : Z ⟶ Y) : Y.Modules :=
  kernel (unitToPushforward i)

end AlgebraicGeometry.Scheme.Modules
