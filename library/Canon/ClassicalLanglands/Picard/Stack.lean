import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Stacks of line bundles

For a functor `F` from a category `C` to schemes, the groupoids of line bundles on the schemes
`F c` form a pseudofunctor on `Cᵒᵖ`. For `F S = X × S` it is the Picard stack of `X`, and for
`F S = S` the classifying stack of the multiplicative group.
-/

open CategoryTheory Opposite MonoidalCategory
open scoped CategoryTheory.Bicategory

universe w v u

namespace AlgebraicGeometry

/-- `𝒪`-modules with their inverse images, as a category-valued pseudofunctor on schemes. -/
noncomputable def moduleInverseImage : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable {C : Type w} [Category.{v} C]

/-- Invertibility, as a property of the modules on the schemes `F c`. -/
def invertibleProperty (F : C ⥤ Scheme.{u}) :
    (F.op.toPseudofunctor.comp moduleInverseImage).ObjectProperty :=
  ⟨fun c => Scheme.Modules.IsInvertible (X := F.obj c.as.unop)⟩

instance (F : C ⥤ Scheme.{u}) : (invertibleProperty F).IsClosedUnderMapObj where
  map_obj hM f := hM.pullback (F.map f.as.unop)

/-- The stack of line bundles along `F : C ⥤ Scheme`: over `c` the groupoid of line bundles on
`F c` with all isomorphisms, a map acting by inverse image. For `F S = X × S` it is the Picard
stack of `X`, and for `F S = S` the classifying stack `B𝔾_m`.

See more: standard textbooks -/
noncomputable def lineBundleStack (F : C ⥤ Scheme.{u}) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (invertibleProperty F).fullsubcategory.coreLocallyDiscrete

variable {B : Scheme.{u}}

/-- The Picard stack of a scheme `X` over `B`: to a `B`-scheme `S` it gives the groupoid of line
bundles on `X ×_B S`.

See more: standard textbooks -/
noncomputable def picardStack (X : Over B) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  lineBundleStack (tensorLeft X ⋙ Over.forget B)

/-- The classifying stack `B𝔾_m` over `B`: to a `B`-scheme `S` it gives the groupoid of line
bundles on `S`.

See more: standard textbooks -/
noncomputable def classifyingStackGm (B : Scheme.{u}) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  lineBundleStack (Over.forget B)

end AlgebraicGeometry
