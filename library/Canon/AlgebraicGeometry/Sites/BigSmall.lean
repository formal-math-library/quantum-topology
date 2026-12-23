import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

universe v₁ u₁ u

open CategoryTheory Opposite Bicategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {C : Type u₁} [Category.{v₁} C]

/-- The extension `F_C` of an `O_X`-module `F` to a category `C` of `X`-schemes, given by a
functor `ι : C ⥤ Over X`. It is the presheaf of sets on `C` sending an object `U`, with
structure map `p : U → X`, to `Hom(p^* O_X, p^* F)` in `U.Modules`. A morphism `g : V ⟶ U` over
`X` acts by `φ ↦ g^* φ`, composed with the canonical isomorphisms `g^* p^* ≅ (g ≫ p)^*` of
the inverse-image pseudofunctor `Scheme.Modules.pseudofunctor`. It is Mathlib's
`Pseudofunctor.presheafHom O_X F` restricted along `ι`. Poonen's `F` is quasi-coherent; the
construction applies to any `O_X`-module.
Original citation: Poonen, Rational Points on Varieties, §6.3.
See more: Stacks Project, Tag 03DU.
Catalogue: nt-def-extension-of-a-quasi-coherent-module-to-a-subcategory. -/
noncomputable def extendAlong (ι : C ⥤ Over X) (F : X.Modules) : Cᵒᵖ ⥤ Type u :=
  ι.op ⋙ (Modules.pseudofunctor.comp Adj.forget₁).presheafHom
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) F

/-- The extension `F_fpqc` of an `O_X`-module `F` to the fpqc site `X_fpqc`. It is `F_C` for `C`
the category `Over X` of all `X`-schemes, which underlies `X_fpqc = (Over X,
Scheme.fpqcTopology.over X)`. So `F_fpqc(p : U → X) = Hom(p^* O_X, p^* F)`. Its restriction to
the small étale site, along `Scheme.Etale.forget X`, is `F_et`.
Original citation: Poonen, Rational Points on Varieties, §6.3.
See more: Stacks Project, Tag 03DS.
Catalogue: nt-def-extension-of-a-quasi-coherent-module-to-the-fpqc-site. -/
noncomputable def extendFpqc (F : X.Modules) : (Over X)ᵒᵖ ⥤ Type u :=
  extendAlong (𝟭 (Over X)) F

end AlgebraicGeometry.Scheme.Modules
