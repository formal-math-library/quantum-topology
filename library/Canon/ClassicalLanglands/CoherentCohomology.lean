import Canon.Lemmas.ClassicalLanglands.SchemeModules
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.RingTheory.Flat.Basic

/-!
# Coherent cohomology over an affine base

For a morphism `f : X ⟶ Spec A` and a sheaf `F` of `O_X`-modules, this file defines the
`A`-module of global sections of `F`, its right derived functor `RΓ(X, -)` on the derived
category of all `O_X`-modules, the cohomology modules `Hⁱ(X, F)`, and flatness of `F` over `A`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsFunctor f`: `F ↦ Γ(X, F)` with values in `A`-modules.
* `AlgebraicGeometry.Scheme.Modules.derivedSections f`: the functor `RΓ(X, -)` from the bounded
  below derived category of `O_X`-modules to that of `A`-modules.
* `AlgebraicGeometry.Scheme.Modules.cohomologyModule f F i`: the `A`-module `Hⁱ(X, F)`.
* `AlgebraicGeometry.Scheme.Modules.cohomologyFunctor f i`: `F ↦ Hⁱ(X, F)` as a functor.
* `AlgebraicGeometry.Scheme.Modules.IsFlatOverSpec f F`: the stalks of `F` are flat `A`-modules.
-/

universe w w' u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- The `A`-module of global sections `Γ(X, F)` of an `O_X`-module `F`, for `X` over `Spec A`:
the global sections of the pushforward of `F` to `Spec A`, with `a ∈ A` acting through its image
in `Γ(X, O_X)`.
See more: Grothendieck–Dieudonné, EGA III, 1.4 (standard) -/
noncomputable def sectionsFunctor : X.Modules ⥤ ModuleCat.{u} A :=
  pushforward f ⋙ moduleSpecΓFunctor

instance sectionsFunctor_additive : (sectionsFunctor f).Additive := by
  have : (moduleSpecΓFunctor (R := A) : (Spec A).Modules ⥤ ModuleCat.{u} A).Additive :=
    moduleSpecΓFunctor_additive
  unfold sectionsFunctor
  infer_instance

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The derived global sections `RΓ(X, -)`: the right derived functor of the global sections
functor from the bounded below derived category of all `O_X`-modules to that of `A`-modules.
See more: Grothendieck–Dieudonné, EGA III, 0.12 and 1.4 (standard)
Convention: hypercohomology is taken in the setting of a scheme `X` over `Spec A`, for complexes of `O_X`-modules, with values in `A`-modules. -/
noncomputable def derivedSections :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus (ModuleCat.{u} A) :=
  (sectionsFunctor f).rightDerivedFunctorPlus

/-- The derived global sections `RΓ(X, F)` of one `O_X`-module, as an object of the derived
category of `A`-modules.
See more: Grothendieck–Dieudonné, EGA III, 0.12 and 1.4 (standard)
Convention: hypercohomology is taken in the setting of a scheme `X` over `Spec A`, here of one `O_X`-module in degree zero, with values in `A`-modules. -/
noncomputable def derivedSectionsObj (F : X.Modules) : DerivedCategory (ModuleCat.{u} A) :=
  ((derivedSections f).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F)).obj

/-- The cohomology module `Hⁱ(X, F)`: the degree `i` cohomology of `RΓ(X, F)`, with its
structure of an `A`-module.
See more: Grothendieck–Dieudonné, EGA III, 1.4 (standard) -/
noncomputable def cohomologyModule (F : X.Modules) (i : ℤ) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (derivedSectionsObj f F)

/-- The functor `F ↦ Hⁱ(X, F)` from sheaves of modules on `X` to `A`-modules; its value at `F`
is `cohomologyModule f F i` by definition.

See more: Grothendieck–Dieudonné, EGA III, 0.12 and 1.4 (standard) -/
noncomputable def cohomologyFunctor (i : ℤ) : X.Modules ⥤ ModuleCat.{u} A :=
  DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ derivedSections f ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) i

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The ring map from `A` to the local ring of `X` at `x` given by `f`. -/
noncomputable def toStalkHom (x : X) : A ⟶ X.presheaf.stalk x :=
  (ΓSpecIso A).inv ≫ f.appTop ≫ X.presheaf.Γgerm x

/-- The stalk of a presheaf of modules on a space is a module over the stalk of the rings. -/
noncomputable abbrev presheafStalkModule {T : TopCat.{u}} {R : T.Presheaf CommRingCat.{u}}
    (M : _root_.PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (x : T) :
    Module ↑(R.stalk x) ↑(TopCat.Presheaf.stalk M.presheaf x) :=
  inferInstance

/-- The stalk of an `O_X`-module at `x` is a module over `A`, through the map from `A` to the
local ring at `x`. -/
noncomputable abbrev stalkModuleOver (F : X.Modules) (x : X) : Module A (F.presheaf.stalk x) :=
  letI : Module ↑(X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) F.val x
  Module.compHom (F.presheaf.stalk x) (toStalkHom f x).hom

/-- An `O_X`-module `F` is flat over `A` (along `f : X ⟶ Spec A`) if each of its stalks `F_x` is a
flat `A`-module. This is the same as flatness over the local ring of `Spec A` at the image of
`x`, as that ring is a localisation of `A`.
See more: Grothendieck–Dieudonné, EGA IV, 2.1.1 (standard) -/
def IsFlatOverSpec (F : X.Modules) : Prop :=
  ∀ x : X, @Module.Flat A (F.presheaf.stalk x) _ _ (stalkModuleOver f F x)

end AlgebraicGeometry.Scheme.Modules
