import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian

/-!
# Sheaves of modules as sheaves of modules over a ring of constants

On a scheme over `Spec R` a sheaf of `𝒪`-modules is in particular a sheaf of `R`-modules; maps
linear over `R` but not over functions, such as differential operators, live there.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.toConstantScalars f`: the underlying sheaf of `R`-modules;
* `AlgebraicGeometry.Scheme.Modules.transfer`: restriction between pushforwards along two maps
  with the same composite to `Spec R`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {Y Y' : Scheme.{u}} (f : Y ⟶ Spec R)

/-- The scalars of `R` among the global functions of a scheme over `Spec R`. -/
def globalScalars : R →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom

set_option synthInstance.maxHeartbeats 80000 in
/-- Restriction of scalars sends sheaves of modules to sheaves of modules. -/
theorem hasSheafCompose_restrictScalars {A B : Type u} [Ring A] [Ring B] (φ : A →+* B)
    (T : TopCat.{u}) :
    (_root_.Opens.grothendieckTopology T).HasSheafCompose (ModuleCat.restrictScalars.{u} φ) :=
  inferInstance

/-- A sheaf of modules on a scheme over `Spec R`, as a sheaf of `R`-modules. -/
def toConstantScalars : Y.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat :=
  SheafOfModules.forgetToSheafModuleCat Y.ringCatSheaf (op ⊤)
      (Limits.initialOpOfTerminal Limits.isTerminalTop) ⋙
    haveI := hasSheafCompose_restrictScalars (B := Y.ringCatSheaf.obj.obj (op ⊤))
      (globalScalars f) Y.toTopCat
    sheafCompose (_root_.Opens.grothendieckTopology Y.toTopCat)
      (ModuleCat.restrictScalars (R := R) (S := Y.ringCatSheaf.obj.obj (op ⊤)) (globalScalars f))

instance : (toConstantScalars f).Additive where
  map_add := rfl

variable (g g' : Y' ⟶ Y) (hg : g ≫ f = g' ≫ f) (h : ∀ U : Y.Opens, g' ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
  (M : Y'.Modules)

include hg in
theorem app_globalScalars (r : R) (U : Y.Opens) :
    (g.app U ≫ Y'.presheaf.map (homOfLE (h U)).op).hom
        ((Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (globalScalars f r)) =
      (g'.app U).hom
        ((Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (globalScalars f r)) := by
  have e : ∀ (a : Y' ⟶ Y) (V : Y'.Opens) (hV : V ≤ a ⁻¹ᵁ U),
      f.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ a.appLE U V hV =
        (a ≫ f).appLE ⊤ V le_top := by
    intro a V hV
    rw [Scheme.Hom.map_appLE]
    exact (congrArg (· ≫ a.appLE ⊤ V le_top) (Scheme.Hom.app_eq_appLE (f := f) (U := ⊤))).trans
      (Scheme.Hom.appLE_comp_appLE a f ⊤ ⊤ V le_top le_top)
  have e3 : (g ≫ f).appLE ⊤ (g' ⁻¹ᵁ U) le_top = (g' ≫ f).appLE ⊤ (g' ⁻¹ᵁ U) le_top := by
    congr 1
  rw [Scheme.Hom.app_eq_appLE (f := g')]
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso R).inv.hom r))
    ((e g (g' ⁻¹ᵁ U) (h U)).trans (e3.trans (e g' (g' ⁻¹ᵁ U) le_rfl).symm))

include hg in
/-- Restriction from the preimage along `g` to that along `g'` is linear over `R`. -/
def transferLinearMap (U : Y.Opens) :
    (((toConstantScalars f).obj ((pushforward g).obj M)).obj.obj (op U) : ModuleCat.{u} R) →ₗ[R]
      (((toConstantScalars f).obj ((pushforward g').obj M)).obj.obj (op U) : ModuleCat.{u} R) where
  toFun m := (M.presheaf.map (homOfLE (h U)).op).hom m
  map_add' a b := map_add _ a b
  map_smul' r m := by
    refine (M.map_smul (homOfLE (h U))
      ((g.app U).hom ((Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom (globalScalars f r)))
      m).trans ?_
    exact congrArg (· • (M.presheaf.map (homOfLE (h U)).op).hom m)
      (app_globalScalars f g g' hg h r U)

/-- Restriction between the pushforwards along two maps with the same composite to `Spec R`. -/
def transfer : (toConstantScalars f).obj ((pushforward g).obj M) ⟶
    (toConstantScalars f).obj ((pushforward g').obj M) :=
  ⟨{ app := fun U => ConcreteCategory.ofHom (C := ModuleCat.{u} R)
       (transferLinearMap f g g' hg h M U.unop)
     naturality := fun U V i => by
       ext m
       exact (congrArg (fun φ => φ.hom m) (M.presheaf.map_comp
         ((TopologicalSpace.Opens.map g.base).map i.unop).op
           (homOfLE (h V.unop)).op).symm).trans
         (congrArg (fun φ => φ.hom m) (M.presheaf.map_comp (homOfLE (h U.unop)).op
           ((TopologicalSpace.Opens.map g'.base).map i.unop).op)) }⟩

end AlgebraicGeometry.Scheme.Modules

end
