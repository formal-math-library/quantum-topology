import Canon.ClassicalLanglands.DModule.Linear
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# De Rham cohomology of D-modules and cup products

For a smooth scheme `X` over a field `k` of characteristic zero, the de Rham cohomology of a left
`D_X`-module `M` in degree `m` is `Ext^m(O_X, M)` in the category of sheaves of left `D_X`-modules,
and classes of `O_X` act on it by Yoneda composition, which is the cup product.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry CategoryTheory.Abelian

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Sheaves of `D_X`-modules have small `Ext` groups. -/
theorem hasExt_differentialOperatorSheaf :
    HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  SheafOfModules.hasExt _

attribute [local instance] hasExt_differentialOperatorSheaf

/-- The map on `Ext^m(O_X, -)` induced by a morphism. -/
abbrev extMap {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) (m : ℕ) :
    Ext (structureModule X) M m →ₗ[k] Ext (structureModule X) N m :=
  (Ext.mk₀ f).postcompOfLinear k (structureModule X) (add_zero m)

/-- The `m`-th de Rham cohomology of a sheaf of left `D_X`-modules `M` on a smooth scheme `X` over a
field `k` of characteristic zero, `Ext^m_{D_X}(O_X, M)`, as a functor to `k`-modules. It is the
`m`-th hypercohomology of the de Rham complex `Ω_{X/k} ⊗ M`, with `Ωʲ_{X/k} ⊗ M` in degree `j`,
naturally in `M` (`ClassicalLanglands.existsUnique_deRhamCohomology_iso_kaehler`). For `M = O_X` it
is the algebraic de Rham complex of `X` (`ClassicalLanglands.AlgebraicDeRham.existsUnique_iso`).

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Etingof, Introduction to algebraic D-modules, Example 2.9; Edixhoven–van der
Geer–Moonen, Abelian Varieties) -/
def deRhamCohomology [CharZero k] [Smooth X.hom] (m : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (Ext (structureModule X) M m)
  map f := ModuleCat.ofHom (extMap X f m)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => Ext.comp_mk₀_id x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by
    simp)

/-- Cup product with a de Rham class `c` of degree `a` of `X`: the natural map
`H^m(X, M) → H^{m'}(X, M)` for `m' = a + m` given by Yoneda composition with `c`.

See more: standard textbooks -/
def cupProduct [CharZero k] [Smooth X.hom] {a m m' : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (h : a + m = m') : deRhamCohomology X m ⟶ deRhamCohomology X m' where
  app M := ModuleCat.ofHom (c.precompOfLinear k M h)
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (Ext.comp_assoc_of_third_deg_zero c x (Ext.mk₀ f) h).symm)

end ClassicalLanglands

end
