import Canon.ClassicalLanglands.DModule.Dimension
import Canon.ClassicalLanglands.DModule.Linear
import Canon.LanglandsStatement.ExtendByZeroOpen
import Canon.LanglandsStatement.SupportedExt
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# Compactly supported de Rham cohomology of a D-module on a locally closed subset

Let `X` be a smooth scheme over a field `k` of characteristic zero, possibly with components of
several dimensions, and let `O_n` be the part of `O_X` on the components of dimension `n`. The
de Rham pushforward of a left D-module `M` to the point has in degree `e` the cohomology
`∏ₙ Ext^{n+e}(O_n, M)`.

For `X` proper, the compactly supported de Rham cohomology in degree `j` of the `*`-restriction of
a holonomic `M` to a locally closed `Z` is given by duality: on the components of dimension `n` it
consists of the maps from `Ext^{n-j}(M_Z, O_n)` to the top de Rham cohomology `Ext^{2n}(O_n, O_n)`
that commute with the endomorphisms of `O_n`, the locally constant functions. The source has
`ℓ`-adic sheaves where D-modules stand here.

## Main definitions

* `LanglandsStatement.pointPushforward`: `H^e(X, -)`.
* `LanglandsStatement.compactDeRham`: `H_c^j(Z, -)`.
* `LanglandsStatement.compactDeRhamMap`: its maps in `Z`.
* `LanglandsStatement.deRhamRestriction`: `H^e(X, -) ⟶ H_c^e(Z, -)` for `Z` closed.
-/

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands

noncomputable section

namespace LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The part of the structure module on the components of dimension `n`. -/
abbrev structureModuleOfDim (n : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  sectionsSupportedIn (structureModule X) (dimensionLocus X n)

/-- The product of a family of functors to modules. -/
def moduleProduct {C : Type*} [Category C] {R : Type u} [Ring R] (F : ℕ → C ⥤ ModuleCat.{u} R) :
    C ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (∀ n, (F n).obj M)
  map f := ModuleCat.ofHom (LinearMap.piMap fun n => ((F n).map f).hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun a => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((F n).map_id M)) (a n))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun a => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((F n).map_comp f g)) (a n))

/-- The product of natural maps between families of functors to modules. -/
def moduleProductMap {C : Type*} [Category C] {R : Type u} [Ring R]
    {F G : ℕ → C ⥤ ModuleCat.{u} R} (η : ∀ n, F n ⟶ G n) : moduleProduct F ⟶ moduleProduct G where
  app M := ModuleCat.ofHom (LinearMap.piMap fun n => ((η n).app M).hom)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun a => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η n).naturality f)) (a n))

/-- The de Rham cohomology `H^e(X, M)` of the pushforward of a left D-module `M` to the point, as
a functor of `M`: on the components of dimension `n` it is `Ext^{n+e}(O_n, M)`. For `X` of pure
dimension `n` it is the de Rham cohomology of `M` in degree `n + e`.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Mustață, D-modules and singularities (lecture notes, 2023), Example 6.16, Remarks
6.53 and 7.35; Schnell, Algebraic D-modules (lecture notes); Chen, Geometric Representation Theory
I, Lecture 11 (Spring 2024), Construction 6.1) -/
def pointPushforward [CharZero k] [Smooth X.hom] (e : ℤ) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k :=
  moduleProduct fun n => IntExt.functor (C := SheafOfModules.{u} (differentialOperatorSheaf X)) k
    (structureModuleOfDim X n) ((n : ℤ) + e)

/-- The compactly supported de Rham cohomology `H_c^j(Z, M)` of the `*`-restriction of a left
D-module `M` to a locally closed subset `Z` of a smooth proper scheme `X`, as a functor of `M`:
on the components of dimension `n`, the maps from `Ext^{n-j}(M_Z, O_n)` to the top de Rham
cohomology `Ext^{2n}(O_n, O_n)` commuting with the endomorphisms of `O_n`. The source has `ℓ`-adic
sheaves in place of D-modules.

See more: zhu-intro-affine-grassmannians p.66
Convention: this is the expression by Verdier duality, the top de Rham cohomology of the proper ambient scheme being one line on each connected component; it is the compactly supported cohomology for holonomic modules and a stated default for other modules. -/
def compactDeRham [CharZero k] [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
    (hZ : IsLocallyClosed Z) (j : ℤ) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k :=
  moduleProduct fun n => SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
    (structureModuleOfDim X n) hZ n j

variable [CharZero k] [Smooth X.hom] [IsProper X.hom]

/-- The natural map `H_c^j(Z, -) ⟶ H_c^j(Z', -)` from a piece `Z` of a closed subset `Z'` whose
complement in `Z'` is closed: extension by zero.

See more: zhu-intro-affine-grassmannians p.66 -/
def compactDeRhamMap {Z Z' : Set X.left} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (hopen : IsClosed (Z' \ Z)) (j : ℤ) :
    compactDeRham X hZ j ⟶ compactDeRham X hZ'.isLocallyClosed j :=
  moduleProductMap fun n =>
    SupportDual.equivariantMap (k := k) (R := differentialOperatorSheaf X)
      (structureModuleOfDim X n) (extendByZeroOpen hZ hZ' hopen) n j

/-- Restriction `H^e(X, -) ⟶ H_c^e(Z, -)` to a closed subset `Z`: a class is composed with the
extensions of the restriction of the module to `Z` by the structure module.

See more: zhu-intro-affine-grassmannians p.66 -/
def deRhamRestriction {Z : Set X.left} (hZ : IsClosed Z) (e : ℤ) :
    pointPushforward X e ⟶ compactDeRham X hZ.isLocallyClosed e :=
  moduleProductMap fun n => SupportDual.equivariantOfExt (k := k)
    (R := differentialOperatorSheaf X) (structureModuleOfDim X n) hZ n e

end LanglandsStatement
