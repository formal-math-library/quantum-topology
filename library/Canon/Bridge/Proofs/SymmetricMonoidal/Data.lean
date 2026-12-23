/-
The structure cells of a bundled symmetric monoidal bicategory, read as unbundled data.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data

/-!
# Symmetric monoidal bicategories as unbundled data

A bundled `SymMonBicat` gives the data of a `Canon.SymmetricMonoidalBicategoryData` on its
carrier: the right unitor is read as the adjoint inverse `a ⟶ a ⊗ 1`, the braiding keeps only
its components, and the syllepsis is the iso from the identity to the double braiding.  The
coherence cells are those with which Table 2.5 is evaluated in `SymMonBicat.evalSymbol₂`.

## Main definitions

* `Canon.Bridge.appEquiv`: a component of an equivalence of pseudofunctors, as an adjoint
  equivalence.
* `Canon.Bridge.symMonData`: the data of a bundled symmetric monoidal bicategory.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

/-- The component at `x` of an adjoint equivalence of pseudofunctors, with the components of its
unit and counit. -/
def appEquiv {B : Type u'} [Bicategory.{w', v'} B] {M : Type u} [Bicategory.{w, v} M]
    {F G : B ⥤ᵖ M} (e : F ≌ G) (x : B) : F.obj x ≌ G.obj x where
  hom := e.hom.app x
  inv := e.inv.app x
  unit := e.unitAppIso x
  counit := e.counitAppIso x
  left_triangle := by
    ext
    exact congrArg (fun m => m.as.app x) e.left_triangle_hom

/-- An adjoint equivalence read from its target to its source. -/
def symmEquiv {M : Type u} [Bicategory.{w, v} M] {a b : M} (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := by
    ext
    have h := congrArg Iso.inv (Bicategory.rightZigzagIso_symm e.unit e.counit)
    have hr := congrArg Iso.inv e.right_triangle
    simp only [Iso.symm_inv] at h
    simp_all [Bicategory.leftZigzagIso, Bicategory.rightZigzagIso]

variable (M : SymMonBicat.{w, v, u})

/-- The unbundled data of a bundled symmetric monoidal bicategory. -/
@[reducible]
def symMonData : SymmetricMonoidalBicategoryData M.carrier where
  unit := M.monoidal.tensorUnit.unit
  tensor := M.monoidal.tensor
  associator a b c := appEquiv M.monoidal.associator ((a, b), c)
  associatorNat f g h := M.monoidal.assocNat f g h
  leftUnitor a := appEquiv M.monoidal.tensorUnit.leftUnitor a
  leftUnitorNat f := M.monoidal.tensorUnit.lNat f
  rightUnitor a := symmEquiv (appEquiv M.monoidal.tensorUnit.rightUnitor a)
  rightUnitorNat f := M.monoidal.tensorUnit.rightUnitor.inv.naturality f
  braiding a b := M.symmetric.braiding.bApp a b
  braidingNat f g := M.symmetric.braiding.bNat f g
  pentagonator a b c d := M.monoidal.pentagonator.app a b c d
  middleUnit a b := M.middleUnitorIso a b
  leftUnit a b := (M.monoidal.twoUnitors.leftApp a b).symm
  rightUnit a b := M.rightUnitorIso₂ a b
  hexagonatorForward a b c := M.symmetric.hexagonators.hexR a b c
  hexagonatorReverse a b c := M.symmetric.hexagonators.hexS a b c
  syllepsis a b := (M.symmetric.syllepsis.fullTwistIso a b).symm

end Canon.Bridge
