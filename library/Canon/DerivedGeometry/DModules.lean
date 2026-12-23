import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Quasi-coherent left D-modules

For a scheme `X` over `Spec k`, left modules over the sheaf `D_X` of differential operators whose
underlying `O_X`-module is quasi-coherent, the forgetful functor to `O_X`-modules, and `O_X` with
its tautological action.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The forgetful functor from sheaves of left `D_X`-modules to `O_X`-modules, restricting scalars
along `O_X → D_X`. -/
def forgetAction : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ X.left.Modules :=
  SheafOfModules.restrictScalars (structureToDifferentialOperatorSheaf X)

/-- The sheaves of left `D_X`-modules which are quasi-coherent as `O_X`-modules, for any scheme `X`
over any commutative ring `k`; the usual case is a smooth variety over a field of characteristic
zero.

See more: standard textbooks -/
def isQuasicoherentDModule :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => ((forgetAction X).obj M).IsQuasicoherent

/-- The category of left `D_X`-modules on a scheme `X` over `k` which are quasi-coherent over
`O_X`, with the `D_X`-linear maps.  Here `X` is any scheme over any commutative ring `k`; the usual
case is a smooth variety over a field of characteristic zero.

See more: standard textbooks -/
abbrev DModule : Type (u + 1) :=
  (isQuasicoherentDModule X).FullSubcategory

/-- The underlying `O_X`-module of a D-module. -/
def DModule.toModules (A : DModule X) : X.left.Modules :=
  (forgetAction X).obj A.obj

section Structure

attribute [local instance] sectionsAlgebra

/-- The action of a differential operator on `U` on the functions on `U`. -/
@[implicit_reducible]
def operatorAction (U : X.left.Opens) :
    Module ((differentialOperatorSheaf X).obj.obj (op U)) Γ(X.left, U) :=
  Module.compHom Γ(X.left, U)
    ((Pi.evalRingHom (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
      ⟨U, le_rfl⟩).comp (differentialOperatorsOn X U).val.toRingHom)

/-- `O_X` as a presheaf of left modules over `D_X`, operators acting by evaluation. -/
def structurePresheafModule : PresheafOfModules.{u} (differentialOperatorSheaf X).obj where
  obj U :=
    letI := operatorAction X U.unop
    ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) Γ(X.left, U.unop)
  map {U V} i :=
    letI := operatorAction X U.unop
    letI := operatorAction X V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (ModuleCat.of ((differentialOperatorSheaf X).obj.obj V) Γ(X.left, V.unop)))
      { toFun := restrictSections X i.unop.le
        map_add' := map_add _
        map_smul' := fun P s => P.2.1 ⟨U.unop, le_rfl⟩ ⟨V.unop, i.unop.le⟩ i.unop.le s }
  map_id U := by
    let := operatorAction X U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact restrictSections_self X U.unop s
  map_comp {U V W} f g := by
    let := operatorAction X U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact (restrictSections_restrictSections X f.unop.le g.unop.le s).symm

/-- `O_X` with the tautological action of differential operators, as a sheaf of left
`D_X`-modules. -/
def structureModule : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := structurePresheafModule X
  isSheaf := (SheafOfModules.unit X.left.ringCatSheaf).isSheaf

/-- Forgetting the action on `O_X` gives back `O_X`. -/
def forgetActionStructureModuleIso :
    (forgetAction X).obj (structureModule X) ≅ SheafOfModules.unit X.left.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(X.left, U.unop)) }
        fun U (a s : Γ(X.left, U.unop)) => congrArg (fun b : Γ(X.left, U.unop) => b * s)
          (restrictSections_self X U.unop a)
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(X.left, U.unop)) }
        fun U (a s : Γ(X.left, U.unop)) => (congrArg (fun b : Γ(X.left, U.unop) => b * s)
          (restrictSections_self X U.unop a)).symm }

end Structure

/-- `O_X` is quasi-coherent over itself, being free on one generator. -/
theorem unit_isQuasicoherent : (SheafOfModules.unit X.left.ringCatSheaf).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso
    (Limits.coproductUniqueIso fun _ : PUnit.{u + 1} => SheafOfModules.unit X.left.ringCatSheaf)
    (inferInstanceAs (SheafOfModules.free (R := X.left.ringCatSheaf) PUnit.{u + 1}).IsQuasicoherent)

/-- `O_X` as a quasi-coherent `D_X`-module, differential operators acting on functions in the
usual way, for any scheme `X` over any commutative ring `k`.

See more: standard textbooks -/
def DModule.structureSheaf : DModule X :=
  ⟨structureModule X,
    (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso
      (forgetActionStructureModuleIso X).symm (unit_isQuasicoherent X)⟩

end DerivedGeometry
