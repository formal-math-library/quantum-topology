import Canon.DerivedGeometry.DModules
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.DerivedGeometry.BaseDModule

/-!
# Examples of complexes of D-modules and of linear maps between them

`O_X` in one degree, complexes on the base with their only action, and multiplication by the
coordinate of the affine line, which is linear over functions and does not commute with `d/dx`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.DModuleExamples

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- `O_X` with its action, in degree `m`. -/
abbrev structureComplex (X : Over (Spec (CommRingCat.of k))) (m : ℤ) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) m).obj (structureModule X)

/-- Forgetting the action given to a complex on the base gives the complex back. -/
def forgetWithActionComplexIso (K : CochainComplex (BaseDModule.base k).left.Modules ℤ) :
    ((forgetAction (BaseDModule.base k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((BaseDModule.withAction k).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun n => BaseDModule.forgetWithActionIso k (K.X n))
    fun _ _ _ => SheafOfModules.hom_ext rfl

section AffineLine

open Polynomial DifferentialOperatorSheafTests

variable (k : Type u) [Field k]

/-- The affine line. -/
abbrev line : Over (Spec (CommRingCat.of k)) := specOver k k[X]

/-- The coordinate. -/
abbrev coordinate : Γ((line k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom Polynomial.X

/-- Multiplication by the coordinate on the sections over an open. -/
def scaleSections (M : (line k).left.Modules) (U : (line k).left.Opens) : Γ(M, U) →+ Γ(M, U) :=
  DistribSMul.toAddMonoidHom Γ(M, U) (restrictSections (line k) (le_top : U ≤ ⊤) (coordinate k))

/-- Multiplication by the coordinate on a sheaf of modules. -/
def scale (M : (line k).left.Modules) : M ⟶ M :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (scaleSections k M U.unop)
        naturality := fun U V i => by
          ext s
          change restrictSections (line k) (le_top : V.unop ≤ ⊤) (coordinate k) •
              (show Γ(M, V.unop) from M.presheaf.map i s) =
            M.presheaf.map i (restrictSections (line k) (le_top : U.unop ≤ ⊤) (coordinate k) •
              (show Γ(M, U.unop) from s))
          refine ((M.map_smul i.unop (restrictSections (line k) (le_top : U.unop ≤ ⊤) (coordinate k))
            (show Γ(M, U.unop) from s)).trans ?_).symm
          exact congrArg
            (fun a : Γ((line k).left, V.unop) => a • (show Γ(M, V.unop) from M.presheaf.map i s))
            (restrictSections_restrictSections (line k) le_top i.unop.le (coordinate k)) }
      fun U a s => by
        exact (smul_smul (restrictSections (line k) (le_top : U.unop ≤ ⊤) (coordinate k))
            (show Γ((line k).left, U.unop) from a) (show Γ(M, U.unop) from s)).trans
          ((congrArg (fun b : Γ((line k).left, U.unop) => b • (show Γ(M, U.unop) from s))
            (mul_comm _ _)).trans (smul_smul _ _ _).symm))

/-- Multiplication by the coordinate on a complex of modules. -/
def scaleComplex (K : CochainComplex (line k).left.Modules ℤ) : K ⟶ K where
  f n := scale k (K.X n)
  comm' i j _ := by
    ext U s
    change (K.d i j).app U (restrictSections (line k) (le_top : U ≤ ⊤) (coordinate k) • s) =
      restrictSections (line k) (le_top : U ≤ ⊤) (coordinate k) • (K.d i j).app U s
    exact Scheme.Modules.Hom.app_smul (K.d i j)
      (restrictSections (line k) (le_top : U ≤ ⊤) (coordinate k)) s

end AffineLine

end DerivedGeometry.DModuleExamples

end
