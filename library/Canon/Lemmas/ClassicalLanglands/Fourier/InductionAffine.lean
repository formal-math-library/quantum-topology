import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BasicOpenModule
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.Fourier.Induction
import Canon.Lemmas.SatakeTheory.RankOne.ScalarLocalisation

/-!
# Induction of quasi-coherent modules on affine opens

On a smooth scheme in characteristic zero the operators on a basic open `D(g)` of an affine open
are those on the affine open with `g` inverted on the left. For a quasi-coherent module `M` the
presheaf `D_X ⊗ M` therefore localizes on affine opens: its associated sheaf, the induced
D-module, has the same sections there and is quasi-coherent.

## Main results

* `ClassicalLanglands.bijective_inductionSection`: sections of the induced module on affine opens.
* `ClassicalLanglands.isQuasicoherentDModule_induceAction`: induction keeps quasi-coherence.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra Scheme.Modules.basicOpenModule

section Operators

variable {U : X.left.Opens} (g : Γ(X.left, U))

/-- Operators as a module over the functions, from the left. -/
@[implicit_reducible]
def leftFunctionsModule : Module Γ(X.left, U) (differentialOperatorsOn X U) :=
  Module.compHom _ (mulOn X U)

/-- Operators on a basic open as a module over the functions on the open, from the left. -/
@[implicit_reducible]
def leftBasicOpenModule : Module Γ(X.left, U) (differentialOperatorsOn X (X.left.basicOpen g)) :=
  Module.compHom _ ((mulOn X _).comp (restrictSections X (X.left.basicOpen_le g)).toRingHom)

attribute [local instance] leftFunctionsModule leftBasicOpenModule

/-- Restriction of operators, linear over the functions acting from the left. -/
def restrictOperatorsLeft : differentialOperatorsOn X U →ₗ[Γ(X.left, U)]
    differentialOperatorsOn X (X.left.basicOpen g) where
  toFun := restrictOperators X (X.left.basicOpen_le g)
  map_add' := map_add _
  map_smul' r P := (map_mul (restrictOperators X (X.left.basicOpen_le g)) (mulOn X U r) P).trans
    (congrArg (· * restrictOperators X (X.left.basicOpen_le g) P)
      (restrictOperators_mulOn_res X (X.left.basicOpen_le g) r))

/-- On an affine open of a smooth scheme in characteristic zero the operators on a basic open are
those on the open with the function inverted on the left. -/
theorem isLocalizedModule_restrictOperatorsLeft [CharZero k] [Smooth X.hom] (hU : IsAffineOpen U) :
    IsLocalizedModule (Submonoid.powers g) (restrictOperatorsLeft g) := by
  have h : ((forgetAction X).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))).IsQuasicoherent :=
    isQuasicoherentDModule_unit (X := X)
  exact Scheme.Modules.isLocalizedModule_resBasicOpen
    ((forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))) g hU

end Operators

variable (M : X.left.Modules) {U V : X.left.Opens}

/-- Sections of the presheaf `D_X ⊗ M`. -/
abbrev InductionSections (U : X.left.Opens) : Type u :=
  (operatorBimodule X).TensorObj M.val U

/-- An open as a neighbourhood of itself. -/
abbrev idNhds (U : X.left.Opens) : RelativeBimodule.Nhds (𝟙 X.left.toTopCat) U :=
  ⟨U, le_rfl⟩

/-- Sections of `D_X ⊗ M` as a module over the functions, from the left. -/
@[implicit_reducible]
def inductionSectionsModule (U : X.left.Opens) : Module Γ(X.left, U) (InductionSections M U) :=
  SatakeTheory.RankOne.scalarPairsModule (structureToDifferentialOperatorSheaf X) M U

attribute [local instance] inductionSectionsModule

/-- An operator tensor a section over the same open. -/
def inductionTmul (P : differentialOperatorsOn X U) : Γ(M, U) →+ InductionSections M U :=
  SatakeTheory.RankOne.scalarTmul (structureToDifferentialOperatorSheaf X) M P

/-- The pairing is additive in the operator. -/
theorem inductionTmul_add (P Q : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionTmul M (P + Q) m = inductionTmul M P m + inductionTmul M Q m :=
  SatakeTheory.RankOne.scalarTmul_add (structureToDifferentialOperatorSheaf X) M P Q m

/-- Functions act on the left factor. -/
theorem smul_inductionTmul (r : Γ(X.left, U)) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    r • inductionTmul M P m = inductionTmul M (mulOn X U r * P) m :=
  SatakeTheory.RankOne.smul_scalarTmul (structureToDifferentialOperatorSheaf X) M r P m

/-- The pairing is balanced. -/
theorem inductionTmul_mul (r : Γ(X.left, U)) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionTmul M (P * mulOn X U r) m = inductionTmul M P (r • m) :=
  SatakeTheory.RankOne.scalarTmul_mul (structureToDifferentialOperatorSheaf X) M r P m

/-- Restriction of sections of `D_X ⊗ M`. -/
def resInduction (h : V ≤ U) : InductionSections M U →+ InductionSections M V :=
  SatakeTheory.RankOne.resPairs (structureToDifferentialOperatorSheaf X) M h

/-- Restriction of a pair. -/
theorem resInduction_tmul (h : V ≤ U) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    resInduction M h (inductionTmul M P m) =
      inductionTmul M (restrictOperators X h P) (M.res h m) :=
  SatakeTheory.RankOne.resPairs_tmul (structureToDifferentialOperatorSheaf X) M h P m

/-- Additive maps out of `D_X ⊗ M` over an open agree if they agree on pairs. -/
theorem induction_ext {G : Type*} [AddCommGroup G] {φ ψ : InductionSections M U →+ G}
    (h : ∀ P m, φ (inductionTmul M P m) = ψ (inductionTmul M P m)) : φ = ψ :=
  SatakeTheory.RankOne.scalarPairs_ext (structureToDifferentialOperatorSheaf X) M h

/-- The map from `D(U) ⊗ M(U)` to the sections of the induced module. -/
def inductionSection (U : X.left.Opens) :
    InductionSections M U →+ ((induceAction X).obj M).val.obj (op U) :=
  SatakeTheory.RankOne.pairsSection (structureToDifferentialOperatorSheaf X) M U

/-- The map to sections of the induced module is linear over the functions. -/
theorem inductionSection_smul (r : Γ(X.left, U)) (x : InductionSections M U) :
    inductionSection M U (r • x) =
      HSMul.hSMul (β := Γ((forgetAction X).obj ((induceAction X).obj M), U)) r
        (inductionSection M U x) :=
  SatakeTheory.RankOne.pairsSection_smul (structureToDifferentialOperatorSheaf X) M r x

/-- The map to sections of the induced module commutes with restriction. -/
theorem res_inductionSection (h : V ≤ U) (x : InductionSections M U) :
    ((forgetAction X).obj ((induceAction X).obj M)).res h (inductionSection M U x) =
      inductionSection M V (resInduction M h x) :=
  SatakeTheory.RankOne.res_pairsSection (structureToDifferentialOperatorSheaf X) M h x

variable [CharZero k] [Smooth X.hom] [M.IsQuasicoherent]

/-- On an affine open the sections of the induced module of a quasi-coherent module are
`D(U) ⊗ M(U)`. -/
theorem bijective_inductionSection (hU : IsAffineOpen U) :
    Function.Bijective (inductionSection M U) :=
  SatakeTheory.RankOne.bijective_pairsSection (structureToDifferentialOperatorSheaf X) M
    isQuasicoherentDModule_unit hU

/-- Induction of a quasi-coherent module is a quasi-coherent D-module. -/
theorem isQuasicoherentDModule_induceAction :
    isQuasicoherentDModule X ((induceAction X).obj M) :=
  SatakeTheory.RankOne.isQuasicoherent_scalarExtension (structureToDifferentialOperatorSheaf X) M
    isQuasicoherentDModule_unit

end ClassicalLanglands

end
