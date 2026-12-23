import Canon.Lemmas.ClassicalLanglands.DModule.Connection
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Connection
import Canon.Lemmas.RingTheory.KrullDimensionMinimal

/-!
# Integrable connections are holonomic

The sections of an integrable connection on an affine open are finite over the functions, so its
characteristic variety lies in the zero section and has no more than the dimension of the base.

## Main results

* `ClassicalLanglands.IsIntegrableConnection.isHolonomicDModule`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- An integrable connection is coherent. -/
theorem IsIntegrableConnection.isCoherentDModule (hM : IsIntegrableConnection M) :
    IsCoherentDModule M :=
  isCoherentDModule_iff_forall_finite.2 ⟨hM.isQuasicoherentDModule, fun U hU => by
    obtain ⟨s, hs⟩ := (Scheme.Modules.IsVectorBundle.moduleFinite hM hU).fg_top
    have key : ∀ x ∈ Submodule.span Γ(X.left, U) (s : Set Γ((forgetAction X).obj M, U)),
        (show sectionsModule X M U from x) ∈ Submodule.span (differentialOperatorsOn X U)
          (show Set (sectionsModule X M U) from
            ((s : Finset Γ((forgetAction X).obj M, U)) : Set Γ((forgetAction X).obj M, U))) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx => exact Submodule.smul_mem _ (mulOn X U a) hx
    exact ⟨⟨s, eq_top_iff.2 fun m _ => key m (hs ▸ Submodule.mem_top)⟩⟩⟩

/-- **Integrable connections are holonomic.** -/
theorem IsIntegrableConnection.isHolonomicDModule (hM : IsIntegrableConnection M) :
    IsHolonomicDModule M := by
  refine isHolonomicDModule_iff.2 ⟨hM.isCoherentDModule, fun U m c => ?_⟩
  have : Algebra.Smooth k Γ(X.left, U.1) := smooth_sections (k := k) U.2
  have hfin : Module.Finite Γ(X.left, U.1) Γ((forgetAction X).obj M, U.1) :=
    Scheme.Modules.IsVectorBundle.moduleFinite hM U.2
  let : Module Γ(X.left, U.1) (dSections M U.1) :=
    inferInstanceAs (Module Γ(X.left, U.1) Γ((forgetAction X).obj M, U.1))
  have : Module.Finite Γ(X.left, U.1) (dSections M U.1) := hfin
  refine (differentialFrameOn X U.2 c).hasCharDimLE_of_finite (fun a x => ?_)
    (ringKrullDim_le_of_forall_minimalPrimes fun q hq =>
      (c.ringKrullDim_quotient_minimalPrime hq).le)
  exact congrArg (fun P : differentialOperatorsOn X U.1 => P • x)
    (coe_differentialFrameOn_coeff X U.2 c a).symm

end ClassicalLanglands
