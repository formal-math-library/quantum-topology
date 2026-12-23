/-
The core axioms and the twist forms of the core subalgebra of `U_√h`.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Ribbon
import Canon.Bridge.Proofs.QuantumGroup.Formal.TwistForm
import Canon.QuantumGroup.UhHopf

/-!
# The core axioms and the twist forms of `X_h`

The subalgebra `X_h` of `U_√h` is a core subalgebra for the coproduct, the antipode, the R-matrix
`D Θ⁻¹` and the balanced element `K_(-2ρ)`.  It has one twist form of each sign, the same for
every presentation of the clasp element, with the twist values of the other part of the library.

## Main statements

* `Bridge.UhFormal.coreSubmodule_word_eq`: `X_h` does not depend on the word.
* `Bridge.UhFormal.isCoreSubalgebra`: `X_h` is a core subalgebra.
* `Bridge.UhFormal.exists_twistForms`: the twist forms.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)
include h

/-- The submodule `X_h` does not depend on the word. -/
theorem coreSubmodule_word_eq {w' : List I} (h' : IsStandardData C.toOther (scaling k C) w') :
    UhSqrt.coreSubmodule k C w' = UhSqrt.coreSubmodule k C w := by
  rw [coreSubmodule_eq h, coreSubmodule_eq h', coreSubalgebra_eq h h']

/-- `X_h` is a core subalgebra of `U_√h`. -/
theorem isCoreSubalgebra (hC : C.IsFiniteType) :
    Hadic.IsCoreSubalgebra k (QuantumGroup.UhB.comul k C (UhSqrt.parameter k))
      (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
      (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)
      (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C)
      (coreSubalgebra h) where
  isTopologicallyFree := isTopologicallyFree_coreSubalgebra h
  comul_mem _ hx := comul_mem_range h hx
  antipode_mem _ hx := antipode_mem h hx
  exists_antipode_eq _ hx := exists_antipode_eq h hx
  adjoint_mem a _ hx := adjoint_mem h a hx
  rMatrix_mem := mem_closure_of_balancedSpan h (by
    rw [square_rMatrixOp hC h]
    exact h.rootRMatrix_mem_balancedSpan fun _ hx _ hy => h.coreTensorPower_mul_mem hx hy)
  balanced_mem := fun _ => ⟨_, rootK_mem h (-C.twoRho), 0, by rw [sub_self, smul_zero]⟩
  exists_presentation := ⟨_, _, _, isClaspPresentation h hC⟩

/-- `X_h` has one twist form of each sign, the same for all presentations of the clasp element,
with the twist values of the other part of the library at the rescaled monomials. -/
theorem exists_twistForms (hC : C.IsFiniteType) :
    ∃ Tp Tm : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧,
      (∀ {ι : Type} (c' c'' : ι → coreSubalgebra h),
        Hadic.IsClaspPresentation k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
            (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) (coreSubalgebra h) c' c'' →
          ∀ T : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧,
            (Hadic.IsTwistForm k (isCoreSubalgebra h hC) c' c'' 1 T ↔ T = Tp) ∧
              (Hadic.IsTwistForm k (isCoreSubalgebra h hC) c' c'' (-1) T ↔ T = Tm)) ∧
      ∀ ε J, IsTwistFormValue C.toOther (scaling k C) w ε
        (coreTensorBasis C.toOther (scaling k C) w h fun _ => J)
        ((if ε = 1 then Tp else Tm) (coreElt h J)) := by
  refine exists_twistForms_isTwistFormValue h (isCoreSubalgebra h hC)
    (isClaspPresentation h hC) fun ε => ⟨ribbonUnit h, isRibbonSum_ribbonUnit h, ?_⟩
  rw [single_twistElement h hC]
  split_ifs
  · rfl
  · exact ⟨Units.inv_mul _, Units.mul_inv _⟩

end Bridge.UhFormal
