/-
The braid invariant of an enhanced Yang–Baxter operator by iterated partial traces.
-/
import Canon.Lemmas.YangBaxter.PartialTrace
import Canon.YangBaxter.Invariant
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# The braid invariant by iterated partial traces

The number attached to a braid on `n` strands is defined in the source by the traces over the last,
the last but one, …, and the first tensor factor, taken one after the other.

## Main definitions

* `Checks.YangBaxter.iteratedTrace`: the traces over the last, the last but one, … factor.

## Main results

* `Checks.YangBaxter.splitLast_tprod`: the factor that is split off is the last one.
* `Checks.YangBaxter.iteratedTrace_eq_trace`: the iterated partial trace is the trace.
* `Checks.YangBaxter.invariant_eq_iteratedTrace`: the invariant by iterated partial traces, for
  every number of strands.
-/

open TensorProduct YangBaxter

noncomputable section

namespace Checks.YangBaxter

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The tensor power `V^{⊗ (n + 1)}` with its last factor split off. -/
def splitLast (n : ℕ) : (⨂[k]^n V) ⊗[k] V ≃ₗ[k] ⨂[k]^(n + 1) V :=
  (TensorProduct.congr (LinearEquiv.refl k _)
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 ↦ V) 0).symm) ≪≫ₗ TensorPower.mulEquiv

/-- The tensors `v₀ ⊗ ⋯ ⊗ vₙ₋₁` and `v` are joined to `v₀ ⊗ ⋯ ⊗ vₙ₋₁ ⊗ v`. -/
theorem splitLast_tprod (n : ℕ) (v : Fin n → V) (x : V) :
    splitLast k V n (PiTensorProduct.tprod k v ⊗ₜ x) =
      PiTensorProduct.tprod k (Fin.snoc v x : Fin (n + 1) → V) := by
  rw [splitLast, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  refine (TensorPower.tprod_mul_tprod k v fun _ : Fin 1 ↦ x).trans (congrArg _ ?_)
  exact Fin.append_right_eq_snoc v fun _ : Fin 1 ↦ x

variable [FiniteDimensional k V]

/-- The iterated partial trace `Tr₁ (Tr₂ (⋯ Trₙ (X) ⋯))` of an endomorphism of `V^{⊗ n}`: the
partial trace over the last factor, then over the last but one, and so on. -/
def iteratedTrace : (n : ℕ) → Module.End k (⨂[k]^n V) →ₗ[k] k
  | 0 => LinearMap.trace k _
  | n + 1 => iteratedTrace n ∘ₗ partialTraceRight k (⨂[k]^n V) V ∘ₗ
      (splitLast k V n).symm.conj.toLinearMap

/-- The iterated partial trace is the trace on the whole tensor power. -/
theorem iteratedTrace_eq_trace (n : ℕ) (X : Module.End k (⨂[k]^n V)) :
    iteratedTrace k V n X = LinearMap.trace k _ X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show iteratedTrace k V n (partialTraceRight k (⨂[k]^n V) V ((splitLast k V n).symm.conj X)) = _
    rw [ih, trace_partialTraceRight, LinearMap.trace_conj']

/-- The number attached to a braid `β` on `n` strands is
`a^{-w(β)} b^{-n} Tr₁ (Tr₂ (⋯ Trₙ (Φ(β) μ^{⊗ n}) ⋯))`, with the traces over the last, the last but
one, …, and the first tensor factor. -/
theorem invariant_eq_iteratedTrace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : EnhancedYangBaxterOperator V) {n : ℕ} (β : Braid.BraidGroup n) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
        (E.b : ℂ) ^ (-(n : ℤ)) *
        iteratedTrace ℂ V n ((E.braidRep n β).val ∘ₗ
          PiTensorProduct.map fun _ : Fin n ↦ E.μ.toLinearMap) := by
  rw [iteratedTrace_eq_trace]
  rfl

end Checks.YangBaxter
