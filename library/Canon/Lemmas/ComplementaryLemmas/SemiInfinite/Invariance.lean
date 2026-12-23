import Canon.Lemmas.ComplementaryLemmas.SemiInfinite.AnyCodimension
import Canon.Lemmas.LinearAlgebra.CapelliTrace

/-!
# Volume forms on the steps of a chain of Lie algebras

An endomorphism acts on volume forms by its trace. So a subalgebra kills the volume forms on the
quotient of a larger one if its elements act on the quotient with trace zero: this is the standing
assumption of semi-infinite cohomology.

## Main results

* `ComplementaryLemmas.SemiInfinite.sum_update_volume`: the action on volume forms.
* `ComplementaryLemmas.SemiInfinite.volume_invariant`: the invariance.
-/

universe u v

namespace ComplementaryLemmas.SemiInfinite

/-- An endomorphism acts on volume forms by its trace. -/
theorem sum_update_volume {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]
    [FiniteDimensional k Q] {d : ℕ} (hd : Module.finrank k Q = d) (v : Q [⋀^Fin d]→ₗ[k] k)
    (f : Module.End k Q) (q : Fin d → Q) :
    ∑ i, v (Function.update q i (f (q i))) = LinearMap.trace k Q f * v q := by
  let b := Module.finBasisOfFinrankEq k Q hd
  rw [v.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_det_update_eq_trace_mul_det]
  ring

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] {𝔞 𝔟 : LieSubalgebra k L}
  (hle : 𝔞 ≤ 𝔟) [FiniteDimensional k (StepQuotient 𝔞 𝔟)] {d : ℕ}

/-- **Invariant volume forms**: the smaller algebra kills them if it acts on the quotient with trace
zero. -/
theorem volume_invariant (hd : Module.finrank k (StepQuotient 𝔞 𝔟) = d)
    (v : StepQuotient 𝔞 𝔟 [⋀^Fin d]→ₗ[k] k) {x : 𝔞} {f : Module.End k (StepQuotient 𝔞 𝔟)}
    (hf : ∀ b : 𝔟, f (stepProj 𝔞 𝔟 b) = stepProj 𝔞 𝔟 ⁅LieSubalgebra.inclusion hle x, b⁆)
    (h0 : LinearMap.trace k _ f = 0) (b : Fin d → 𝔟) :
    ∑ i, v (stepProj 𝔞 𝔟 ∘ Function.update b i ⁅LieSubalgebra.inclusion hle x, b i⁆) = 0 := by
  simp only [Function.comp_update, ← hf]
  exact (sum_update_volume hd v f (stepProj 𝔞 𝔟 ∘ b)).trans (by rw [h0, zero_mul])

end ComplementaryLemmas.SemiInfinite
