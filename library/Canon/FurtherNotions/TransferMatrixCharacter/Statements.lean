import Canon.FurtherNotions.TransferMatrixCharacter
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumInvariant.WeightForm
import Mathlib.GroupTheory.OrderOfElement

/-!
# The two forms of the q-character

The q-character defined by the trace of the Cartan part of the universal R-matrix is the sum of the
monomials of the ℓ-weights, counted with the dimensions of the ℓ-weight spaces.
-/

open QuantumGroup QuantumGroup.QuantumAffine

noncomputable section

namespace FurtherNotions.TransferMatrixCharacter

/-- **The q-character by transfer matrices counts ℓ-weights.**  Let `C` be the Cartan datum of a
simple Lie algebra and `q` no root of unity.  The matrices `C(q^n)` and `B(q^n)` are invertible for
`n > 0`, and so are the series `Y_{i,a}` over `H`.  For every finite-dimensional type 1 module `V`
over the quantum affine algebra

`χ_q(V) = ∑_m dim V_m ∏ Y_{i,a}^{m(i,a)}`,

where `V_m` is the joint generalised eigenspace of the modes of the `φ^±_i(u)` for the monomial `m`.
Equivalently, `χ_q(V)` is the image of the element `∑_m dim V_m · m` of `ℤ[Y_{i,a}^{±1}]` under the
ring homomorphism that sends each variable to the series `Y_{i,a}`, which exists.

Catalogue: qt-thm-w-std-bridge2-1-6-q-character

See more: frenkel-reshetikhin-q-characters-representations p.11
See more: frenkel-reshetikhin-q-characters-representations p.12
Convention: the `h_{i,n}` under the trace are the source's, for which `φ_i^± = k_i^{±1} exp (±(q - q⁻¹) ∑ h_{i,±n} u^{±n})`; with `q_i - q_i⁻¹` in place of `q - q⁻¹` the formula is false if some `d_i ≠ 1`. The short roots have square length 2, as in the source. -/
theorem traceCharacter_eq_sum_lWeightSpace {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    (∀ n : ℕ, 0 < n → IsUnit (quantumCartanMatrix C (q ^ n)) ∧
      IsUnit (symmetrizedQuantumCartanMatrix C (q ^ n))) ∧
    (∃ Y : I × ℂˣ → (PowerSeries (CartanHalf I))ˣ,
      (∀ i a, (Y (i, a) : PowerSeries (CartanHalf I)) = yVariable C q i a) ∧
      ∀ V : TypeOneModule C q, traceCharacter C q V =
        ∑ᶠ m : I × ℂˣ →₀ ℤ, Module.finrank ℂ (lWeightSpace C q V m) •
          ((m.prod fun x e => Y x ^ e : (PowerSeries (CartanHalf I))ˣ) :
            PowerSeries (CartanHalf I))) ∧
    (∃ Φ : QCharacterRing I →+* PowerSeries (CartanHalf I),
      ∀ i a, Φ (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) = yVariable C q i a) ∧
    ∀ Φ : QCharacterRing I →+* PowerSeries (CartanHalf I),
      (∀ i a, Φ (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) = yVariable C q i a) →
        ∀ V : TypeOneModule C q, traceCharacter C q V = Φ (qCharacter C q V) :=
  sorry

end FurtherNotions.TransferMatrixCharacter
