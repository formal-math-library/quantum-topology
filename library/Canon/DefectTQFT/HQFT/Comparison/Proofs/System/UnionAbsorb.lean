/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionTransfer

/-!
# Functionals that agree at admissible labels and states

The sum of a part with a functional sees the functional only at admissible labels and states.

## Main results

* `FieldTheoryResults.RimSystem.systemSumWith_congr`: only admissible labels and states matter.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W₁ : Type} [TopologicalSpace W₁] {B₁ : Set W₁} {T₁ : TetraSystem W₁ B₁} {G : Type w'}
  [Group G] {ρ₁ : PathDegree W₁ G} {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k) [Nonempty J] [Nonempty I₀]

variable (T₁ ρ₁) in
/-- Functionals with the same values at admissible labels and states have the same sum. -/
theorem systemSumWith_congr {Φ Ψ : (W₁ → J) → (W₁ → I₀) → k}
    (h : ∀ χ s, (∀ p ∈ T₁.edgeCentres, χ p ∈ col (colourDeg ρ₁ T₁ p)) →
      (∀ p ∈ T₁.faceCentres, s p ∈ stateSet T₁ st χ p) → Φ χ s = Ψ χ s) :
    systemSumWith ρ₁ T₁ gp gn col st d c Φ = systemSumWith ρ₁ T₁ gp gn col st d c Ψ := by
  unfold systemSumWith
  exact congrArg (_ * ·) (assignSum_congr fun χ hχ _ => congrArg (_ * ·)
    (assignSum_congr fun s hs _ => congrArg (· * _) (h χ s hχ hs)))

end FieldTheoryResults.RimSystem

end
