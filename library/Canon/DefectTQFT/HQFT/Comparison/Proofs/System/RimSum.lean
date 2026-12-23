/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum

/-!
# The state sum of a glued system with a functional of the values on the rim

The free faces of a glued system lie on a set `B`.  A functional that sees only the labels and
states at the middles in `B` is put under the state sum.  The indicator of given values there
gives the sum with frozen free faces.

## Main definitions

* `FieldTheoryResults.RimSystem.systemSumWith`: the state sum with a functional.
* `FieldTheoryResults.RimSystem.IsRimFunctional`: a functional sees only the values on a set.
* `FieldTheoryResults.RimSystem.frozenAt`: the indicator of given values at given points.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT StateSum

section Functionals

variable {W J I₀ k : Type*}

/-- A functional of labels and states sees only their values on `B`. -/
def IsRimFunctional (B : Set W) (Φ : (W → J) → (W → I₀) → k) : Prop :=
  ∀ ⦃χ χ' s s'⦄, EqOn χ χ' B → EqOn s s' B → Φ χ s = Φ χ' s'

/-- The indicator of the labels `χ₀` at the points of `E` and the states `s₀` at those of `F`. -/
def frozenAt [Zero k] [One k] (E F : Finset W) (χ₀ : W → J) (s₀ : W → I₀) (χ : W → J)
    (s : W → I₀) : k :=
  if (∀ x ∈ E, χ x = χ₀ x) ∧ ∀ x ∈ F, s x = s₀ x then 1 else 0

end Functionals

variable {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'} [Group G]
  (ρ : PathDegree W G) (T : TetraSystem W B) {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (c : k) [Nonempty J] [Nonempty I₀]

/-- **The state sum of a glued system with a functional of the labels and states**. -/
def systemSumWith (Φ : (W → J) → (W → I₀) → k) : k :=
  c⁻¹ ^ T.vertexPoints.card *
    assignSum (fun p => col (colourDeg ρ T p)) T.edgeCentres (fun _ => Classical.arbitrary J)
      fun χ => (∏ p ∈ T.edgeCentres, d (χ p)) *
        assignSum (stateSet T st χ) T.faceCentres (fun _ => Classical.arbitrary I₀) fun s =>
          Φ χ s * ∏ t, cellWeight T gp gn t χ s

end FieldTheoryResults.RimSystem

end
