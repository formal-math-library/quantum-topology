/-
Weight systems: functions on chord diagrams that satisfy the four-term relations.
-/
import Canon.ChordDiagram.Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Weight systems

A weight system of order `n` is a function on the chord diagrams with `n` chords on one circle
that satisfies the four-term relations; it is unframed if it also vanishes on the diagrams with an
isolated chord (the one-term relations).

## Main definitions

* `ChordDiagram.weightSystem R n`: the module of weight systems of order `n` with values in `R`.
* `ChordDiagram.unframedWeightSystem R n`: the module of unframed weight systems of order `n`.
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- A function on the chord diagrams of order `n` on one circle, extended to the chord diagrams
of all orders by the value zero on the diagrams of the other orders. -/
def extendByZero (f : {D : OnCircles 1 // D.order = n} → R) (D : OnCircles 1) : R :=
  if h : D.order = n then f ⟨D, h⟩ else 0

/-- The weight systems of order `n` with values in the commutative ring `R`: the functions `f` on
the set of chord diagrams with `n` chords on one circle that satisfy the four-term relations. That
is, the linear extension of `f` to the free module on all chord diagrams, zero on the diagrams of
other orders, vanishes on the submodule `ChordDiagram.fourTerm R 1` spanned by the four-term
combinations; these are combinations of diagrams of one order, so this says that
`f D₁ - f D₂ + f D₃ - f D₄ = 0` for every four-term combination of diagrams of order `n`. They
form a submodule of the module of all functions.

See more: cdm-vassiliev-book p.97
See more: cdm-vassiliev-book p.98
See more: cdm-vassiliev-book p.100 -/
def weightSystem : Submodule R ({D : OnCircles 1 // D.order = n} → R) where
  carrier := {f | ∀ x ∈ fourTerm R 1, Finsupp.linearCombination R (extendByZero R n f) x = 0}
  zero_mem' := by
    intro x _
    have h : extendByZero R n (0 : {D : OnCircles 1 // D.order = n} → R) = 0 := by
      funext D
      simp [extendByZero]
    rw [h]
    simp
  add_mem' := by
    intro f g hf hg x hx
    have h : extendByZero R n (f + g) = extendByZero R n f + extendByZero R n g := by
      funext D
      by_cases hD : D.order = n <;> simp [extendByZero, hD]
    rw [h]
    have h2 : Finsupp.linearCombination R (extendByZero R n f + extendByZero R n g) x
        = Finsupp.linearCombination R (extendByZero R n f) x
          + Finsupp.linearCombination R (extendByZero R n g) x := by
      simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add]
      exact Finsupp.sum_add
    rw [h2, hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    have h : extendByZero R n (c • f) = c • extendByZero R n f := by
      funext D
      by_cases hD : D.order = n <;> simp [extendByZero, hD]
    rw [h]
    have h2 : Finsupp.linearCombination R (c • extendByZero R n f) x
        = c • Finsupp.linearCombination R (extendByZero R n f) x := by
      simp only [Finsupp.linearCombination_apply, Pi.smul_apply, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun D _ => ?_
      simp only [smul_eq_mul]
      ring
    rw [h2, hf x hx, smul_zero]

/-- The unframed weight systems of order `n` with values in the commutative ring `R`: the weight
systems of order `n` (`ChordDiagram.weightSystem`) that satisfy the one-term relations, that is,
that vanish on every chord diagram with an isolated chord. They form a submodule of the module of
all functions on the chord diagrams of order `n` on one circle.

See more: cdm-vassiliev-book p.99
See more: cdm-vassiliev-book p.100
See more: bar-natan-vassiliev-invariants p.4 -/
def unframedWeightSystem : Submodule R ({D : OnCircles 1 // D.order = n} → R) where
  carrier := {f | f ∈ weightSystem R n ∧ ∀ D, D.1.HasIsolatedChord → f D = 0}
  zero_mem' := ⟨(weightSystem R n).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨(weightSystem R n).add_mem hf hg, fun D hD => ?_⟩
    simp only [Pi.add_apply, hf' D hD, hg' D hD, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨(weightSystem R n).smul_mem c hf, fun D hD => ?_⟩
    simp only [Pi.smul_apply, hf' D hD, smul_zero]

end ChordDiagram
