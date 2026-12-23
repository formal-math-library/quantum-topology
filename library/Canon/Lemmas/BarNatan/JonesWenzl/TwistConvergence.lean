/-
Turnbacks on the complexes of the powers of the full twist are homologically small.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.TwistModel

/-!
# Turnbacks on full twists

A cap passes through a full twist and pushes its complex down, so a turnback put on top of a high
power of the full twist is contractible in all degrees above a low one.

## Main results

* `BarNatan.isContractibleOn_stackTop_fullTwist`: the bound.
-/

open CategoryTheory

namespace BarNatan

open TwistedSum

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {n : ℕ}

/-- A turnback on the complex of the `k`-th power of the full twist is contractible in the degrees
above `-2 k (n - 1)`. -/
theorem isContractibleOn_stackTop_fullTwist (k : ℕ) (Y : ShiftedDotted R (n + n))
    (hY : HasTurnback Y.smoothing.toDiagram) {U : Set ℤ}
    (hU : ∀ p ∈ U, -((k * (2 * n - 2) : ℕ) : ℤ) < p) :
    (((stackTop n Y).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (twistComplex R n k)).IsContractibleOn U := by
  have h := CrossingFamily.hasDepth_of_caps (upFamily R n) (Or.inl rfl)
    (W := fullTwistWord n k) (A := ((k * (2 * n - 2) : ℕ) : ℤ))
    (B := ((k * (2 * n) : ℕ) : ℤ) - ((n - 2 : ℕ) : ℤ))
    fun i hi => upFamily_capMoves.hasModel_cap_fullTwist (Or.inl rfl) (by norm_num) k
      (fullTwistWord n k) (map_val_fullTwistWord n k) i hi
  obtain ⟨M, ⟨e⟩, -, hM⟩ := h 0 Y hY
  obtain ⟨η⟩ := nonempty_stackComplex_oneSummand_top (Or.inl rfl) Y
    ((upFamily R n).word (Or.inl rfl) (fullTwistWord n k)) (boundedAbove_oneSummand 0 Y)
    ((upFamily R n).boundedAbove_word _ _)
  have hM0 : M.IsContractibleOn U := .of_isZero fun p hp =>
    haveI : IsEmpty (M.X p).ι := ⟨fun y => by
      have h₁ := (hM p y).1.1
      have := hU p hp
      omega⟩
    isZero_mat_of_isEmpty _
  rw [twistComplex_natCast, ← upFamily_word]
  exact hM0.of_homotopyEquiv (e.symm.trans (HomotopyEquiv.ofIso η))

end BarNatan
