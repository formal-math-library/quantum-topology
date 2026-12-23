/-
The root pairing of type `B₂` over the rationals and the Cartan datum of type `B₂`.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.AffineWeylRankTwo
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The root pairing of type `B₂` and its Cartan datum

The root pairing `RationalRootPairing.b2` with the base `b2Base` has the Cartan matrix of the
Cartan datum `CartanDatum.typeB2`, whose first simple root is the short one.

* `ComplementaryLemmas.equivB2`: the simple roots of `b2Base`, the short one first.
* `ComplementaryLemmas.cartanMatrix_b2Base`: their Cartan matrix.
* `ComplementaryLemmas.coordB2`: the coordinates of the positive roots.
-/

noncomputable section

namespace ComplementaryLemmas

open RationalRootPairing QuantumGroup AffineWeylRankTwo
open scoped Matrix

/-- The pairings `⟨α, β^∨⟩` of the roots of `b2`. -/
def pairB2 (i j : Fin 8) : ℤ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2], ![-1, 0], ![0, -1], ![-1, -1], ![-1, -2]] i ⬝ᵥ
    (![![2, -1], ![-2, 2], ![2, 0], ![0, 1], ![-2, 1], ![2, -2], ![-2, 0], ![0, -1]] :
      Fin 8 → Fin 2 → ℤ) j

/-- The pairings of `b2` are the integers `pairB2`. -/
theorem b2_pairing_eq_pairB2 (i j : Fin 8) : b2.pairing i j = pairB2 i j := by
  have h : b2.pairing i j = b2.root i ⬝ᵥ b2.coroot j := rfl
  rw [h, pairB2, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  rfl

instance : b2.IsCrystallographic := ⟨fun i j => ⟨_, (b2_pairing_eq_pairB2 i j).symm⟩⟩

/-- The simple roots of `b2Base`, the short one first. -/
def equivB2 : b2Base.support ≃ Fin 2 where
  toFun x := if x.1 = 1 then 0 else 1
  invFun i := ⟨![1, 0] i, by fin_cases i <;> decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have : x = 0 ∨ x = 1 := by simpa [b2Base] using hx
    rcases this with rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The Cartan matrix of `b2Base` is the one of `typeB2`. -/
theorem cartanMatrix_b2Base (i j : Fin 2) :
    b2Base.cartanMatrix (equivB2.symm j) (equivB2.symm i) = CartanDatum.typeB2.cartan i j := by
  have h := b2.algebraMap_pairingIn ℤ (equivB2.symm j : Fin 8) (equivB2.symm i)
  rw [b2_pairing_eq_pairB2, algebraMap_int_eq, eq_intCast] at h
  refine (Int.cast_injective h).trans ?_
  fin_cases i <;> fin_cases j <;> decide

/-- A positive root of `b2Base` is `0`, `1`, `2` or `3`. -/
theorem eq_of_isPos_b2Base {j : Fin 8} (hj : b2Base.IsPos j) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rw [RootPairing.Base.isPos_iff, b2_height] at hj
  revert j
  decide

/-- The coordinates of the roots of `b2` in the simple roots, the short one first (`0` on the
negative roots). -/
def coordB2 : Fin 8 → Fin 2 → ℕ :=
  ![![0, 1], ![1, 0], ![1, 1], ![2, 1], 0, 0, 0, 0]

/-- The positive roots of `b2Base` in the coordinates `coordB2`. -/
theorem b2_root_eq_sum {j : Fin 8} (hj : b2Base.IsPos j) :
    b2.root j = ∑ i, coordB2 j i • b2.root (equivB2.symm i) := by
  have h0 : ((equivB2.symm 0 : b2Base.support) : Fin 8) = 1 := rfl
  have h1 : ((equivB2.symm 1 : b2Base.support) : Fin 8) = 0 := rfl
  ext l
  rw [Fin.sum_univ_two, h0, h1]
  rcases eq_of_isPos_b2Base hj with rfl | rfl | rfl | rfl <;> fin_cases l <;>
    simp [coordB2, b2_root]

end ComplementaryLemmas
