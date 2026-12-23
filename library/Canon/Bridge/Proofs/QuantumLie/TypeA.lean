/-
The simple datum of type `A` and the roots of its levels in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.RootSystem.RootLengthRatio
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.SUn

/-!
# Type `A` in the two parts of the library

A simple datum with the Cartan matrix of type `A_m` has all symmetrisers one, so it is the datum
`typeA m`, whose copy is the one of the other part of the library; the root of unity of the level `k` is the
same number.

## Main statements

* `QuantumGroup.CartanDatum.IsSimple.eq_typeA`
* `QuantumGroup.CartanDatum.exp_level_typeA`
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

/-- A simple datum with the Cartan matrix of type `A` is the datum of type `A`. -/
theorem IsSimple.eq_typeA {m : ℕ} {C : CartanDatum (Fin m)} (hC : C.IsSimple)
    (h : C.cartan = CartanMatrix.A m) : C = typeA m := by
  obtain ⟨i₀, hi₀⟩ := hC.2.2
  have step : ∀ i j : Fin m, (i : ℕ) + 1 = j → C.d i = C.d j := fun i j hij => by
    have := C.symm i j
    rw [h] at this
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff] at this
    split_ifs at this <;> omega
  have hzero : ∀ i : Fin m, C.d i = C.d ⟨0, i.pos⟩ := fun i => by
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => rfl
    | succ k ih => exact (step ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih _)
  have hd : ∀ i, C.d i = 1 := fun i => by rw [hzero i, ← hi₀, hzero i₀]
  obtain ⟨a, d, _, _, _, _⟩ := C
  obtain rfl : a = CartanMatrix.A m := h
  obtain rfl : d = fun _ => 1 := funext hd
  rfl

/-- The datum of type `A` of the other part of the library is the copy of that of this one. -/
theorem toOther_typeA (m : ℕ) : (typeA m).toOther = Canon.CartanDatum.typeA m :=
  rfl

/-- The root of unity of the level `k` of `SU(m + 1)` in the two parts of the library. -/
theorem exp_level_typeA {m : ℕ} [NeZero m] (hC : (typeA m).IsSimple) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (2 * (typeA m).rootLengthRatio * (typeA m).index *
        (k + (typeA m).dualCoxeterNumber))) =
      (Canon.CartanDatum.suLevelRoot (m + 1) k : ℂ) := by
  have hindex := (typeA m).natCast_connectionIndex_toOther hC.1
  rw [toOther_typeA] at hindex
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  rw [rootLengthRatio_of_cartan_eq_A (C := typeA (m' + 1)) rfl, typeA_dualCoxeterNumber, ← hindex,
    ← Canon.CartanDatum.shiftedLevelRoot_typeA, Canon.CartanDatum.shiftedLevelRoot,
    Units.val_mk0, Canon.CartanDatum.shiftedLevel_typeA]
  congr 1
  push_cast
  rw [show (2 : ℂ) * 1 * ((Canon.CartanDatum.typeA (m' + 1)).connectionIndex : ℂ) *
      (k + ((m' : ℂ) + 1 + 1)) = 2 * (((k : ℂ) + ((m' : ℂ) + 1 + 1)) *
      (Canon.CartanDatum.typeA (m' + 1)).connectionIndex) by ring, mul_assoc (2 : ℂ),
    mul_div_mul_left _ _ two_ne_zero]

end CartanDatum

end QuantumGroup
