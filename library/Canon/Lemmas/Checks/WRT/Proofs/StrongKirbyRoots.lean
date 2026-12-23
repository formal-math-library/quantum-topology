/-
The traditional roots of unity of the invariant of a simple Lie algebra.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelRootStrong
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevelConjugate

/-!
# The traditional roots of unity are strong Kirby levels

The invariant of Witten, Reshetikhin and Turaev of a simple Lie algebra was first defined at the
roots of unity of order `2 d D k`, where `D` is the determinant of the Cartan matrix, `d` the
lacing number and `k` is larger than the dual Coxeter number.  The set `Z'_𝔤`
(`WRT.Lie.IsStrongKirbyLevel`) contains all of them, also those with `k` equal to the dual Coxeter
number.

## Main results

* `Checks.StrongKirby.isStrongKirbyLevel_of_orderOf_eq`
-/

noncomputable section

open QuantumGroup WRT.Lie

namespace Checks.StrongKirby

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The traditional roots of unity are strong Kirby levels.**  A root of unity of order
`2 d D k`, where `k` is at least the dual Coxeter number, lies in `Z'_𝔤`. -/
theorem isStrongKirbyLevel_of_orderOf_eq (hC : C.IsSimple) {k : ℕ}
    (hk : C.dualCoxeterNumber ≤ k) {ζ : ℂ}
    (h : (orderOf ζ : ℤ) = 2 * C.rootLengthRatio * C.index * k) :
    IsStrongKirbyLevel C ζ := by
  have hn : orderOf ζ ≠ 0 := by
    have h1 : 0 < (C.rootLengthRatio : ℤ) := Int.natCast_pos.2 hC.2.1.rootLengthRatio_pos
    have h2 := C.index_pos hC.1
    have h3 : 0 < (k : ℤ) := Int.natCast_pos.2 ((Nat.succ_pos _).trans_le hk)
    have : 0 < (orderOf ζ : ℤ) := by rw [h]; positivity
    omega
  refine IsStrongKirbyLevel.of_isPrimitiveRoot hn ?_ (IsPrimitiveRoot.orderOf ζ)
    (Export.isStrongKirbyLevel_exp hC (dvd_mul_right _ k) (Nat.mul_le_mul_left _ hk))
  convert Complex.isPrimitiveRoot_exp (orderOf ζ) hn using 2
  have hc : (orderOf ζ : ℂ) = 2 * C.rootLengthRatio * C.index * k := by exact_mod_cast h
  have h0 : (orderOf ζ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hc] at h0 ⊢
  push_cast
  have h1 : (C.rootLengthRatio : ℂ) ≠ 0 := by rintro h; simp [h] at h0
  have h2 : (C.index : ℂ) ≠ 0 := by rintro h; simp [h] at h0
  have h3 : (k : ℂ) ≠ 0 := by rintro h; simp [h] at h0
  field_simp

end Checks.StrongKirby

end
