import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Division
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Transfer

/-!
# Classes of even degree have halves

Over the complex numbers a class of even degree has a half, because the classes of degree zero are
divisible.  A half over an extension of the constants gives one over the constants themselves, so
classes of even degree have halves over every algebraically closed field of characteristic zero.

## Main results

* `CurveField.Descent.nonempty_halves_of_extendClass`: halves descend.
* `CurveField.exists_two_nsmul_eq`: classes of even degree have halves.
-/

open AlgebraicSet Module

namespace CurveField

namespace Descent

variable {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K] [Algebra k₀ K₀]
  [Algebra k₀ k] [Algebra k K] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k K]
  [IsScalarTower k₀ K₀ K] [IsAlgClosed k₀] [IsAlgClosed k] [IsCurveField k₀ K₀] [IsCurveField k K]
  [CharZero k₀] [CharZero k]

/-- A class of even degree has a half if it has one over an extension of the constants. -/
theorem nonempty_halves_of_extendClass (h : IsConstantExtension k₀ K₀ k K)
    {G : Place k₀ K₀ →₀ ℤ} {d : ℤ} (hG : degree G = 2 * d)
    (hK : (halves (extendClass h (G : DivisorClass k₀ K₀))).Nonempty) :
    (halves (G : DivisorClass k₀ K₀)).Nonempty := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k₀) (K := K₀)
  obtain ⟨O, -⟩ := exists_notMem_ring (K := K₀) ht
  -- twice a class raises `d` to at least the genus
  obtain ⟨j, hj⟩ : ∃ j : ℤ, d + j = genus k₀ K₀ := ⟨genus k₀ K₀ - d, by ring⟩
  set S : Place k₀ K₀ →₀ ℤ := Finsupp.single O j
  have hG' : degree (G + 2 • S) = 2 * (genus k₀ K₀ : ℤ) := by
    rw [← hj, ← sub_neg_eq_add, degree_sub, hG, two_nsmul, neg_add, ← Finsupp.single_neg,
      ← Finsupp.single_add, show degree (Finsupp.single O (-j + -j)) = -j + -j from
        Finsupp.sum_single_index rfl]
    ring
  obtain ⟨c, hc⟩ := hK
  obtain ⟨e, -⟩ := exists_family_descends h hG' le_rfl (n := 1)
    ⟨fun _ => ⟨c + extendClass h S, by
      rw [mem_halves, nsmul_add, hc, QuotientAddGroup.mk_add, map_add, QuotientAddGroup.mk_nsmul,
        map_nsmul]⟩, Function.injective_of_subsingleton _⟩
  refine ⟨(e 0).1 - S, ?_⟩
  rw [mem_halves, nsmul_sub, (e 0).2, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul,
    add_sub_cancel_right]

end Descent

open Descent

/-- **A class of even degree has a half.** -/
theorem exists_two_nsmul_eq {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [IsCurveField k K] {D : Place k K →₀ ℤ} {d : ℤ} (hD : degree D = 2 * d) :
    ∃ c : DivisorClass k K, 2 • c = D := by
  obtain ⟨k₀, K₀, _, _, h, G, ⟨φ⟩, rfl⟩ := exists_extendDivisor_eq D
  rw [degree_extendDivisor] at hD
  let := φ.toAlgebra
  obtain ⟨K', _, _, _, _, _, _, h'⟩ := exists_constantExtension k₀ K₀ ℂ
  have := h'.isCurveField
  obtain ⟨c, hc⟩ := nonempty_halves_of_extendClass h' hD
    (Complex.exists_nsmul_eq two_ne_zero (D := extendDivisor h' G) (d := d)
      (by rw [degree_extendDivisor, hD]; rfl))
  exact ⟨extendClass h c, by rw [← map_nsmul, hc, extendClass_mk]⟩

end CurveField
