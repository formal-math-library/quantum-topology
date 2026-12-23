/-
Parts of the line with two marked points as basic neighbourhoods.
-/
import Canon.Lemmas.Checks.PointedMorita.LineRows
import Canon.Lemmas.Topology.StratifiedIntervals

/-!
# Parts of the line with two marked points

The line is stratified by the marked points `0` and `1`. The interval of a step that crosses at most
one of them is a basic neighbourhood: of the marked point if the step crosses one, and of an
unmarked point otherwise.

## Main definitions

* `FactorizationHomology.pairStrata`: the strata of the line with the marked points `0` and `1`.

## Main results

* `FactorizationHomology.LineRow.IsPart.exists_isStratifiedBasicNbhd_pair`
-/

open TopologicalSpace Topology

namespace FactorizationHomology

/-- The strata of the line with the marked points `0` and `1`: `0` at these points, `1`
elsewhere. -/
noncomputable def pairStrata (x : ℝ) : ℕ := if x = 0 ∨ x = 1 then 0 else 1

/-- The interval of a step that crosses at most one marked point is a basic neighbourhood: of the
marked point if the step crosses one, and of an unmarked point otherwise. -/
theorem LineRow.IsPart.exists_isStratifiedBasicNbhd_pair {i j : Fin 3} {U : Opens ℝ}
    (h : LineRow.IsPart (N := 2) i j U) (hij : ¬(i = 0 ∧ j = 2)) :
    ∃ x, Topology.IsStratifiedBasicNbhd 2 pairStrata U x ∧
      pairStrata x = if i = j then 1 else 0 := by
  obtain ⟨a, b, hab, hU, hk⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := hk 0
  obtain ⟨k₁, k₂, k₃⟩ := hk 1
  have away (h₀ : ∀ y, a < y → y < b → y ≠ 0 ∧ y ≠ 1) :
      ∃ x, IsStratifiedBasicNbhd 2 pairStrata U x ∧ pairStrata x = 1 := by
    have h (y) (hy : y ∈ Set.Ioo a b) : pairStrata y = 1 :=
      if_neg (not_or.2 (h₀ y hy.1 hy.2))
    obtain ⟨x, hx⟩ := exists_between hab
    exact ⟨x, isStratifiedBasicNbhd_Ioo_of_eq_one hx hU h, h x hx⟩
  have at₀ (ha : a < 0) (hb : 0 < b) (hb₁ : b ≤ 1) :
      ∃ x, IsStratifiedBasicNbhd 2 pairStrata U x ∧ pairStrata x = 0 :=
    ⟨0, isStratifiedBasicNbhd_Ioo_of_eq_zero ⟨ha, hb⟩ hU (if_pos (.inl rfl)) fun y hy h =>
      if_neg (not_or.2 ⟨h, (hy.2.trans_le hb₁).ne⟩), if_pos (.inl rfl)⟩
  have at₁ (ha : a < 1) (hb : 1 < b) (ha₀ : 0 ≤ a) :
      ∃ x, IsStratifiedBasicNbhd 2 pairStrata U x ∧ pairStrata x = 0 :=
    ⟨1, isStratifiedBasicNbhd_Ioo_of_eq_zero ⟨ha, hb⟩ hU (if_pos (.inr rfl)) fun y hy h =>
      if_neg (not_or.2 ⟨(ha₀.trans_lt hy.1).ne', h⟩), if_pos (.inr rfl)⟩
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    at h₁ h₂ h₃ k₁ k₂ k₃
  fin_cases i <;> fin_cases j
  · exact away fun y _ hy => ⟨(hy.trans_le (h₃ (by decide))).ne, (hy.trans_le (k₃ (by decide))).ne⟩
  · obtain ⟨ha, hb⟩ := h₂ (by decide) (by decide)
    exact at₀ ha hb (k₃ (by decide))
  · exact absurd ⟨rfl, rfl⟩ hij
  · exact absurd ((h₁ (by decide)).trans_lt (hab.trans_le (h₃ (by decide)))) (lt_irrefl 0)
  · exact away fun y hy hy' =>
      ⟨((h₁ (by decide)).trans_lt hy).ne', (hy'.trans_le (k₃ (by decide))).ne⟩
  · obtain ⟨ha, hb⟩ := k₂ (by decide) (by decide)
    exact at₁ ha hb (h₁ (by decide))
  · exact absurd ((h₁ (by decide)).trans_lt (hab.trans_le (h₃ (by decide)))) (lt_irrefl 0)
  · exact absurd ((k₁ (by decide)).trans_lt (hab.trans_le (k₃ (by decide)))) (lt_irrefl 1)
  · exact away fun y hy _ =>
      ⟨((h₁ (by decide)).trans_lt hy).ne', ((k₁ (by decide)).trans_lt hy).ne'⟩

end FactorizationHomology
