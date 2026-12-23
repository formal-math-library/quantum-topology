/-
The infimum of a braid, and Garside's normal form.
-/
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.SummitValues
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Garside's solution of the word problem

The infimum of a braid `W` on at least two strands is the only integer `r` for which `W` is the
product of the `r`-th power of the half twist `Δ` and a positive braid in which `Δ` is no factor
(`Checks.GarsideInfimum.inf_eq_iff`). The positive braid has finitely many positive words; with
the least of them in the lexicographic order, `W` has exactly one normal form
(`Checks.GarsideInfimum.existsUnique_normalForm`).
-/

open Braid Braid.BraidGroup

namespace Checks.GarsideInfimum

variable {n : ℕ}

/-- The infimum of a braid is `r` exactly if the braid is `Δ ^ r * Z` with a positive braid `Z`
that is not of the form `Z₁ * Δ * Z₂` with positive braids `Z₁` and `Z₂`. -/
theorem inf_eq_iff (hn : 2 ≤ n) (W : BraidGroup n) (r : ℤ) :
    Garside.inf (Set.range σ) (garside n) W = r ↔
      ∃ Z ∈ positiveSubmonoid n, W = garside n ^ r * Z ∧
        ∀ Z₁ ∈ positiveSubmonoid n, ∀ Z₂ ∈ positiveSubmonoid n, Z ≠ Z₁ * garside n * Z₂ := by
  have hmax := (summitHyp n hn).isGreatest_inf W
  constructor
  · rintro rfl
    obtain ⟨Z, hZ, hW⟩ := hmax.1
    refine ⟨Z, hZ, hW, fun Z₁ h₁ Z₂ h₂ hZ' => ?_⟩
    refine (summitHyp n hn).zpow_inf_inv_mul_ne_mul_delta_mul W h₁ h₂ ?_
    rw [← hZ', inv_mul_eq_iff_eq_mul]
    exact hW
  · rintro ⟨Z, hZ, hW, hfree⟩
    refine (hmax.2 ⟨Z, hZ, hW⟩).antisymm' (not_lt.1 fun hlt => ?_)
    obtain ⟨Z', hZ', hW'⟩ := hmax.1
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg_of_le (Int.add_one_le_of_lt hlt))
    refine hfree 1 (one_mem _) (garside n ^ k * Z') (mul_mem (pow_mem ?_ k) hZ') ?_
    · exact garside_mem_positiveSubmonoid n
    · rw [one_mul, ← mul_assoc, ← pow_succ', ← mul_right_inj (garside n ^ r), ← hW, ← mul_assoc,
        ← zpow_natCast, ← zpow_add]
      convert hW' using 3
      push_cast
      linarith

/-- **Garside's normal form.** Every braid on at least two strands is `Δ ^ r * Z` for exactly one
integer `r` and one positive word such that the braid `Z` of the word has no factor `Δ` and the
word is the least, in the lexicographic order, of all positive words of `Z`. The integer is the
infimum of the braid. -/
theorem existsUnique_normalForm (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! p : ℤ × List (Fin (n - 1)), W = garside n ^ p.1 * (p.2.map σ).prod ∧
      (∀ Z₁ ∈ positiveSubmonoid n, ∀ Z₂ ∈ positiveSubmonoid n,
        (p.2.map σ).prod ≠ Z₁ * garside n * Z₂) ∧
      ∀ l : List (Fin (n - 1)), (l.map σ).prod = (p.2.map σ).prod → p.2 ≤ l := by
  obtain ⟨Z, hZ, hW, hfree⟩ := (inf_eq_iff hn W _).1 rfl
  have hfin : {l : List (Fin (n - 1)) | (l.map σ).prod = Z}.Finite := by
    refine (List.finite_length_eq (Fin (n - 1))
      (Multiplicative.toAdd (exponentSum n Z)).toNat).subset ?_
    rintro l rfl
    exact (congrArg Int.toNat (toAdd_exponentSum_prod_map_σ l)).symm
  obtain ⟨w, hw⟩ := mem_positiveSubmonoid_iff_exists_list.1 hZ
  obtain ⟨l, hl : (l.map σ).prod = Z, hmin⟩ := Set.exists_min_image _ id hfin ⟨w, hw.symm⟩
  refine ⟨(_, l), ⟨by rw [hl]; exact hW, by rwa [hl], fun l' hl' => hmin l' (hl'.trans hl)⟩, ?_⟩
  rintro ⟨r, l'⟩ ⟨hW', hfree', hmin'⟩
  obtain rfl := (inf_eq_iff hn W r).2
    ⟨_, mem_positiveSubmonoid_iff_exists_list.2 ⟨l', rfl⟩, hW', hfree'⟩
  have hl' : (l'.map σ).prod = Z := mul_left_cancel (hW'.symm.trans hW)
  exact Prod.ext rfl ((hmin' l (hl.trans hl'.symm)).antisymm (hmin l' hl'))

end Checks.GarsideInfimum
