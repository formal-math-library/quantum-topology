/-
The rows of a tangle and two halves among the rows without positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Determinant
import Canon.Bridge.Proofs.Montesinos.Small.Reduction
import Canon.Bridge.Proofs.Montesinos.Small.Separation
import Canon.Bridge.Proofs.Montesinos.Small.States

/-!
# A tangle and two halves

The normal form of the type `(2, 2, n)` is `M(0; y, 1/2, -1/2)`, `n` the denominator of `y`.
Colourings give `n`, the determinant `4 |num y|` gives `y` up to sign, and the phase tells the
sign unless four divides `n`.

## Main results

* `Montesinos.eq_or_eq_neg_of_twoHalves`
-/

noncomputable section

namespace Montesinos

open Canon.RowBracket
open Diagram (montesinosOfRat)

theorem den_half : (1 / 2 : ℚ).den = 2 ∧ (-1 / 2 : ℚ).den = 2 := by
  constructor <;> decide +kernel

theorem two_le_den_twoHalves {y : ℚ} (hy : 2 ≤ y.den) : ∀ x ∈ [y, 1 / 2, -1 / 2], 2 ≤ x.den := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  exacts [hy, den_half.1.ge, den_half.2.ge]

/-- The normal form of the type `(2, 2, n)`. -/
theorem exists_twoHalves (e : ℤ) {n b : ℕ} (hn : 2 ≤ n) (hcop : b.Coprime n) :
    ∃ y : ℚ, y.den = n ∧
      HaveEqualInvariants e [1 / 2, 1 / 2, (b : ℚ) / n] 0 [y, 1 / 2, -1 / 2] := by
  have hd : ((b : ℚ) / n).den = n := by
    have h := Rat.den_div_eq_of_coprime (a := (b : ℤ)) (b := (n : ℤ)) (by omega)
      (by simpa using hcop)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact Int.natCast_inj.1 h
  refine ⟨(e + 1 : ℤ) + (b : ℚ) / n, by rw [Rat.intCast_add_den, hd], rfl, ?_, Or.inl ⟨2, ?_⟩⟩
  · simp only [List.sum_cons, List.sum_nil]
    push_cast
    ring
  · have h2 : Int.fract (-1 / 2 : ℚ) = 1 / 2 := by
      rw [Int.fract, show ⌊(-1 / 2 : ℚ)⌋ = -1 by rw [Int.floor_eq_iff]; norm_num]
      norm_num
    have h3 : Int.fract (1 / 2 : ℚ) = 1 / 2 :=
      Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    simp only [List.map_cons, List.map_nil, h2, h3, Int.fract_intCast_add]
    rfl

/-- The numerator of the normal form is four times that of `y`. -/
theorem numerator_twoHalves (y : ℚ) :
    |(([y, 1 / 2, -1 / 2].map fun x => (x.den : ℚ)).prod *
      (((0 : ℤ) : ℚ) + [y, 1 / 2, -1 / 2].sum))| = ((4 * |y.num| : ℤ) : ℚ) := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
    List.sum_nil, den_half.1, den_half.2]
  rw [show ((y.den : ℚ) * (((2 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) * 1))) *
    (((0 : ℤ) : ℚ) + (y + (1 / 2 + (-1 / 2 + 0)))) = 4 * (y * y.den) by push_cast; ring,
    Rat.mul_den_eq_num, abs_mul, Int.cast_mul, Int.cast_abs]
  norm_num

/-- The normal form is not related to its mirror image unless four divides the denominator. -/
theorem not_related_twoHalves_mirror {y : ℚ} (hy : 2 ≤ y.den) (h4 : ¬4 ∣ y.den) :
    ¬Related (montesinosRow 0 [y, 1 / 2, -1 / 2]) (montesinosRow 0 [-y, -1 / 2, 1 / 2]) := by
  intro h
  obtain ⟨ε, hε, hf⟩ := Diagram.fraction_continuedFraction_eq y
  have hnum : y.num ≠ 0 := fun h0 => by
    rw [Rat.num_eq_zero] at h0
    subst h0
    simp at hy
  have hc : Diagram.continuedFraction (1 / 2 : ℚ) = [0, 2] ∧
      Diagram.continuedFraction (-1 / 2 : ℚ) = [0, -2] := by
    constructor <;> decide +kernel
  simp only [montesinosRow, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Canon.RowBracket.continuedFraction_neg, hc.1, hc.2] at h
  refine not_related_mirror_of_not_four_dvd (l := Diagram.continuedFraction y) ?_ ?_
    (by simpa [negRow] using h)
  · rw [hf]
    rcases hε with rfl | rfl <;> simpa using hnum
  · rw [hf]
    rcases hε with rfl | rfl <;> simp <;> omega

/-- Equivalent normal forms of the type `(2, 2, n)` agree up to the mirror image, which is left
only when four divides the denominator. -/
theorem eq_or_eq_neg_of_twoHalves {y y' : ℚ} (hy : 2 ≤ y.den) (hy' : 2 ≤ y'.den)
    (h : (montesinosOfRat 0 [y, 1 / 2, -1 / 2]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat 0 [y', 1 / 2, -1 / 2]).toUnoriented) :
    y' = y ∨ (y' = -y ∧ 4 ∣ y.den) := by
  have hd : y'.den = y.den := by
    have key : ∀ {u v : ℚ}, 3 ≤ u.den → 2 ≤ v.den →
        (montesinosOfRat 0 [u, 1 / 2, -1 / 2]).toUnoriented.ReidemeisterEquiv
          (montesinosOfRat 0 [v, 1 / 2, -1 / 2]).toUnoriented → u.den ∣ v.den := by
      intro u v hu hv huv
      obtain ⟨x, hx, hdvd⟩ := dvd_den_of_reidemeisterEquiv hu rfl (two_le_den_twoHalves hv) huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hdvd
      · rw [den_half.1] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · rw [den_half.2] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    rcases (by omega : y.den = 2 ∨ 3 ≤ y.den) with h2 | h3 <;>
      rcases (by omega : y'.den = 2 ∨ 3 ≤ y'.den) with h2' | h3'
    · omega
    · have := Nat.le_of_dvd (by omega) (key h3' hy h.symm)
      omega
    · have := Nat.le_of_dvd (by omega) (key h3 hy' h)
      omega
    · exact Nat.dvd_antisymm (key h3' hy h.symm) (key h3 hy' h)
  have hrel := related_of_code (two_le_den_twoHalves hy) (two_le_den_twoHalves hy') h
  have habs := abs_numerator_eq_of_related hrel
  rw [numerator_twoHalves, numerator_twoHalves, Int.cast_inj] at habs
  have h' : |y'.num| = |y.num| := by omega
  rcases abs_eq_abs.1 h' with h' | h'
  · exact Or.inl (Rat.ext h' hd)
  refine Or.inr ⟨Rat.ext (by simpa using h') (by simpa using hd), ?_⟩
  by_contra h4
  have hneg : y' = -y := Rat.ext (by simpa using h') (by simpa using hd)
  subst hneg
  have hden : ∀ x ∈ [-y, -1 / 2, 1 / 2], 2 ≤ x.den := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    exacts [hy', den_half.2.ge, den_half.1.ge]
  refine not_related_twoHalves_mirror hy h4 (hrel.trans
    (related_montesinosRow (two_le_den_twoHalves hy') hden ?_ (Or.inr ⟨2, ?_⟩)))
  · simp only [List.sum_cons, List.sum_nil]
    ring
  · simp [List.rotate]

end Montesinos
