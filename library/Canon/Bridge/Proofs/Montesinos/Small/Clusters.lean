/-
Brackets of rows of the type (2,3,5) at the unit 2 of the rational numbers.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Bracket

/-!
# Rows whose bracket tells them from their mirror images

At `A = 2` the value of a row with a band is a sum of two exponentials in the band with fixed
coefficients.  For a long band one of them dominates, and its coefficient is too far from a power
of `2` times that of the mirror row for the values to differ by a power of `8`; the short bands
are compared one by one.  So the rows of the type `(2,3,5)`, with eight exceptions, are not
related to their mirror images.

## Main results

* `Canon.RowBracket.not_related_two_three_five`
-/

noncomputable section

namespace Canon

namespace RowBracket

/-- The unit `2` of the rational numbers. -/
def unitTwo : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The absolute values of the coefficients of the two exponentials at `2`. -/
def clusterSizes (r : List ℚ) : ℚ × ℚ :=
  let P := rowPair unitTwo (r.map Diagram.continuedFraction)
  (|(loop unitTwo ^ 2 - 1) * P.1|, |P.1 + loop unitTwo * P.2|)

/-- The value at `2` of a row with the band `e`, times a circle, as an absolute value. -/
def sizeAt (e : ℤ) (r : List ℚ) : ℚ :=
  |loop unitTwo * value unitTwo (montesinosRow e r)|

/-- For every band `e ≥ E` the leading coefficients of `(e; r)` and of `(-e - c; r')` lie apart by
more than `2 ^ j` and less than `2 ^ (j + 1)`. -/
def Dominated (c E j : ℤ) (r r' : List ℚ) : Prop :=
  (2 : ℚ) ^ j * ((clusterSizes r).2 + (clusterSizes r).1 * 2 ^ (-4 * E)) <
      (clusterSizes r').1 * 2 ^ c - (clusterSizes r').2 * 2 ^ (-3 * c) * 2 ^ (-4 * E) ∧
    (clusterSizes r').1 * 2 ^ c + (clusterSizes r').2 * 2 ^ (-3 * c) * 2 ^ (-4 * E) <
      (2 : ℚ) ^ (j + 1) * ((clusterSizes r).2 - (clusterSizes r).1 * 2 ^ (-4 * E))

instance (c E j : ℤ) (r r' : List ℚ) : Decidable (Dominated c E j r r') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sizes of two rows lie apart by more than `8 ^ j` and less than `8 ^ (j + 1)`. -/
def Gap (e e' j : ℤ) (r r' : List ℚ) : Prop :=
  (8 : ℚ) ^ j * sizeAt e r < sizeAt e' r' ∧ sizeAt e' r' < (8 : ℚ) ^ (j + 1) * sizeAt e r

instance (e e' j : ℤ) (r r' : List ℚ) : Decidable (Gap e e' j r r') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Related rows have sizes that differ by a power of `8`. -/
theorem Related.exists_sizeAt_eq {e e' : ℤ} {r r' : List ℚ}
    (h : Related (montesinosRow e r) (montesinosRow e' r')) :
    ∃ k : ℤ, sizeAt e' r' = (8 : ℚ) ^ k * sizeAt e r := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h8 : |(((-(unitTwo ^ 3)) ^ k : ℚˣ) : ℚ)| = (8 : ℚ) ^ k := by
    rw [Units.val_zpow_eq_zpow_val, abs_zpow]
    norm_num [unitTwo]
  rw [sizeAt, sizeAt, hk unitTwo, mul_left_comm, abs_mul, h8]

theorem not_related_of_gap {e e' j : ℤ} {r r' : List ℚ} (h : Gap e e' j r r') :
    ¬Related (montesinosRow e r) (montesinosRow e' r') := by
  intro hr
  obtain ⟨k, hk⟩ := hr.exists_sizeAt_eq
  obtain ⟨h₁, h₂⟩ := h
  rw [hk] at h₁ h₂
  have h0 : 0 ≤ sizeAt e r := abs_nonneg _
  have h₁' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 8)).1
    (lt_of_mul_lt_mul_right h₁ h0)
  have h₂' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 8)).1
    (lt_of_mul_lt_mul_right h₂ h0)
  omega

/-- The size is near the exponential of the band from above and from below. -/
theorem sizeAt_bounds {E e : ℤ} (he : E ≤ e) (c : ℤ) (r : List ℚ) :
    let t : ℚ := 2 ^ (-4 * E)
    (sizeAt e r ≤ 2 ^ (3 * e) * ((clusterSizes r).2 + (clusterSizes r).1 * t) ∧
      2 ^ (3 * e) * ((clusterSizes r).2 - (clusterSizes r).1 * t) ≤ sizeAt e r) ∧
    (sizeAt (-e - c) r ≤
        2 ^ e * ((clusterSizes r).1 * 2 ^ c + (clusterSizes r).2 * 2 ^ (-3 * c) * t) ∧
      2 ^ e * ((clusterSizes r).1 * 2 ^ c - (clusterSizes r).2 * 2 ^ (-3 * c) * t) ≤
        sizeAt (-e - c) r) := by
  intro t
  set P := rowPair unitTwo (r.map Diagram.continuedFraction)
  set x := (loop unitTwo ^ 2 - 1) * P.1 with hx
  set y := P.1 + loop unitTwo * P.2 with hy
  have key : ∀ z : ℤ, sizeAt z r = |x * (2 : ℚ) ^ (-z) + y * (-8 : ℚ) ^ z| := by
    intro z
    rw [sizeAt, montesinosRow, loop_mul_value_append_band, hx, hy]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, show (unitTwo : ℚ) = 2 from rfl, zpow_neg, inv_zpow]
    norm_num [P]
  have h8 : ∀ z : ℤ, |(-8 : ℚ) ^ z| = (2 : ℚ) ^ (3 * z) := fun z => by
    rw [abs_zpow, show |(-8 : ℚ)| = (2 : ℚ) ^ (3 : ℤ) by norm_num, ← zpow_mul]
  have h2 : ∀ z : ℤ, |(2 : ℚ) ^ z| = (2 : ℚ) ^ z := fun z => abs_of_pos (zpow_pos two_pos z)
  have pm : ∀ a b : ℚ, |a + b| ≤ |a| + |b| ∧ |a| - |b| ≤ |a + b| := fun a b =>
    ⟨abs_add_le a b, by simpa using abs_sub_abs_le_abs_sub a (-b)⟩
  have hexp : (2 : ℚ) ^ (-e) ≤ 2 ^ (3 * e) * t := by
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have hexp' : (2 : ℚ) ^ (3 * (-e - c)) ≤ 2 ^ e * (2 ^ (-3 * c) * t) := by
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have hsplit : (2 : ℚ) ^ (-(-e - c)) = 2 ^ e * 2 ^ c := by
    rw [← zpow_add₀ two_ne_zero]
    ring_nf
  have b := pm (y * (-8 : ℚ) ^ e) (x * (2 : ℚ) ^ (-e))
  have b' := pm (x * (2 : ℚ) ^ (-(-e - c))) (y * (-8 : ℚ) ^ (-e - c))
  simp only [abs_mul, h8, h2, hsplit] at b b'
  rw [add_comm] at b
  have hP : clusterSizes r = (|x|, |y|) := rfl
  rw [key, key, hP, hsplit]
  have hx0 := mul_le_mul_of_nonneg_left hexp (abs_nonneg x)
  have hy0 := mul_le_mul_of_nonneg_left hexp' (abs_nonneg y)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [b.1]
  · linarith [b.2]
  · linarith [b'.1]
  · linarith [b'.2]

/-- Rows with a long band are not related to their mirror images. -/
theorem not_related_of_dominated {c E e j : ℤ} {r r' : List ℚ} (h : Dominated c E j r r')
    (he : E ≤ e) : ¬Related (montesinosRow e r) (montesinosRow (-e - c) r') := by
  intro hr
  obtain ⟨k, hk⟩ := hr.exists_sizeAt_eq
  obtain ⟨⟨hu, hl⟩, -⟩ := sizeAt_bounds he c r
  obtain ⟨-, hu', hl'⟩ := sizeAt_bounds he c r'
  obtain ⟨h₁, h₂⟩ := h
  have h8 : (8 : ℚ) ^ k = 2 ^ (3 * k) := by
    rw [show (8 : ℚ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_mul]
  rw [hk, h8] at hu' hl'
  set S := sizeAt e r
  have h0 : 0 ≤ S := abs_nonneg _
  have hpos : (0 : ℚ) < 2 ^ e := zpow_pos two_pos e
  have low : (2 : ℚ) ^ (j + e) * ((clusterSizes r).2 + (clusterSizes r).1 * 2 ^ (-4 * E)) <
      2 ^ (3 * k) * S := by
    rw [zpow_add₀ two_ne_zero, mul_comm ((2 : ℚ) ^ j), mul_assoc]
    exact (mul_lt_mul_of_pos_left h₁ hpos).trans_le hl'
  have high : (2 : ℚ) ^ (3 * k) * S <
      2 ^ (j + 1 + e) * ((clusterSizes r).2 - (clusterSizes r).1 * 2 ^ (-4 * E)) := by
    rw [zpow_add₀ two_ne_zero (j + 1) e, mul_comm ((2 : ℚ) ^ (j + 1)), mul_assoc]
    exact hu'.trans_lt (mul_lt_mul_of_pos_left h₂ hpos)
  have low' : (2 : ℚ) ^ (j + e) * S < 2 ^ (3 * k + 3 * e) * S := by
    rw [zpow_add₀ two_ne_zero (3 * k), mul_comm ((2 : ℚ) ^ (3 * k)), mul_assoc]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left low (zpow_pos two_pos (3 * e)))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu (zpow_pos two_pos _).le
  have high' : (2 : ℚ) ^ (3 * k + 3 * e) * S < 2 ^ (j + 1 + e) * S := by
    rw [zpow_add₀ two_ne_zero (3 * k), mul_comm ((2 : ℚ) ^ (3 * k)), mul_assoc]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left high (zpow_pos two_pos (3 * e))) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (zpow_pos two_pos _).le
  have h₁' := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).1
    (lt_of_mul_lt_mul_right low' h0)
  have h₂' := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).1
    (lt_of_mul_lt_mul_right high' h0)
  omega

/-- A row is related to its mirror image for the bands of `S` at most, when long bands are
dominated and the other short ones have gaps. -/
theorem not_related_mirror {c E E' j j' : ℤ} {r r' : List ℚ} (h : Dominated c E j r r')
    (h' : Dominated c E' j' r' r) (mid : List (ℤ × ℤ))
    (hmid : ∀ p ∈ mid, Gap p.1 (-p.1 - c) p.2 r r') {S : List ℤ}
    (hcover : ∀ i ∈ Finset.Icc (-c - E' + 1) (E - 1), i ∈ S ∨ i ∈ mid.map Prod.fst) {e : ℤ}
    (he : e ∉ S) : ¬Related (montesinosRow e r) (montesinosRow (-e - c) r') := by
  rcases le_or_gt E e with hE | hE
  · exact not_related_of_dominated h hE
  rcases le_or_gt E' (-e - c) with hE' | hE'
  · have h2 := not_related_of_dominated h' hE'
    rw [show -(-e - c) - c = e by ring] at h2
    exact fun hr => h2 hr.symm
  · rcases hcover e (Finset.mem_Icc.2 ⟨by omega, by omega⟩) with hm | hm
    · exact absurd hm he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact not_related_of_gap (hmid p hp)

/-- The eight rows of the type `(2,3,5)` with the bracket of their mirror images. -/
def palindromicRows : List (ℤ × ℚ × ℚ) :=
  [(-1, 1, 2), (-4, 1, 3), (-2, 1, 4), (0, 1, 4), (-3, 2, 1), (-1, 2, 1), (1, 2, 2), (-2, 2, 3)]

/-- The type `(2,3,5)` is chiral, outside the rows with palindromic brackets. -/
theorem not_related_two_three_five (e : ℤ) :
    ∀ p ∈ [((1 : ℚ), (1 : ℚ)), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4)],
      (e, p) ∉ palindromicRows →
      ¬Related (montesinosRow e [1 / 2, p.1 / 3, p.2 / 5])
        (montesinosRow (-e - 3) [1 / 2, (3 - p.1) / 3, (5 - p.2) / 5]) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hne
  · exact not_related_mirror (E := 0) (E' := 3) (j := 2) (j' := (-13))
      (S := []) (by decide +kernel) (by decide +kernel)
      [(-5, 5), (-4, 5), (-3, 4), (-2, 4), (-1, -3)]
      (by decide +kernel) (by decide +kernel) List.not_mem_nil
  · exact not_related_mirror (E := 0) (E' := 1) (j := (-4)) (j' := (-8))
      (S := [-1]) (by decide +kernel) (by decide +kernel) [(-3, 2), (-2, 2)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 0) (E' := 2) (j := (-4)) (j' := (-7))
      (S := [-4]) (by decide +kernel) (by decide +kernel) [(-3, 2), (-2, 2), (-1, -2)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 1) (E' := 1) (j := (-10)) (j' := (-2))
      (S := [-2, 0]) (by decide +kernel) (by decide +kernel) [(-3, 0), (-1, -4)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 1) (E' := 1) (j := (-2)) (j' := (-10))
      (S := [-3, -1]) (by decide +kernel) (by decide +kernel) [(-2, 3), (0, -1)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 2) (E' := 0) (j := (-7)) (j' := (-4))
      (S := [1]) (by decide +kernel) (by decide +kernel) [(-2, 1), (-1, -3), (0, -3)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 1) (E' := 0) (j := (-8)) (j' := (-4))
      (S := [-2]) (by decide +kernel) (by decide +kernel) [(-1, -3), (0, -3)]
      (by decide +kernel) (by decide +kernel) (by simp [palindromicRows] at hne ⊢; omega)
  · exact not_related_mirror (E := 3) (E' := 0) (j := (-13)) (j' := 2)
      (S := []) (by decide +kernel) (by decide +kernel)
      [(-2, 2), (-1, -5), (0, -5), (1, -6), (2, -6)]
      (by decide +kernel) (by decide +kernel) List.not_mem_nil

end RowBracket

end Canon

end
