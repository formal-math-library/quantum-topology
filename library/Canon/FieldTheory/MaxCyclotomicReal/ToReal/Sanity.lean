/-
Tests for the inclusion of the real cyclotomic complex numbers into the real numbers.
-/
import Canon.FieldTheory.MaxCyclotomicReal.Sanity
import Canon.FieldTheory.MaxCyclotomicReal.ToReal

/-!
# Tests for the inclusion of the real cyclotomic complex numbers into the real numbers

* The defining property: `maxCyclotomicReal.toReal` followed by the inclusion of `ℝ` in `ℂ` is
  the inclusion of the subfield `maxCyclotomicReal ℂ` in `ℂ`, and it is the only map with this
  property.
* Values: `√2`, `√5` and `2 cos (2 π / n)` go to themselves; a member is sent to a positive
  number exactly when it is a positive real number.
* Properties: the map is injective and not surjective, its range being the real numbers that
  lie in `maxCyclotomic ℂ`; the real cube root of two is not a value.
* It is a choice: `maxCyclotomicReal ℂ` has another embedding into `ℝ`, which sends `√2` to
  `-√2`, and `maxCyclotomicReal.toReal` does not.
-/

namespace maxCyclotomicReal

/-- The defining property: the real number `toReal z`, read as a complex number, is `z`. -/
theorem ofReal_toReal (z : maxCyclotomicReal ℂ) : ((toReal z : ℝ) : ℂ) = z :=
  RealCyclotomic.ofReal_re z.2

/-- The same as an equation of ring homomorphisms: `toReal` followed by the inclusion of `ℝ`
in `ℂ` is the inclusion of the subfield `maxCyclotomicReal ℂ` in `ℂ`. -/
theorem ofRealHom_comp_toReal :
    Complex.ofRealHom.comp toReal = (maxCyclotomicReal ℂ).subtype :=
  RingHom.ext ofReal_toReal

/-- `toReal` is the only map to `ℝ` with the defining property. -/
theorem eq_toReal_of_ofReal {ψ : maxCyclotomicReal ℂ → ℝ}
    (h : ∀ z : maxCyclotomicReal ℂ, ((ψ z : ℝ) : ℂ) = z) : ψ = toReal :=
  funext fun z => Complex.ofReal_injective ((h z).trans (ofReal_toReal z).symm)

/-- A real number that lies in `maxCyclotomicReal ℂ` is sent to itself. -/
theorem toReal_ofReal {r : ℝ} (h : (r : ℂ) ∈ maxCyclotomicReal ℂ) : toReal ⟨(r : ℂ), h⟩ = r :=
  Complex.ofReal_injective (ofReal_toReal ⟨(r : ℂ), h⟩)

/-- The square root of two is sent to the square root of two. -/
theorem toReal_sqrt_two :
    toReal ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩ = Real.sqrt 2 :=
  toReal_ofReal _

/-- The square root of two is not sent to its opposite. -/
theorem toReal_sqrt_two_ne_neg :
    toReal ⟨((Real.sqrt 2 : ℝ) : ℂ), RealCyclotomic.ofReal_sqrt_two_mem⟩ ≠ -Real.sqrt 2 := by
  rw [toReal_sqrt_two]
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  linarith

/-- The square root of five is sent to the square root of five. -/
theorem toReal_sqrt_five :
    toReal ⟨((Real.sqrt 5 : ℝ) : ℂ), complex_sqrt_five_mem⟩ = Real.sqrt 5 :=
  toReal_ofReal _

/-- The numbers `2 cos (2 π / n)` are sent to themselves. -/
theorem toReal_two_mul_cos {n : ℕ} (hn : n ≠ 0) :
    toReal ⟨((2 * Real.cos (2 * Real.pi / n) : ℝ) : ℂ), complex_two_mul_cos_mem hn⟩ =
      2 * Real.cos (2 * Real.pi / n) :=
  toReal_ofReal _

/-- A member of `maxCyclotomicReal ℂ` is sent to a positive number exactly when it is a positive
real number. -/
theorem toReal_pos_iff (z : maxCyclotomicReal ℂ) :
    0 < toReal z ↔ ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r := by
  constructor
  · intro h
    exact ⟨toReal z, h, (ofReal_toReal z).symm⟩
  · rintro ⟨r, hr, hz⟩
    have h : toReal z = r := Complex.ofReal_injective ((ofReal_toReal z).trans hz)
    rw [h]
    exact hr

/-- `toReal` is injective. -/
theorem toReal_injective : Function.Injective toReal := by
  intro z w h
  apply Subtype.ext
  rw [← ofReal_toReal z, ← ofReal_toReal w, h]

/-- The values of `toReal` are the real numbers that lie in the maximal cyclotomic subfield of
the complex numbers. -/
theorem mem_range_toReal_iff (r : ℝ) : r ∈ Set.range toReal ↔ (r : ℂ) ∈ maxCyclotomic ℂ := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [ofReal_toReal]
    exact le_maxCyclotomic ℂ z.2
  · intro h
    have hr : (r : ℂ) ∈ maxCyclotomicReal ℂ := complex_mem_iff.2 ⟨h, Complex.ofReal_im r⟩
    exact ⟨⟨(r : ℂ), hr⟩, toReal_ofReal hr⟩

/-- The real cube root of two is not a value of `toReal`. -/
theorem rpow_not_mem_range_toReal : (2 : ℝ) ^ (1 / 3 : ℝ) ∉ Set.range toReal := by
  rintro ⟨z, hz⟩
  have h3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine complex_not_mem_of_pow_three_eq_two (x := (z : ℂ)) ?_ z.2
  rw [← ofReal_toReal z, hz, ← Complex.ofReal_pow, h3]
  norm_num

/-- `toReal` is not surjective. -/
theorem toReal_not_surjective : ¬ Function.Surjective toReal :=
  fun h => rpow_not_mem_range_toReal (h _)

/-- `toReal` is a choice among the embeddings of `maxCyclotomicReal ℂ` into `ℝ`: another one
sends the square root of two to its opposite. -/
theorem exists_ringHom_ne_toReal : ∃ ψ : maxCyclotomicReal ℂ →+* ℝ, ψ ≠ toReal := by
  obtain ⟨ψ, hψ⟩ := RealCyclotomic.exists_ringHom_sqrt_two_eq_neg
  refine ⟨ψ, fun h => toReal_sqrt_two_ne_neg ?_⟩
  rw [← h]
  exact hψ

end maxCyclotomicReal
