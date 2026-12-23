/-
The inclusion of the real cyclotomic complex numbers into the real numbers.
-/
import Canon.FieldTheory.MaxCyclotomicReal
import Canon.Lemmas.FieldTheory.RealCyclotomic

/-!
# The real cyclotomic complex numbers as real numbers

The members of `maxCyclotomicReal ℂ`, the complex numbers of the maximal cyclotomic subfield of
`ℂ` that complex conjugation fixes, are real numbers.  Reading them as real numbers is a field
embedding of `maxCyclotomicReal ℂ` into `ℝ`.  It is one of infinitely many: the field also has,
for example, an embedding that sends `√2` to `-√2`.

## Main definitions

* `maxCyclotomicReal.toReal : maxCyclotomicReal ℂ →+* ℝ`: the embedding that sends a real
  cyclotomic complex number to itself, as a real number.
-/

/-- The inclusion of the field `maxCyclotomicReal ℂ` of real cyclotomic complex numbers into
the field of real numbers: the ring homomorphism that sends a member `z` of
`maxCyclotomicReal ℂ`, a complex number with imaginary part zero, to its real part, the real
number whose image in `ℂ` is `z`.

See more: standard textbooks -/
noncomputable def maxCyclotomicReal.toReal : maxCyclotomicReal ℂ →+* ℝ where
  toFun z := (z : ℂ).re
  map_one' := Complex.one_re
  map_mul' z w := by
    change ((z : ℂ) * (w : ℂ)).re = (z : ℂ).re * (w : ℂ).re
    rw [Complex.mul_re, RealCyclotomic.im_eq_zero z.2, zero_mul, sub_zero]
  map_zero' := Complex.zero_re
  map_add' z w := Complex.add_re (z : ℂ) (w : ℂ)
