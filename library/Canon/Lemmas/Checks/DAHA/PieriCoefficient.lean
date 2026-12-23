import Canon.DAHA.GenusTwo.Macdonald

/-!
# The path relation of the Arthamonov–Shakirov coefficients

The Pieri rules raise two entries of an admissible triple by one, with the coefficient `C_{1,1}`.
Two ways lead from `(i, j, k)` to `(i + 1, j + 2, k + 1)`, and the products of the coefficients
along them agree. This is proved here for all parameters, not only for `q = t`.
-/

namespace Checks.PieriCoefficient

open GenusTwoDAHA

/-- **The path relation**
`C₁₁(k, j + 1, i + 1) C₁₁(i, j, k) = C₁₁(i, j + 1, k + 1) C₁₁(k, j, i)`. -/
theorem pieriCoefficient_path {K : Type*} [Field K] (u w : Kˣ) (i j k : ℤ) :
    pieriCoefficient u w 1 1 k (j + 1) (i + 1) * pieriCoefficient u w 1 1 i j k =
      pieriCoefficient u w 1 1 i (j + 1) (k + 1) * pieriCoefficient u w 1 1 k j i := by
  simp only [pieriCoefficient]
  rw [div_mul_div_comm, div_mul_div_comm]
  ring_nf

end Checks.PieriCoefficient
