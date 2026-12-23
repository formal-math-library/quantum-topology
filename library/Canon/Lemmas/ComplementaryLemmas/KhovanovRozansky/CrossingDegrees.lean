import Canon.Lemmas.KhovanovRozansky.Degree

/-!
# The matrices of a crossing are homogeneous over every ring

The matrices that Khovanov and Rozansky attach to the two resolutions of a crossing, and those of
the maps `χ₀` and `χ₁` between them, are polynomial expressions with integer coefficients in the
four variables at the crossing.  `Canon.Lemmas.KhovanovRozansky.Degree` finds the degrees of their
entries over the rational numbers, every variable having degree `2`.  Here the same is said over
an arbitrary commutative ring.

The even part of the factorization of the oriented resolution has a basis of the degrees `0` and
`2 - 2 n`, its odd part one of the degrees `1 - n` and `1 - n`.  For the resolution with a wide
edge the degrees are `-1` and `3 - 2 n`, and `-n` and `2 - n`.

## Main results

* `ComplementaryLemmas.KhovanovRozansky.mem_of_hasDegree`: a polynomial with integer coefficients that is
  homogeneous over `ℚ` is homogeneous over every commutative ring.
* `ComplementaryLemmas.KhovanovRozansky.resolutionZero_fst_mem`, `…resolutionZero_snd_mem`,
  `…resolutionOne_fst_mem`, `…resolutionOne_snd_mem`: the matrices of the resolutions have
  degree `n + 1`.
* `ComplementaryLemmas.KhovanovRozansky.chiZero_fst_mem`, `…chiZero_snd_mem`, `…chiOne_fst_mem`,
  `…chiOne_snd_mem`: the matrices of `χ₀` and `χ₁` have degree `1`.
-/

open MvPolynomial

namespace ComplementaryLemmas.KhovanovRozansky

open MatrixFactorization _root_.KhovanovRozansky

variable {ι : Type} (k : Type*) [CommRing k]

variable {k} in
/-- A polynomial with integer coefficients that is homogeneous over the rational numbers, every
variable having degree `2`, is homogeneous of the same degree over every commutative ring. -/
theorem mem_of_hasDegree (p : MvPolynomial ι ℤ) {q : MvPolynomial ι k} {r : MvPolynomial ι ℚ}
    {m : ℤ} (hq : map (Int.castRingHom k) p = q) (hr : map (Int.castRingHom ℚ) p = r)
    (h : HasDegree r m) : q ∈ weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ)) m := by
  subst hq hr
  intro d hd
  refine h (d := d) fun h0 => hd ?_
  rw [coeff_map, eq_intCast, Int.cast_eq_zero] at h0
  rw [coeff_map, h0, map_zero]

variable (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- The degrees of the entries of the first matrix of the oriented resolution. -/
theorem resolutionZero_fst_mem (i j : Fin 2) :
    (resolutionZeroMatrices n (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).1 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![0, 2 - 2 * n] : Fin 2 → ℤ) j - (![1 - n, 1 - n] : Fin 2 → ℤ) i + (n + 1)) :=
  mem_of_hasDegree ((resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1 i j)
    (by fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, map_arcPoly])
    (by fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, map_arcPoly])
    ((hasDegree_resolutionZeroMatrices_fst n i₁ i₂ i₃ i₄ i j).congr (by ring))

/-- The degrees of the entries of the second matrix of the oriented resolution. -/
theorem resolutionZero_snd_mem (i j : Fin 2) :
    (resolutionZeroMatrices n (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).2 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![1 - n, 1 - n] : Fin 2 → ℤ) j - (![0, 2 - 2 * n] : Fin 2 → ℤ) i + (n + 1)) :=
  mem_of_hasDegree ((resolutionZeroMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 i j)
    (by fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, map_arcPoly])
    (by fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, map_arcPoly])
    ((hasDegree_resolutionZeroMatrices_snd n i₁ i₂ i₃ i₄ i j).congr (by ring))

/-- The degrees of the entries of the first matrix of the resolution with a wide edge. -/
theorem resolutionOne_fst_mem (i j : Fin 2) :
    (resolutionOneMatrices n (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).1 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![-1, 3 - 2 * n] : Fin 2 → ℤ) j - (![-n, 2 - n] : Fin 2 → ℤ) i + (n + 1)) :=
  mem_of_hasDegree ((resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).1 i j)
    (by fin_cases i <;> fin_cases j <;>
      simp [resolutionOneMatrices, map_wideEdgeU₁, map_wideEdgeU₂])
    (by fin_cases i <;> fin_cases j <;>
      simp [resolutionOneMatrices, map_wideEdgeU₁, map_wideEdgeU₂])
    ((hasDegree_resolutionOneMatrices_fst n i₁ i₂ i₃ i₄ i j).congr
      (by fin_cases i <;> fin_cases j <;> simp <;> ring))

/-- The degrees of the entries of the second matrix of the resolution with a wide edge. -/
theorem resolutionOne_snd_mem (i j : Fin 2) :
    (resolutionOneMatrices n (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).2 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![-n, 2 - n] : Fin 2 → ℤ) j - (![-1, 3 - 2 * n] : Fin 2 → ℤ) i + (n + 1)) :=
  mem_of_hasDegree ((resolutionOneMatrices n (X i₁) (X i₂) (X i₃) (X i₄)).2 i j)
    (by fin_cases i <;> fin_cases j <;>
      simp [resolutionOneMatrices, map_wideEdgeU₁, map_wideEdgeU₂])
    (by fin_cases i <;> fin_cases j <;>
      simp [resolutionOneMatrices, map_wideEdgeU₁, map_wideEdgeU₂])
    ((hasDegree_resolutionOneMatrices_snd n i₁ i₂ i₃ i₄ i j).congr
      (by fin_cases i <;> fin_cases j <;> simp <;> ring))

/-- The degrees of the entries of the matrix of `χ₀` on the even parts. -/
theorem chiZero_fst_mem (μ : ℤ) (i j : Fin 2) :
    (chiZeroMatrices n μ (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).1 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![0, 2 - 2 * n] : Fin 2 → ℤ) j - (![-1, 3 - 2 * n] : Fin 2 → ℤ) i + 1) :=
  mem_of_hasDegree ((chiZeroMatrices n μ (X i₁) (X i₂) (X i₃) (X i₄)).1 i j)
    (by fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, map_wideEdgeU₂, map_crossingQuot])
    (by fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, map_wideEdgeU₂, map_crossingQuot])
    ((hasDegree_chiZeroMatrices_fst n i₁ i₂ i₃ i₄ μ i j).congr
      (by fin_cases i <;> fin_cases j <;> simp <;> ring))

/-- The degrees of the entries of the matrix of `χ₀` on the odd parts. -/
theorem chiZero_snd_mem (μ : ℤ) (i j : Fin 2) :
    (chiZeroMatrices n μ (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).2 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![1 - n, 1 - n] : Fin 2 → ℤ) j - (![-n, 2 - n] : Fin 2 → ℤ) i + 1) :=
  mem_of_hasDegree ((chiZeroMatrices n μ (X i₁) (X i₂) (X i₃) (X i₄)).2 i j)
    (by fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices])
    (by fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices])
    ((hasDegree_chiZeroMatrices_snd n i₁ i₂ i₃ i₄ μ i j).congr
      (by fin_cases i <;> fin_cases j <;> simp))

/-- The degrees of the entries of the matrix of `χ₁` on the even parts. -/
theorem chiOne_fst_mem (l : ℤ) (i j : Fin 2) :
    (chiOneMatrices n l (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).1 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![-1, 3 - 2 * n] : Fin 2 → ℤ) j - (![0, 2 - 2 * n] : Fin 2 → ℤ) i + 1) :=
  mem_of_hasDegree ((chiOneMatrices n l (X i₁) (X i₂) (X i₃) (X i₄)).1 i j)
    (by fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, map_wideEdgeU₂, map_crossingQuot])
    (by fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, map_wideEdgeU₂, map_crossingQuot])
    ((hasDegree_chiOneMatrices_fst n i₁ i₂ i₃ i₄ l i j).congr
      (by fin_cases i <;> fin_cases j <;> simp <;> ring))

/-- The degrees of the entries of the matrix of `χ₁` on the odd parts. -/
theorem chiOne_snd_mem (l : ℤ) (i j : Fin 2) :
    (chiOneMatrices n l (X i₁ : MvPolynomial ι k) (X i₂) (X i₃) (X i₄)).2 i j ∈
      weightedHomogeneousSubmodule k (fun _ : ι => (2 : ℤ))
        ((![-n, 2 - n] : Fin 2 → ℤ) j - (![1 - n, 1 - n] : Fin 2 → ℤ) i + 1) :=
  mem_of_hasDegree ((chiOneMatrices n l (X i₁) (X i₂) (X i₃) (X i₄)).2 i j)
    (by fin_cases i <;> fin_cases j <;> simp [chiOneMatrices])
    (by fin_cases i <;> fin_cases j <;> simp [chiOneMatrices])
    ((hasDegree_chiOneMatrices_snd n i₁ i₂ i₃ i₄ l i j).congr
      (by fin_cases i <;> fin_cases j <;> simp <;> ring))

end ComplementaryLemmas.KhovanovRozansky
