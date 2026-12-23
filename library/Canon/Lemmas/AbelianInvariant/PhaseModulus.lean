import Canon.Lemmas.AbelianInvariant.Root
import Canon.Lemmas.Inertia.Nondegenerate

/-!
# The normalisation of Gauss sums by phase and modulus

Murakami, Ohtsuki and Okada normalise the Gauss sum `G(A)` of a linking matrix `A` of size `m` and
signature `σ` by the phase and the modulus of the Gauss sum `g` of the matrix `(1)`, as
`(g / |g|) ^ (-σ) * |g| ^ (-m) * G(A)`.

## Main results

* `MurakamiOhtsukiOkada.normalisedGaussSum_eq_mul_phase`: the sum normalised by inertia is this one
  times `√N` to the power of the nullity of `A`.
* `MurakamiOhtsukiOkada.normalisedGaussSum_eq_phase`: the two are equal for nonsingular matrices,
  which present the rational homology spheres.
-/

open ComplexConjugate Matrix

namespace MurakamiOhtsukiOkada

variable (N : ℕ) [NeZero N] {m : ℕ}

/-- The Gauss sum of `(-1)` at the root of unity is the conjugate of that of `(1)`. -/
theorem gaussSum_neg_one_eq_conj :
    gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) =
      conj (gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)) := by
  rw [gaussSum_one_eq, gaussSum_neg_one_eq, map_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [map_zpow₀, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one root_pow_two_mul
    (by simp [NeZero.ne N])), _root_.inv_zpow, ← _root_.zpow_neg]
  ring_nf

/-- The Gauss sum of `(1)` at the root of unity has modulus `√N`. -/
theorem norm_gaussSum_one :
    ‖gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)‖ = Real.sqrt N := by
  have h := congrArg (‖·‖) (gaussSum_root_one_mul_neg_one (N := N))
  simp only [norm_mul, gaussSum_neg_one_eq_conj, Complex.norm_conj, Complex.norm_natCast] at h
  rw [← h, Real.sqrt_mul_self (norm_nonneg _)]

/-- **Normalisation by phase and modulus.** Let `g` be the Gauss sum of the matrix `(1)`, whose
modulus is `√N`, and let `A` be an integer matrix of size `m` with `p` positive and `n` negative
eigenvalues. The Gauss sum of `A` normalised by inertia is `(g / √N) ^ (n - p) * √N ^ (-m) * G(A)`
times `√N ^ (m - p - n)`. -/
theorem normalisedGaussSum_eq_mul_phase (A : Matrix (Fin m) (Fin m) ℤ) {g : ℂ} {p n : ℕ}
    (hg : g = gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ))
    (hp : p = (A.map (Int.cast : ℤ → ℝ)).posInertia)
    (hn : n = (A.map (Int.cast : ℤ → ℝ)).negInertia) :
    normalisedGaussSum N (root N) A = (Real.sqrt N : ℂ) ^ ((m : ℤ) - p - n) *
      ((g / (Real.sqrt N : ℂ)) ^ ((n : ℤ) - p) * (Real.sqrt N : ℂ) ^ (-(m : ℤ)) *
        gaussSum N (root N) A) := by
  subst hg hp hn
  have hg := gaussSum_root_one_ne_zero (N := N)
  have hr : (Real.sqrt N : ℂ) ≠ 0 := by simp [NeZero.ne N]
  have hc : gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) =
      (Real.sqrt N : ℂ) ^ 2 / gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    rw [gaussSum_neg_one_eq_conj, eq_div_iff hg, mul_comm, Complex.mul_conj', norm_gaussSum_one]
  rw [normalisedGaussSum, hc]
  simp only [div_zpow, zpow_sub₀ hr, zpow_sub₀ hg, _root_.zpow_neg, zpow_natCast, div_pow]
  field_simp
  ring

/-- **Normalisation by phase and modulus of nonsingular matrices.** For a nonsingular symmetric
integer matrix `A` of size `m` with `p` positive and `n` negative eigenvalues, the Gauss sum
normalised by inertia is `(g / √N) ^ (n - p) * √N ^ (-m) * G(A)`, where `g` is the Gauss sum of the
matrix `(1)`, of modulus `√N`. -/
theorem normalisedGaussSum_eq_phase {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm)
    (hd : A.det ≠ 0) {g : ℂ} {p n : ℕ}
    (hg : g = gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ))
    (hp : p = (A.map (Int.cast : ℤ → ℝ)).posInertia)
    (hn : n = (A.map (Int.cast : ℤ → ℝ)).negInertia) :
    normalisedGaussSum N (root N) A =
      (g / (Real.sqrt N : ℂ)) ^ ((n : ℤ) - p) * (Real.sqrt N : ℂ) ^ (-(m : ℤ)) *
        gaussSum N (root N) A := by
  have h := (posInertia_add_negInertia_map_intCast_of_det_ne_zero hA hd).trans (Fintype.card_fin m)
  rw [normalisedGaussSum_eq_mul_phase N A hg hp hn, show (m : ℤ) - p - n = 0 by omega,
    _root_.zpow_zero, one_mul]

end MurakamiOhtsukiOkada
