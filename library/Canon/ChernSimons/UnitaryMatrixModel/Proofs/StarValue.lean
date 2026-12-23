/-
The sum over the colours of the centre of a star of chains coloured by U(N).
-/
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.AlternantChain
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The centre of a star of chains

For pairwise coprime `p m` the residues of the kernels of the chains are absorbed in the colours of
the centre, which then run over a period `l P` instead of `l`.  What is left at a point `x` is the
Gaussian `exp (-πi (∑ q / p - b) |x|² / l)` times the product over the pairs of the quotient of the
sines of `π (x j - x i) / (l p m)` by a power of that of `π (x j - x i) / l`.

## Main definitions

* `ChernSimons.starSummand`: what is left at a point.

## Main results

* `ChernSimons.sum_center_eq_sum_starSummand`: the sum over the colours of the centre.
-/

noncomputable section

open Finset Canon Matrix

namespace ChernSimons

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- The Weyl denominator of `U(N)` at the level: the pairing of a colour with the half sum. -/
def weylSineProd (l : ℕ) (p : ℤ) (x : Fin N → ℚ) : ℂ :=
  ∏ i, ∏ j ∈ Ioi i, (-2 * Complex.I) * Complex.sin (Real.pi * ((x j - x i : ℚ) : ℂ) / (l * p))

/-- The summand at a point of the period `l P`. -/
def starSummand (l : ℕ) (p q : ι → ℤ) (b : ℤ) (k : ℕ) (x : Fin N → ℚ) : ℂ :=
  (∏ i, expPiI (-((∑ m, (q m : ℚ) / p m - b) * x i ^ 2) / l)) *
    (∏ m, weylSineProd l (p m) x) / weylSineProd l 1 x ^ k

/-- The exponential at an integer is its sign. -/
theorem expPiI_intCast (n : ℤ) : expPiI (n : ℚ) = (-1 : ℂ) ^ n := by
  rw [expPiI_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The Weyl denominator changes by a sign under translations by multiples of the level. -/
theorem weylSineProd_add_mul {l : ℕ} (hl : 0 < l) (x : Fin N → ℚ) (T : Fin N → ℤ) :
    weylSineProd l 1 (fun i => x i + l * T i) =
      expPiI ((((N : ℤ) - 1) * ∑ i, T i : ℤ) : ℚ) * weylSineProd l 1 x := by
  have hpair : ∀ i j : Fin N,
      (-2 * Complex.I) * Complex.sin
          (Real.pi * (((x j + l * T j) - (x i + l * T i) : ℚ) : ℂ) / (l * ((1 : ℤ) : ℂ))) =
        expPiI ((T i + T j : ℤ) : ℚ) * ((-2 * Complex.I) *
          Complex.sin (Real.pi * ((x j - x i : ℚ) : ℂ) / (l * ((1 : ℤ) : ℂ)))) := fun i j => by
    have h : expPiI ((T i + T j : ℤ) : ℚ) = expPiI ((T j - T i : ℤ) : ℚ) :=
      expPiI_eq_of_sub (T i) (by push_cast; ring)
    have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
    rw [h, expPiI_intCast, show (Real.pi : ℂ) * (((x j + l * T j) - (x i + l * T i) : ℚ) : ℂ) /
        (l * ((1 : ℤ) : ℂ)) = Real.pi * ((x j - x i : ℚ) : ℂ) / (l * ((1 : ℤ) : ℂ)) +
          ((T j - T i : ℤ) : ℂ) * Real.pi by
        push_cast; field_simp; ring, Complex.sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow]
    ring
  simp only [weylSineProd, hpair, prod_mul_distrib, prod_expPiI]
  congr 2
  have e : ∀ f : Fin N → ℂ, ∑ i, ∑ j ∈ Ioi i, (f i + f j) = ((N : ℂ) - 1) * ∑ i, f i :=
    SinhGaussian.sum_pairs_add
  refine Rat.cast_injective (α := ℂ) ?_
  push_cast
  exact e fun i => (T i : ℂ)

/-- The summands of the determinant of a kernel repeat with the period `p` in the residues. -/
theorem det_wave_periodic {l : ℕ} (hl : 0 < l) {p q ε d : ℤ} (hp : p ≠ 0)
    (hI : Even (p * ε + q * d + l * p * q + ((N : ℤ) - 1))) (c : Fin N → ℚ)
    (hc : ∀ i, ∃ e : ℤ, c i * 2 = e ∧ Even (e + d)) (n n' : Fin N → ℤ)
    (hn : ∀ i, p ∣ n i - n' i) :
    (∏ i, expPiI ((ε * n i : ℤ) : ℚ)) *
        (Matrix.of fun i j => chainWave l p q (rootHalf j) (c i - l * n i)).det =
      (∏ i, expPiI ((ε * n' i : ℤ) : ℚ)) *
        (Matrix.of fun i j => chainWave l p q (rootHalf j) (c i - l * n' i)).det := by
  refine Eq.trans (det_mul_column (fun i => expPiI ((ε * n i : ℤ) : ℚ))
    (Matrix.of fun i j => chainWave l p q (rootHalf j) (c i - l * n i))).symm (Eq.trans ?_
      (det_mul_column (fun i => expPiI ((ε * n' i : ℤ) : ℚ))
        (Matrix.of fun i j => chainWave l p q (rootHalf j) (c i - l * n' i))))
  congr 1
  ext i j
  simp only [of_apply, chainWave, ← AddChar.map_add_eq_mul]
  obtain ⟨t, ht⟩ := hn i
  obtain ⟨e, he, v, hv⟩ := hc i
  obtain ⟨u, hu⟩ := hI
  have hn' : n i = n' i + p * t := by linarith
  obtain ⟨w, hw⟩ := Int.even_mul_pred_self t
  refine expPiI_eq_of_sub (t * (u - (N : ℤ) + 1 + (j : ℤ)) + q * t * (v - d - l * n' i) -
    q * l * p * t - q * l * p * w) ?_
  have hu' : (p : ℚ) * ε + q * d + l * p * q + ((N : ℚ) - 1) = u + u := by exact_mod_cast hu
  have hv' : (e : ℚ) + d = v + v := by exact_mod_cast hv
  have hw' : (t : ℚ) * (t - 1) = w + w := by exact_mod_cast hw
  rw [hn', rootHalf]
  push_cast
  field_simp
  linear_combination ((l : ℚ) * p * t) * hu' + ((l : ℚ) * p * q * t) * hv' -
    ((l : ℚ) ^ 2 * p ^ 2 * q) * hw' + ((l : ℚ) * p * q * t) * he

/-- **The colours of the centre absorb the residues of the chains.** -/
theorem prod_det_chainKernel_eq_sum {l : ℕ} (hl : 0 < l) (p q ε : ι → ℤ) {d : ℤ}
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun m m' => IsCoprime (p m) (p m'))
    (hI : ∀ m, Even (p m * ε m + q m * d + l * p m * q m + ((N : ℤ) - 1))) (c : Fin N → ℚ)
    (hc : ∀ i, ∃ e : ℤ, c i * 2 = e ∧ Even (e + d)) :
    ∏ m, (Matrix.of fun i j => chainKernel l (p m) (q m) (ε m) (rootHalf j) (c i)).det =
      ∑ T : Fin N → Fin (∏ m, (p m).natAbs), ∏ m,
        (∏ i, expPiI ((ε m * -((T i : ℕ) : ℤ) : ℤ) : ℚ)) * (Matrix.of fun i j =>
          chainWave l (p m) (q m) (rootHalf j) (c i - l * (-((T i : ℕ) : ℤ) : ℤ))).det := by
  classical
  have : ∀ m, NeZero (p m).natAbs := fun m => ⟨Int.natAbs_ne_zero.2 (hp m)⟩
  simp only [det_chainKernel]
  rw [Fintype.prod_sum]
  set P := ∏ m, (p m).natAbs with hP
  let Φ : (Fin N → Fin P) → (m : ι) → Fin N → Fin (p m).natAbs := fun T m i =>
    ⟨((-((T i : ℕ) : ℤ)) % ((p m).natAbs : ℤ)).toNat, by
      have h0 : (0 : ℤ) < (p m).natAbs := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (hp m))
      have := Int.emod_lt_of_pos (-((T i : ℕ) : ℤ)) h0
      have := Int.emod_nonneg (-((T i : ℕ) : ℤ)) h0.ne'
      omega⟩
  have hΦ : ∀ T m i, p m ∣ ((Φ T m i : ℕ) : ℤ) - -((T i : ℕ) : ℤ) := fun T m i => by
    have h0 : ((p m).natAbs : ℤ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 (hp m)
    rw [← Int.natAbs_dvd]
    simp only [Φ, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
    exact ⟨-((-((T i : ℕ) : ℤ)) / ((p m).natAbs : ℤ)), by
      rw [Int.emod_def]; ring⟩
  have hbij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun T T' h => funext fun i => Fin.ext ?_, ?_⟩
    · have hd : (∏ m, p m) ∣ ((T i : ℕ) : ℤ) - (T' i : ℕ) := by
        refine Finset.prod_dvd_of_coprime (fun m _ m' _ hne => hcop hne) fun m _ => ?_
        have h1 := hΦ T m i
        have h2 := hΦ T' m i
        rw [h] at h1
        have := dvd_sub h1 h2
        simpa using this
      have hPn : (∏ m, p m).natAbs = P := map_prod Int.natAbsHom p univ
      rw [← Int.natAbs_dvd, hPn] at hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by
        rw [abs_lt]; have := (T i).isLt; have := (T' i).isLt; omega)
      omega
    · simp [hP, prod_pow]
  rw [← hbij.sum_comp]
  refine sum_congr rfl fun T _ => prod_congr rfl fun m _ => ?_
  have := det_wave_periodic (N := N) hl (hp m) (hI m) c hc
    (fun i => ((Φ T m i : ℕ) : ℤ)) (fun i => -((T i : ℕ) : ℤ)) fun i => hΦ T m i
  push_cast at this ⊢
  exact this

/-- **The sum over the colours of the centre.** -/
theorem sum_center_eq_sum_starSummand {l : ℕ} (hl : 0 < l) (p q ε : ι → ℤ) {b d : ℤ} {k : ℕ}
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun m m' => IsCoprime (p m) (p m'))
    (hI : ∀ m, Even (p m * ε m + q m * d + l * p m * q m + ((N : ℤ) - 1)))
    (hc : Even (b * (d + l) + ∑ m, ε m - k * ((N : ℤ) - 1))) :
    ∑ u : Fin N → Fin l with Function.Injective u,
        (∏ i, expPiI ((b : ℚ) * (((u i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
          (∏ m, (Matrix.of fun i j => chainKernel l (p m) (q m) (ε m) (rootHalf j)
            (((u i : ℕ) : ℚ) + d / 2)).det) /
          weylSineProd l 1 (fun i => ((u i : ℕ) : ℚ) + d / 2) ^ k =
      ∑ v : Fin N → Fin ((∏ m, (p m).natAbs) * l) with
          (∀ i j, i ≠ j → ¬ (l : ℤ) ∣ (v i : ℕ) - (v j : ℕ)),
        starSummand l p q b k fun i => ((v i : ℕ) : ℚ) + d / 2 := by
  classical
  set P := ∏ m, (p m).natAbs
  have hterm : ∀ (u : Fin N → Fin l) (T : Fin N → Fin P),
      (∏ i, expPiI ((b : ℚ) * (((u i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
          (∏ m, (∏ i, expPiI ((ε m * -((T i : ℕ) : ℤ) : ℤ) : ℚ)) * (Matrix.of fun i j =>
            chainWave l (p m) (q m) (rootHalf j)
              (((u i : ℕ) : ℚ) + d / 2 - l * (-((T i : ℕ) : ℤ) : ℤ))).det) /
          weylSineProd l 1 (fun i => ((u i : ℕ) : ℚ) + d / 2) ^ k =
        starSummand l p q b k
          fun i => (((u i : ℕ) + l * (T i : ℕ) : ℕ) : ℚ) + d / 2 := by
    intro u T
    set x : Fin N → ℚ := fun i => (((u i : ℕ) + l * (T i : ℕ) : ℕ) : ℚ) + d / 2 with hx
    have hc' : (fun i => ((u i : ℕ) : ℚ) + d / 2) = fun i => x i + l * (-((T i : ℕ) : ℤ) : ℤ) := by
      funext i; simp only [hx]; push_cast; ring
    have hx' : ∀ i, ((u i : ℕ) : ℚ) + d / 2 - l * (-((T i : ℕ) : ℤ) : ℤ) = x i := fun i => by
      simp only [hx]; push_cast; ring
    have hdet : ∀ m, (Matrix.of fun i j => chainWave l (p m) (q m) (rootHalf j) (x i)).det =
        (∏ i, expPiI (-((q m : ℚ) * x i ^ 2) / (l * p m))) * weylSineProd l (p m) x := fun m => by
      rw [det_chainWave_centred, weylSineProd]
    simp only [hx', hdet]
    rw [hc', weylSineProd_add_mul hl, mul_pow, ← div_div, starSummand]
    congr 1
    rw [prod_mul_distrib, prod_mul_distrib, ← mul_assoc, ← mul_assoc,
      mul_comm _ (∏ m, weylSineProd l (p m) x), mul_comm _ (∏ m, weylSineProd l (p m) x),
      mul_div_assoc]
    congr 1
    simp only [prod_expPiI, ← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, div_eq_mul_inv,
      ← AddChar.map_neg_eq_inv, nsmul_eq_mul]
    obtain ⟨e, he⟩ := hc
    have he' : (b : ℚ) * (d + l) + ∑ m, (ε m : ℚ) - k * ((N : ℚ) - 1) = e + e := by
      exact_mod_cast he
    choose w hw using fun i : Fin N => Int.even_mul_pred_self ((T i : ℕ) : ℤ)
    refine expPiI_eq_of_sub
      (∑ i, -(b * (u i : ℕ) * (T i : ℕ) + e * (T i : ℕ) + b * l * w i)) ?_
    push_cast
    rw [sum_comm (f := fun m (i : Fin N) => (ε m : ℚ) * -((T i : ℕ) : ℚ)),
      sum_comm (f := fun m (i : Fin N) => -((q m : ℚ) * x i ^ 2) * ((l : ℚ) * (p m : ℚ))⁻¹),
      mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e₁ : ∑ m, (ε m : ℚ) * -((T i : ℕ) : ℚ) = -((T i : ℕ) : ℚ) * ∑ m, (ε m : ℚ) := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    have e₂ : ∑ m, -((q m : ℚ) * x i ^ 2) * ((l : ℚ) * (p m : ℚ))⁻¹ =
        -(∑ m, (q m : ℚ) * (p m : ℚ)⁻¹) * x i ^ 2 * (l : ℚ)⁻¹ := by
      rw [neg_mul, neg_mul, sum_mul, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun m _ => by rw [mul_inv]; ring
    have hw' : ((T i : ℕ) : ℚ) * (((T i : ℕ) : ℚ) - 1) = w i + w i := by exact_mod_cast hw i
    have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
    rw [e₁, e₂, show x i = ((u i : ℕ) : ℚ) + l * (T i : ℕ) + d / 2 by simp [hx]]
    field_simp
    linear_combination -((T i : ℕ) : ℚ) * (4 * l) * he' - (4 * (b : ℚ) * l * l) * hw'
  -- sum over both
  have hsplit : ∀ u : Fin N → Fin l,
      (∏ i, expPiI ((b : ℚ) * (((u i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
          (∏ m, (Matrix.of fun i j => chainKernel l (p m) (q m) (ε m) (rootHalf j)
            (((u i : ℕ) : ℚ) + d / 2)).det) /
          weylSineProd l 1 (fun i => ((u i : ℕ) : ℚ) + d / 2) ^ k =
        ∑ T : Fin N → Fin P, starSummand l p q b k
          fun i => (((u i : ℕ) + l * (T i : ℕ) : ℕ) : ℚ) + d / 2 := fun u => by
    rw [prod_det_chainKernel_eq_sum hl p q ε hp hcop hI _ fun i => ⟨2 * (u i : ℕ) + d,
      by push_cast; ring, (u i : ℕ) + d, by ring⟩, mul_sum, sum_div]
    exact sum_congr rfl fun T _ => hterm u T
  simp only [hsplit]
  let e : (Fin N → Fin P) × (Fin N → Fin l) ≃ (Fin N → Fin (P * l)) :=
    (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Fin P) (fun _ => Fin l)).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)
  have he : ∀ T u i, ((e (T, u) i : Fin (P * l)) : ℕ) = (u i : ℕ) + l * (T i : ℕ) := fun T u i => by
    simp [e, finProdFinEquiv]
  rw [sum_filter, sum_filter, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hiff : ∀ T : Fin N → Fin P, Function.Injective u ↔
      ∀ i j, i ≠ j → ¬ (l : ℤ) ∣ ((e (T, u) i : ℕ) : ℤ) - (e (T, u) j : ℕ) := fun T => by
    constructor
    · intro hinj i j hij hd
      refine hij (hinj (Fin.ext ?_))
      have h2 : (l : ℤ) ∣ ((u i : ℕ) : ℤ) - (u j : ℕ) := by
        obtain ⟨c, hc⟩ := hd
        simp only [he] at hc
        push_cast at hc
        exact ⟨c - (((T i : ℕ) : ℤ) - (T j : ℕ)), by linarith⟩
      have := Int.eq_zero_of_abs_lt_dvd h2 (by
        rw [abs_lt]; have := (u i).isLt; have := (u j).isLt; omega)
      omega
    · intro h i j hij
      by_contra hne
      refine h i j hne ⟨((T i : ℕ) : ℤ) - (T j : ℕ), ?_⟩
      simp only [he, hij]; push_cast; ring
  split_ifs with hu
  · refine sum_congr rfl fun T _ => ?_
    rw [if_pos ((hiff T).1 hu)]
    simp only [he]
  · exact (sum_eq_zero fun T _ => if_neg fun h => hu ((hiff T).2 h)).symm

end ChernSimons

end
