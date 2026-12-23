/-
The coloured bracket of the closed braid of the Borromean rings at `exp (πi / r)`.
-/
import Canon.Bridge.Proofs.TuraevViro.BorromeanStateSum
import Canon.Bridge.Proofs.WRT.OddColourIntegral
import Canon.Lemmas.VolumeConjecture.BorromeanSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The coloured bracket of the Borromean rings

At `a = exp (πi / r)`, `r` odd, the brace `{k}` of `v = a²` is `2i sin (2πk / r)`, and in the
dimensions below `r / 2` no divisor in Habiro's sum vanishes. So the bracket of the closure of
`(σ₁⁻¹ σ₂)³` in these colours is the real sum `borromeanSum`, up to sign.

## Main results

* `Canon.Borromean.axisEquiv`: the three components of the closed braid.
* `Canon.Borromean.norm_bracketEval_coloredBracket`: the value of the bracket.
-/

noncomputable section

open Finset Real

namespace Canon.Borromean

open BraidWord BraidGroup RankOneBridge

variable {r : ℕ} {a : ℂˣ}

/-- At `a = exp (πi / r)` the brace of `a²` is `2i` times a sine. -/
theorem qBrace_sq_of_eq_exp (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (k : ℤ) :
    qBrace (a ^ 2) k = 2 * Complex.I * (Real.sin (k * (2 * π / r)) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, qBrace, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ha, ← Complex.exp_nat_mul,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- A falling product of braces is a product of sines over an interval. -/
theorem qBraceProd_sq_of_eq_exp (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (m : ℕ) :
    ∀ k : ℕ, k ≤ m + 1 → qBraceProd (a ^ 2) (m : ℤ) k =
      (2 * Complex.I) ^ k * ((∏ l ∈ Icc (m + 1 - k) m, Real.sin (l * (2 * π / r)) : ℝ) : ℂ)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [qBraceProd_succ, qBraceProd_sq_of_eq_exp ha m k (by omega), qBrace_sq_of_eq_exp ha,
      show m + 1 - (k + 1) = m - k by omega, show m + 1 - k = m - k + 1 by omega,
      ← Finset.insert_Icc_add_one_left_eq_Icc (show m - k ≤ m by omega),
      prod_insert (by simp), Complex.ofReal_mul,
      show ((m : ℤ) - k : ℤ) = ((m - k : ℕ) : ℤ) by omega]
    push_cast
    ring

/-- No sine between `0` and the odd level vanishes. -/
theorem sin_mul_two_pi_div_ne_zero (hodd : Odd r) {l : ℕ} (hl : 0 < l) (hlr : l < r) :
    Real.sin (l * (2 * π / r)) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (z : ℝ) * r = 2 * l := by
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    calc (z : ℝ) * r * π = z * π * r := by ring
      _ = l * (2 * π / r) * r := by rw [hz]
      _ = 2 * l * π := by field_simp
  have h2' : z * (r : ℤ) = 2 * (l : ℤ) := by exact_mod_cast h2
  have hz0 : 0 < z := by nlinarith
  have hz1 : z < 2 := by nlinarith
  obtain ⟨t, rfl⟩ := hodd
  obtain rfl : z = 1 := by omega
  push_cast at h2'
  omega

/-- Habiro's basis element at `a = exp (πi / r)` is a quotient of products of sines. -/
theorem cyclotomicBasis_mul_of_eq_exp (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) {j N : ℕ}
    (hN : 0 < N) :
    cyclotomicBasis (a ^ 2) j (N - 1) * ((2 * Complex.I) ^ (j + 1) *
        ((∏ l ∈ Icc (j + 1) (2 * j + 1), Real.sin (l * (2 * π / r)) : ℝ) : ℂ)) =
      (2 * Complex.I) ^ (2 * j + 1) *
        ((∏ l ∈ Icc (N - j) (N + j), Real.sin (l * (2 * π / r)) : ℝ) : ℂ) := by
  rcases lt_or_ge j N with hj | hj
  · have h := qBraceProd_eq_qBinom_mul (a ^ 2) (N - 1 + j + 1) (2 * j + 1)
    rw [show qBraceProd (a ^ 2) ((2 * j + 1 : ℕ) : ℤ) (2 * j + 1) =
        qBraceProd (a ^ 2) ((2 * j + 1 : ℕ) : ℤ) (j + 1) * qBraceProd (a ^ 2) (j : ℤ) j by
      rw [show 2 * j + 1 = j + 1 + j by ring, qBraceProd_add]
      congr 2
      push_cast
      ring] at h
    rw [qBraceProd_sq_of_eq_exp ha _ (2 * j + 1) (by omega),
      qBraceProd_sq_of_eq_exp ha _ (j + 1) (by omega),
      show N - 1 + j + 1 + 1 - (2 * j + 1) = N - j by omega,
      show N - 1 + j + 1 = N + j by omega,
      show 2 * j + 1 + 1 - (j + 1) = j + 1 by omega] at h
    rw [h, cyclotomicBasis, show N - 1 + j + 1 = N + j by omega]
    ring
  · rw [cyclotomicBasis_eq_zero_of_lt _ (show N - 1 < j by omega),
      prod_eq_zero (i := 0) (mem_Icc.2 ⟨(Nat.sub_eq_zero_of_le hj).le, Nat.zero_le _⟩) (by simp)]
    simp

/-- Habiro's summand at `a = exp (πi / r)` is the real one. -/
theorem habiroTerm_of_eq_exp (hr : 3 ≤ r) (hodd : Odd r)
    (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i)
    {j : ℕ} (hj : j < n 0) (hjr : 2 * j + 1 < r) :
    (-1) ^ j * qBraceProd (a ^ 2) ((n 0 : ℤ) + j) (2 * j + 1) *
        cyclotomicBasis (a ^ 2) j (n 1 - 1) * cyclotomicBasis (a ^ 2) j (n 2 - 1) =
      (VolumeConjecture.borromeanTerm r n j : ℂ) * qBrace (a ^ 2) 1 := by
  set P : Fin 3 → ℝ := fun i => ∏ l ∈ Icc (n i - j) (n i + j), Real.sin (l * (2 * π / r)) with hP
  set D : ℝ := ∏ l ∈ Icc (j + 1) (2 * j + 1), Real.sin (l * (2 * π / r)) with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.2 fun l hl => by
    have := mem_Icc.1 hl
    exact sin_mul_two_pi_div_ne_zero hodd (by omega) (by omega)
  have hs : Real.sin (2 * π / r) ≠ 0 := by
    simpa using sin_mul_two_pi_div_ne_zero hodd one_pos (by omega)
  have h0 : qBraceProd (a ^ 2) ((n 0 : ℤ) + j) (2 * j + 1) =
      (2 * Complex.I) ^ (2 * j + 1) * (P 0 : ℂ) := by
    rw [show (n 0 : ℤ) + j = ((n 0 + j : ℕ) : ℤ) by push_cast; ring,
      qBraceProd_sq_of_eq_exp ha _ _ (by omega),
      show n 0 + j + 1 - (2 * j + 1) = n 0 - j by omega]
  have h1 := cyclotomicBasis_mul_of_eq_exp ha (j := j) (hn 1)
  have h2 := cyclotomicBasis_mul_of_eq_exp ha (j := j) (hn 2)
  rw [← hD] at h1 h2
  have hB : (-16 : ℂ) ^ j = (-1) ^ j * (2 * Complex.I) ^ (4 * j) := by
    rw [pow_mul, mul_pow, Complex.I_pow_four, ← mul_pow]
    norm_num
  have hT : (VolumeConjecture.borromeanTerm r n j : ℂ) * ((D : ℂ) ^ 2 *
      (Real.sin (2 * π / r) : ℂ)) = (-16) ^ j * ((P 0 : ℂ) * P 1 * P 2) := by
    simp only [VolumeConjecture.borromeanTerm, Fin.prod_univ_three, ← hD]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hD0) hs)]
    simp [hP]
  have hD' : (2 * Complex.I) ^ (j + 1) * (D : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      (Complex.ofReal_ne_zero.2 hD0)
  refine mul_right_cancel₀ (mul_ne_zero hD' hD') ?_
  rw [qBrace_sq_of_eq_exp ha, Int.cast_one, one_mul, h0]
  calc (-1 : ℂ) ^ j * ((2 * Complex.I) ^ (2 * j + 1) * (P 0 : ℂ)) *
        cyclotomicBasis (a ^ 2) j (n 1 - 1) * cyclotomicBasis (a ^ 2) j (n 2 - 1) *
        ((2 * Complex.I) ^ (j + 1) * (D : ℂ) * ((2 * Complex.I) ^ (j + 1) * (D : ℂ))) =
      (-1 : ℂ) ^ j * ((2 * Complex.I) ^ (2 * j + 1) * (P 0 : ℂ)) *
        (cyclotomicBasis (a ^ 2) j (n 1 - 1) * ((2 * Complex.I) ^ (j + 1) * (D : ℂ))) *
        (cyclotomicBasis (a ^ 2) j (n 2 - 1) * ((2 * Complex.I) ^ (j + 1) * (D : ℂ))) := by ring
    _ = (2 * Complex.I) ^ (2 * j + 3) * ((-16) ^ j * ((P 0 : ℂ) * P 1 * P 2)) := by
      rw [h1, h2, hB]
      simp only [hP]
      ring
    _ = _ := by
      rw [← hT]
      ring

theorem isTouched_word (p : Fin 3) : IsTouched word p := by
  fin_cases p
  exacts [⟨⟨0, by decide⟩, by decide⟩, ⟨⟨0, by decide⟩, by decide⟩,
    ⟨⟨1, by decide⟩, by decide⟩]

theorem isAscending_word : IsAscending word := by
  rintro (_ | ⟨y, a⟩) x b h
  · simp only [List.nil_append, word, List.cons.injEq] at h
    exact Or.inl (by rw [← h.1]; rfl)
  · simp only [List.cons_append, word, List.cons.injEq] at h
    exact Or.inr ⟨y, List.mem_cons_self, by rw [← h.1]; have := x.1.isLt; omega⟩

/-- The components of the closed braid are those of its three positions. -/
def axisEquiv : Fin 3 ≃ word.closureDiagram.Component :=
  Equiv.ofBijective (axisComponent isTouched_word)
    ⟨fun p q h => (Equiv.Perm.sameCycle_one.1 (by
        rw [← show toPerm (ofWord word) = 1 from Equiv.ext toPerm_word]
        exact (axisComponent_eq_iff isTouched_word).1 h)),
      LinkDiagram.axisComponent_surjective isTouched_word⟩

/-- **The coloured bracket of the Borromean rings** at `exp (πi / r)`, up to sign. -/
theorem norm_bracketEval_coloredBracket (hr : 3 ≤ r) (hodd : Odd r)
    (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (n : word.closureDiagram.Component → ℕ)
    (hn : ∀ i, 1 ≤ n i ∧ n i ≤ (r - 1) / 2) :
    ‖bracketEval a (word.closureDiagram.coloredBracket fun i => (n i : ℤ) - 1)‖ =
      |VolumeConjecture.borromeanSum r (n ∘ axisEquiv)| := by
  classical
  have hsign : ‖bracketEval a (word.closureDiagram.coloredBracket fun i => (n i : ℤ) - 1)‖ =
      ‖bracketEval a (word.closureDiagram.framedColoredJones n)‖ := by
    rw [LinkDiagram.framedColoredJones, map_mul, norm_mul, bracketEval,
      LaurentPolynomial.eval₂_C]
    rcases Int.units_eq_one_or
      (∏ i, (((n i : ℤ) - 1) * (word.closureDiagram.selfWrithe i + 1)).negOnePow) with h | h <;>
      have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h <;>
      simp only [Units.coe_prod] at h' <;> simp [h']
  rw [hsign, framedColoredJones_eq_braidValue isTouched_word (by norm_num) isAscending_word n,
    map_braidValue]
  have hu : Units.map (bracketEval a : LaurentPolynomial ℤ →* ℂ) laurentVariable = a :=
    Units.ext (by simp [laurentVariable, bracketEval_T])
  rw [hu]
  have h := qBrace_one_mul_braidValue a (axisComponent isTouched_word) n
    (fun p => (hn _).1)
  have hq : qBrace (a ^ 2) 1 ≠ 0 := by
    rw [qBrace_sq_of_eq_exp ha]
    have := sin_mul_two_pi_div_ne_zero hodd one_pos (show 1 < r by omega)
    simp only [Nat.cast_one] at this
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 (by simpa using this))
  have hval : braidValue a word (axisComponent isTouched_word) n =
      (VolumeConjecture.borromeanSum r (n ∘ axisEquiv) : ℂ) := by
    refine mul_left_cancel₀ hq (h.trans ?_)
    rw [VolumeConjecture.borromeanSum, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < n (axisComponent isTouched_word 0) := mem_range.1 hj
    have := (hn (axisComponent isTouched_word 0)).2
    exact (habiroTerm_of_eq_exp hr hodd ha (n ∘ axisEquiv) (fun p => (hn _).1) hj'
      (by obtain ⟨t, rfl⟩ := hodd; omega)).trans (mul_comm _ _)
  rw [hval, Complex.norm_real, Real.norm_eq_abs]

end Canon.Borromean

end
