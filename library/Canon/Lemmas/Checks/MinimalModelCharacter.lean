import Canon.QuantumModular.PeriodicSign
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The characters of the minimal models

Hikami and Kirillov write the character of an irreducible module of the Virasoro minimal model
`M(s, t)`, which is a difference of two theta series over the integers, as the quotient of one
series over the natural numbers with periodic signs by the Dedekind `η`-function. Here this
identity is proved for the signs `QuantumModular.minimalModelSign`, together with the phase of the
series under the translation of the upper half-plane by one.
-/

namespace Checks.MinimalModelCharacter

open Complex QuantumModular

open scoped Real

/-- The central charge of the minimal model `M(s, t)`. -/
noncomputable def centralCharge (s t : ℕ) : ℂ := 1 - 6 * ((s : ℂ) - t) ^ 2 / (s * t)

/-- The conformal weight of the label `(a, b)`. -/
noncomputable def conformalWeight (s t a b : ℕ) : ℂ :=
  (((a : ℂ) * t - b * s) ^ 2 - ((s : ℂ) - t) ^ 2) / (4 * s * t)

/-- The character of the irreducible module of the label `(a, b)` at the point `τ` of the upper
half-plane, by the formula of Rocha-Caridi. -/
noncomputable def character (s t a b : ℕ) (τ : ℂ) : ℂ :=
  exp (2 * π * I * τ * (conformalWeight s t a b - centralCharge s t / 24)) /
      (∏' j : ℕ, (1 - exp (2 * π * I * τ) ^ (j + 1))) *
    ∑' k : ℤ, exp (2 * π * I * τ * (s * t * (k : ℂ) ^ 2)) *
      (exp (2 * π * I * τ * (k * (a * t - b * s))) -
        exp (2 * π * I * τ * (k * (a * t + b * s) + a * b)))

/-- The series with periodic signs. -/
noncomputable def signSeries (s t a b : ℕ) (τ : ℂ) : ℂ :=
  ∑' k : ℕ, (minimalModelSign s t a b k : ℂ) *
    exp (2 * π * I * τ * ((k : ℂ) ^ 2 / (4 * s * t)))

/-- A sum over a residue class is a sum over the integers. -/
theorem hasSum_residue {F : ℤ → ℂ} (hF : Summable F) {N : ℤ} (hN : N ≠ 0) (r : ℤ) :
    HasSum (fun n => if n ≡ r [ZMOD N] then F n else 0) (∑' k : ℤ, F (N * k + r)) := by
  have hinj : Function.Injective fun k : ℤ => N * k + r := fun x y h => by
    simpa [hN] using h
  have hsupp : Function.support (fun n => if n ≡ r [ZMOD N] then F n else 0) ⊆
      Set.range fun k : ℤ => N * k + r := by
    intro n hn
    rw [Function.mem_support] at hn
    by_cases h : n ≡ r [ZMOD N]
    · obtain ⟨k, hk⟩ := h.symm.dvd
      exact ⟨k, by simp only; linear_combination -hk⟩
    · exact absurd (if_neg h) hn
  have heq : ∀ k : ℤ, (if N * k + r ≡ r [ZMOD N] then F (N * k + r) else 0) = F (N * k + r) :=
    fun k => if_pos (Int.modEq_iff_dvd.2 ⟨-k, by ring⟩)
  rw [← hinj.hasSum_iff fun x hx => by
    by_contra h
    exact hx (hsupp h)]
  simp only [Function.comp_def, heq]
  exact (hF.comp_injective hinj).hasSum

/-- The sign is even. -/
theorem minimalModelSign_neg (s t a b : ℕ) (n : ℤ) :
    minimalModelSign s t a b (-n) = minimalModelSign s t a b n := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Units.val_neg, neg_mul_neg]
  refine if_congr ?_ rfl rfl
  rw [← Int.neg_modEq_neg, neg_neg]
  ring_nf

/-- The sign vanishes at zero for coprime moduli and a label in the range. -/
theorem minimalModelSign_zero {s t a b : ℕ} (hst : s.Coprime t) (ha : 0 < a) (has : a < s) :
    minimalModelSign s t a b 0 = 0 := by
  refine Finset.sum_eq_zero fun e _ => if_neg fun h => ?_
  have h1 : (s : ℤ) ∣ e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ) :=
    (Dvd.intro (2 * t : ℤ) (by ring)).trans (Int.modEq_zero_iff_dvd.1 h.symm)
  have h2 : (s : ℤ) ∣ e.1 * (a * t : ℕ) :=
    (dvd_add_left (Dvd.intro_left (e.2 * b : ℤ) (by push_cast; ring))).1 h1
  have h3 : (s : ℤ) ∣ (a * t : ℕ) := (Units.dvd_mul_left.1 h2)
  have h4 : s ∣ a := hst.dvd_of_dvd_mul_right (by exact_mod_cast h3)
  exact absurd (Nat.le_of_dvd ha h4) (by omega)

/-- **The series with periodic signs is a difference of two theta series**, for every even
summable function in place of the Gaussian. -/
theorem tsum_minimalModelSign {s t a b : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : s.Coprime t)
    (ha : 0 < a) (has : a < s) {F : ℤ → ℂ} (hF : Summable F) (heven : ∀ n, F (-n) = F n) :
    ∑' k : ℕ, (minimalModelSign s t a b k : ℂ) * F k =
      ∑' k : ℤ, F (2 * s * t * k + (a * t - b * s)) -
        ∑' k : ℤ, F (2 * s * t * k + (a * t + b * s)) := by
  have hN : (2 * s * t : ℤ) ≠ 0 := by positivity
  set A : ℤ → ℂ := fun r => ∑' k : ℤ, F (2 * s * t * k + r) with hA
  have hAneg : ∀ r, A (-r) = A r := fun r => by
    simp only [hA]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [← heven, Equiv.neg_apply]
    congr 1
    ring
  have h1 : HasSum (fun n : ℤ => (minimalModelSign s t a b n : ℂ) * F n)
      (∑ e : ℤˣ × ℤˣ, ((-((e.1 * e.2 : ℤˣ) : ℤ) : ℤ) : ℂ) *
        A (e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ))) := by
    have h2 := hasSum_sum (s := Finset.univ) fun (e : ℤˣ × ℤˣ) _ =>
      (hasSum_residue hF hN (e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ))).mul_left
        ((-((e.1 * e.2 : ℤˣ) : ℤ) : ℤ) : ℂ)
    refine h2.congr_fun fun n => ?_
    rw [minimalModelSign, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have h3 := h1.nat_add_neg
  simp only [minimalModelSign_neg, heven, minimalModelSign_zero hst ha has, Int.cast_zero,
    zero_mul, add_zero, ← two_mul] at h3
  have h4 := (h3.mul_left (2⁻¹ : ℂ)).tsum_eq
  simp only [inv_mul_cancel_left₀ (two_ne_zero' ℂ)] at h4
  have hunits : ∀ f : ℤˣ → ℂ, ∑ u, f u = f 1 + f (-1) := fun f => by
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  have e1 : A (-(a * t : ℕ) + (b * s : ℕ)) = A (a * t - b * s) := by
    rw [← hAneg]
    congr 1
    push_cast
    ring
  have e2 : A (-(a * t : ℕ) + -(b * s : ℕ)) = A (a * t + b * s) := by
    rw [← hAneg]
    congr 1
    push_cast
    ring
  have e3 : A ((a * t : ℕ) + -(b * s : ℕ)) = A (a * t - b * s) := by
    congr 1
  rw [h4, Fintype.sum_prod_type, hunits, hunits, hunits]
  simp only [Units.val_one, Units.val_neg, one_mul, mul_one, neg_mul, mul_neg, neg_neg, e1, e2, e3,
    Int.cast_neg, Int.cast_one]
  push_cast
  ring

/-- The exponentials of the theta series are summable in the upper half-plane. -/
theorem summable_exp {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ => exp (2 * π * I * τ * ((n : ℂ) ^ 2 / (4 * s * t))) := by
  have hst : (0 : ℝ) < 2 * s * t := by positivity
  have him : 0 < (τ / ((2 * s * t : ℝ) : ℂ)).im := by
    rw [Complex.div_ofReal_im]
    exact div_pos hτ hst
  refine ((summable_jacobiTheta₂_term_iff 0 _).2 him).congr fun n => ?_
  have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [jacobiTheta₂_term]
  congr 1
  push_cast
  field_simp
  ring

/-- **The character of the minimal model** is the series with periodic signs, divided by the
Dedekind `η`-function. -/
theorem character_eq {s t a b : ℕ} (ht : 0 < t) (hst : s.Coprime t) (ha : 0 < a) (has : a < s)
    {τ : ℂ} (hτ : 0 < τ.im) :
    character s t a b τ = signSeries s t a b τ / ModularForm.eta τ := by
  have hs : 0 < s := ha.trans has
  have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN : (2 * s * t : ℤ) ≠ 0 := by positivity
  set F : ℤ → ℂ := fun n => exp (2 * π * I * τ * ((n : ℂ) ^ 2 / (4 * s * t))) with hF
  have hsum : Summable F := summable_exp hs ht hτ
  have hinj : ∀ r : ℤ, Function.Injective fun k : ℤ => 2 * s * t * k + r := fun r x y h => by
    simpa [hN] using h
  have hseries : signSeries s t a b τ = exp (2 * π * I * τ * ((a * t - b * s) ^ 2 / (4 * s * t))) *
      ∑' k : ℤ, exp (2 * π * I * τ * (s * t * (k : ℂ) ^ 2)) *
        (exp (2 * π * I * τ * (k * (a * t - b * s))) -
          exp (2 * π * I * τ * (k * (a * t + b * s) + a * b))) := by
    have h3 := tsum_minimalModelSign (b := b) hs ht hst ha has hsum fun n => by simp [hF]
    have h4 : signSeries s t a b τ = ∑' k : ℕ, (minimalModelSign s t a b k : ℂ) * F k := by
      simp [signSeries, hF]
    have h5 := (hsum.comp_injective (hinj (a * t - b * s))).tsum_sub
      (hsum.comp_injective (hinj (a * t + b * s)))
    simp only [Function.comp_apply] at h5
    rw [h4, h3, ← h5, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hF]
    rw [mul_sub, mul_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have hweight : exp (2 * π * I * τ * (conformalWeight s t a b - centralCharge s t / 24)) =
      exp (2 * π * I * τ * ((a * t - b * s) ^ 2 / (4 * s * t))) / exp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_sub, conformalWeight, centralCharge]
    congr 1
    field_simp
    ring
  have heta : ModularForm.eta τ =
      exp (2 * π * I * τ / 24) * ∏' j : ℕ, (1 - exp (2 * π * I * τ) ^ (j + 1)) := by
    simp only [ModularForm.eta, ModularForm.eta_q_eq_pow, Function.Periodic.qParam]
    norm_num
  rw [character, hseries, hweight, heta]
  ring

/-- The sign lives on numbers whose square is that of `a t - b s` modulo `4 s t`. -/
theorem sq_modEq_of_minimalModelSign_ne_zero {s t a b : ℕ} {n : ℤ}
    (h : minimalModelSign s t a b n ≠ 0) :
    (4 * s * t : ℤ) ∣ n ^ 2 - (a * t - b * s) ^ 2 := by
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hn : n ≡ e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ) [ZMOD 2 * s * t] := by
    by_contra hn
    exact he (if_neg hn)
  obtain ⟨d, hd⟩ := hn.symm.dvd
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (e.1 : ℤ) * e.2 + 1 = 2 * u := by
    rcases Int.units_eq_one_or e.1 with h1 | h1 <;> rcases Int.units_eq_one_or e.2 with h2 | h2 <;>
      simp only [h1, h2]
    exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩]
  have h1 : (e.1 : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or e.1 with h1 | h1 <;> simp [h1]
  have h2 : (e.2 : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or e.2 with h1 | h1 <;> simp [h1]
  have hn' : n = e.1 * (a * t) + e.2 * (b * s) + 2 * s * t * d := by
    push_cast at hd
    linear_combination hd
  refine ⟨s * t * d ^ 2 + d * (e.1 * (a * t) + e.2 * (b * s)) + u * a * b, ?_⟩
  rw [hn']
  linear_combination (a * t : ℤ) ^ 2 * h1 + (b * s : ℤ) ^ 2 * h2 + (2 * a * b * s * t : ℤ) * hu

/-- **The phase of the series under the translation of the upper half-plane by one.** -/
theorem signSeries_add_one {s t a b : ℕ} (hs : 0 < s) (ht : 0 < t) (τ : ℂ) :
    signSeries s t a b (τ + 1) =
      exp (π * I * ((a * t - b * s) ^ 2 / (2 * s * t))) * signSeries s t a b τ := by
  have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [signSeries, signSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  by_cases h : minimalModelSign s t a b k = 0
  · simp [h]
  obtain ⟨d, hd⟩ := sq_modEq_of_minimalModelSign_ne_zero h
  have hk : (k : ℂ) ^ 2 = (a * t - b * s) ^ 2 + 4 * s * t * d := by
    have h3 : ((k : ℤ) ^ 2 : ℤ) = (a * t - b * s) ^ 2 + 4 * s * t * d := by linear_combination hd
    exact_mod_cast h3
  rw [mul_left_comm]
  congr 1
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨d, ?_⟩
  rw [hk]
  field_simp
  ring

end Checks.MinimalModelCharacter
