/-
The sum over the colours of odd dimension of a cyclotomic basis element.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.CyclotomicTerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyCurl
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation

/-!
# The sum over colours of odd dimension of a basis element

At a primitive `p`-th root `ζ`, the sum over the dimensions `x = 1, 3, …, p - 2` of
`ζ ^ (f (x² - 1) / 4) [x]` times the `k`-th element of Habiro's basis is half the sum over all
residues `x / 2`, that is half the Gauss sum times `OhtsukiGauss.termValue` over `ζ - 1`.

## Main results

* `OhtsukiGauss.two_mul_colourSum`
* `OhtsukiGauss.bracketEval_evenKirbyBracket_curl`
-/

noncomputable section

open Finset CyclotomicAdic LaurentPolynomial Canon

namespace OhtsukiGauss

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- The sum over the colours `2 c`, `c < (p - 1) / 2`, of `[2c+1] ζ ^ (f c (c+1))` times the `k`-th
basis element. -/
def colourSum (f : ℤ) (k : ℕ) : ℂ :=
  ∑ c ∈ range ((p - 1) / 2), qNat (halfRoot hζ) (2 * c + 1) *
    (character hζ ((f * (c * (c + 1)) : ℤ) : ZMod p) * cyclotomicBasis (halfRoot hζ) k (2 * c))

theorem character_intCast (m : ℤ) : character hζ (m : ZMod p) = ζ ^ m := by
  have h := AddChar.map_zsmul_eq_zpow (character hζ) m 1
  rw [zsmul_eq_mul, mul_one, character_one hζ] at h
  exact h

theorem halfRoot_sq (hp2 : p ≠ 2) : ((halfRoot hζ : ℂˣ) : ℂ) ^ 2 = ζ := by
  have h := halfRoot_zpow hζ 2
  rw [Int.cast_ofNat, mul_inv_cancel₀ (Ring.two_ne_zero (ringChar_ne_two hp2)),
    character_one hζ] at h
  rw [← Units.val_pow_eq_pow_val]
  exact_mod_cast h

/-- An odd quantum integer depends on the square of the variable alone. -/
theorem qNat_odd_congr {u v : ℂˣ} (h : u ^ 2 = v ^ 2) (c : ℕ) :
    qNat u (2 * c + 1) = qNat v (2 * c + 1) := by
  refine sum_congr rfl fun j _ => ?_
  rw [show (((2 * c + 1 : ℕ) : ℤ) - 1 - 2 * j) = ((2 : ℕ) : ℤ) * ((c : ℤ) - j) by push_cast; ring,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h]

/-- The summand at the residue `x`, half the dimension. -/
def residueTerm (f : ℤ) (k : ℕ) (x : ZMod p) : ℂ :=
  character hζ ((f : ZMod p) * x ^ 2) * (brace hζ x *
    ∏ i ∈ range (2 * k + 1), brace hζ (x + (((k : ℤ) - i : ℤ) : ZMod p) * 2⁻¹))

theorem residueTerm_zero (f : ℤ) (k : ℕ) : residueTerm hζ f k 0 = 0 := by
  simp [residueTerm, brace]

theorem residueTerm_neg (f : ℤ) (k : ℕ) (x : ZMod p) :
    residueTerm hζ f k (-x) = residueTerm hζ f k x := by
  have hb : ∀ y : ZMod p, brace hζ (-y) = -brace hζ y := fun y => by simp [brace]
  rw [residueTerm, residueTerm, neg_sq, hb,
    ← prod_range_reflect (fun i => brace hζ (x + (((k : ℤ) - i : ℤ) : ZMod p) * 2⁻¹)) (2 * k + 1)]
  have hpt : ∀ i ∈ range (2 * k + 1), brace hζ (-x + (((k : ℤ) - i : ℤ) : ZMod p) * 2⁻¹) =
      -brace hζ (x + (((k : ℤ) - ((2 * k + 1 - 1 - i : ℕ) : ℕ) : ℤ) : ZMod p) * 2⁻¹) := fun i hi => by
    have hi' := mem_range.1 hi
    rw [← hb]
    congr 1
    rw [show ((k : ℤ) - ((2 * k + 1 - 1 - i : ℕ) : ℤ)) = -((k : ℤ) - i) by omega]
    push_cast
    ring
  rw [prod_congr rfl hpt, prod_neg, card_range, Odd.neg_one_pow ⟨k, rfl⟩]
  ring

theorem sum_residueTerm (hp2 : p ≠ 2) (f : ℤ) (k : ℕ) :
    ∑ x, residueTerm hζ f k x =
      2 * ∑ c ∈ range ((p - 1) / 2), residueTerm hζ f k ((c : ZMod p) + 2⁻¹) := by
  obtain ⟨M, hM⟩ := hp.out.odd_of_ne_two hp2
  set Φ : ℕ → ℂ := fun c => residueTerm hζ f k ((c : ZMod p) + 2⁻¹)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have hsum : ∑ x, residueTerm hζ f k x = ∑ c ∈ range p, Φ c := by
    rw [← Equiv.sum_comp (Equiv.addRight (2⁻¹ : ZMod p)) (residueTerm hζ f k)]
    refine sum_bij' (fun x _ => x.val) (fun c _ => (c : ZMod p)) (fun x _ => mem_range.2 x.val_lt)
      (fun c _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
      (fun c hc => ZMod.val_natCast_of_lt (mem_range.1 hc)) fun x _ => ?_
    simp [Φ]
  have hp0 : ((2 * M + 1 : ℕ) : ZMod p) = 0 := by rw [← hM]; exact ZMod.natCast_self p
  have hrefl : ∀ c, c < M → Φ (2 * M - c) = Φ c := fun c hc => by
    simp only [Φ]
    rw [← residueTerm_neg hζ f k ((c : ZMod p) + 2⁻¹), Nat.cast_sub (by omega)]
    congr 1
    push_cast at hp0 ⊢
    field_simp
    linear_combination 2 * hp0
  have hmid : Φ M = 0 := by
    simp only [Φ]
    rw [show (M : ZMod p) + 2⁻¹ = 0 by push_cast at hp0; field_simp; linear_combination hp0,
      residueTerm_zero]
  rw [hsum, hM, show (2 * M + 1 - 1) / 2 = M by omega, show 2 * M + 1 = M + 1 + M by omega,
    sum_range_add, sum_range_succ, hmid, add_zero, ← sum_range_reflect (fun c => Φ (M + 1 + c)) M,
    sum_congr rfl fun c hc => show Φ (M + 1 + (M - 1 - c)) = Φ c by
      rw [show M + 1 + (M - 1 - c) = 2 * M - c by have := mem_range.1 hc; omega,
        hrefl c (mem_range.1 hc)]]
  ring

/-- The denominator `{1} {2k+1}_{2k+1}` does not vanish for `2 k + 1 < p`. -/
theorem termDenominator_ne_zero (hp2 : p ≠ 2) {k : ℕ} (hk : 2 * k + 1 < p) :
    qBrace (halfRoot hζ) 1 * qBraceProd (halfRoot hζ) (2 * k + 1 : ℕ) (2 * k + 1) ≠ 0 := by
  have h : ∀ j : ℕ, 0 < j → j < p → qBrace (halfRoot hζ) (j : ℤ) ≠ 0 := fun j h0 hj => by
    rw [qBrace_halfRoot]
    exact brace_ne_zero hζ hp2 (mul_ne_zero (by exact_mod_cast natCast_ne_zero h0 hj)
      (inv_ne_zero (Ring.two_ne_zero (ringChar_ne_two hp2))))
  rw [qBraceProd_natCast hζ _ _ le_rfl]
  exact mul_ne_zero (by simpa using h 1 one_pos hp.out.one_lt) (prod_ne_zero_iff.2 fun j hj =>
    h _ (by have := mem_range.1 hj; omega) (by omega))

/-- Twice the colour sum times `ζ - 1` is the Gauss sum times the term value. -/
theorem two_mul_colourSum (hp2 : p ≠ 2) {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) {k : ℕ}
    (hk : 2 * k + 1 < p) :
    2 * colourSum hζ f k * (ζ - 1) =
      (∑ x, character hζ ((f : ZMod p) * x ^ 2)) * termValue hζ f k := by
  have hG := sum_addChar_sq_ne_zero hζ hp2 (f := (f : ZMod p))
    (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  set v := halfRoot hζ
  set Dk := qBrace v 1 * qBraceProd v (2 * k + 1 : ℕ) (2 * k + 1) with hDk
  have hD : Dk ≠ 0 := termDenominator_ne_zero hζ hp2 hk
  set e : ZMod p := ((-(f : ℚ) / 4 : ℚ) : ZMod p)
  have he : e = -(f : ZMod p) * 2⁻¹ * 2⁻¹ := by
    have h := Rat.cast_mul_of_ne_zero (α := ZMod p) (p := ((-f : ℤ) : ℚ) / 2)
      (q := ((1 : ℤ) : ℚ) / 2) (natCast_den_ne_zero (isPIntegral_half hp2 (-f)))
      (natCast_den_ne_zero (isPIntegral_half hp2 1))
    rw [cast_half hp2, cast_half hp2,
      show ((-f : ℤ) : ℚ) / 2 * (((1 : ℤ) : ℚ) / 2) = -(f : ℚ) / 4 by push_cast; ring] at h
    simpa [e] using h
  have hterm : ∀ c : ℕ, qNat v (2 * c + 1) * (character hζ ((f * (c * (c + 1)) : ℤ) : ZMod p) *
      cyclotomicBasis v k (2 * c)) * Dk =
      character hζ e * residueTerm hζ f k ((c : ZMod p) + 2⁻¹) * qBraceProd v k k := fun c => by
    have hq : qBrace v 1 * qNat v (2 * c + 1) = brace hζ ((c : ZMod p) + 2⁻¹) := by
      rw [show qBrace v 1 = qBrace v ((1 : ℕ) : ℤ) from rfl, qBrace_natCast, qNat_one, mul_one,
        ← qBrace_natCast, qBrace_halfRoot]
      congr 1
      push_cast
      field_simp
    have hb : qBinom v (2 * c + k + 1) (2 * k + 1) *
        qBraceProd v (2 * k + 1 : ℕ) (2 * k + 1) =
        ∏ i ∈ range (2 * k + 1),
          brace hζ ((c : ZMod p) + 2⁻¹ + (((k : ℤ) - i : ℤ) : ZMod p) * 2⁻¹) := by
      rw [← qBraceProd_eq_qBinom_mul]
      refine prod_congr rfl fun i _ => ?_
      rw [qBrace_halfRoot]
      congr 1
      push_cast
      field_simp
      ring
    have hexp : character hζ ((f * (c * (c + 1)) : ℤ) : ZMod p) =
        character hζ e * character hζ ((f : ZMod p) * ((c : ZMod p) + 2⁻¹) ^ 2) := by
      rw [← AddChar.map_add_eq_mul, he]
      congr 1
      push_cast
      field_simp
      ring
    rw [residueTerm, ← hb, ← hq, hexp, hDk, cyclotomicBasis]
    ring
  have hsum : colourSum hζ f k * Dk = character hζ e * qBraceProd v k k *
      ∑ c ∈ range ((p - 1) / 2), residueTerm hζ f k ((c : ZMod p) + 2⁻¹) := by
    rw [colourSum, sum_mul, mul_sum]
    exact sum_congr rfl fun c _ => by rw [hterm c]; ring
  have hT : transformValue hζ f k * ∑ x, character hζ ((f : ZMod p) * x ^ 2) =
      2 * ∑ c ∈ range ((p - 1) / 2), residueTerm hζ f k ((c : ZMod p) + 2⁻¹) := by
    rw [transformValue, div_mul_cancel₀ _ hG, ← sum_residueTerm hζ hp2]
    rfl
  rw [termValue,
    show qBrace (halfRoot hζ) 1 * qBraceProd (halfRoot hζ) (2 * k + 1 : ℕ) (2 * k + 1) = Dk from rfl,
    show character hζ ((-(f : ℚ) / 4 : ℚ) : ZMod p) = character hζ e from rfl,
    show qBraceProd (halfRoot hζ) (k : ℤ) k = qBraceProd v (k : ℤ) k from rfl]
  clear_value Dk e v
  field_simp
  linear_combination (2 * (ζ - 1)) * hsum -
    (character hζ e * qBraceProd v k k * (ζ - 1)) * hT

theorem cyclotomicBasis_zero_eq (v : ℂˣ) (n : ℕ) : cyclotomicBasis v 0 n = qNat v (n + 1) := by
  simpa [cyclotomicBasis, qNat_one] using qNat_mul_qBinom v (n + 1) 0

variable {a : ℂˣ} (ha : (a : ℂ) ^ 4 = ζ)

include ha in
theorem sq_sq_eq (hp2 : p ≠ 2) : (a ^ 2) ^ 2 = halfRoot hζ ^ 2 := by
  ext
  rw [← pow_mul]
  simpa [halfRoot_sq hζ hp2] using ha

include ha in
theorem bracketEval_unknotColourValue_two_mul (hp2 : p ≠ 2) (c : ℕ) :
    bracketEval a (unknotColourValue (2 * c)) = qNat (halfRoot hζ) (2 * c + 1) := by
  rw [unknotColourValue_eq, map_mul, map_pow, map_neg, map_one, pow_mul, neg_one_sq, one_pow,
    one_mul, ← qNat_odd_congr (sq_sq_eq hζ ha hp2)]
  exact_mod_cast bracketEval_bracketQInt a (2 * c + 1)

include ha in
/-- The unknot with framing `1` in the colours of odd dimension. -/
theorem bracketEval_evenKirbyBracket_curl (hp2 : p ≠ 2) :
    bracketEval a (LinkDiagram.curl.evenKirbyBracket p) = colourSum hζ 1 0 := by
  classical
  have := LinkDiagram.curl_subsingleton
  let _ : Unique LinkDiagram.curl.Component := uniqueOfSubsingleton
    (LinkDiagram.curl.componentAt (⟨0, by decide⟩, true))
  rw [LinkDiagram.evenKirbyBracket, map_sum, colourSum, ← Fin.sum_univ_eq_sum_range,
    ← (Equiv.funUnique LinkDiagram.curl.Component (Fin ((p - 1) / 2))).symm.sum_comp]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_symm_apply, uniqueElim_const]
  rw [show (fun _ : LinkDiagram.curl.Component => 2 * (((c : ℕ) : ℤ))) =
      fun _ => (((2 * (c : ℕ)) : ℕ) : ℤ) from funext fun _ => by push_cast; rfl,
    LinkDiagram.coloredBracket_curl, cyclotomicBasis_zero_eq, Int.negOnePow_even _ (by simp),
    map_mul, map_mul, map_mul, Units.val_one, map_one, map_one, one_mul, bracketEval_T,
    bracketEval_unknotColourValue_two_mul hζ ha hp2, show character hζ (((1 : ℤ) * (((c : ℕ) : ℤ) * (((c : ℕ) : ℤ) + 1)) : ℤ) : ZMod p) =
      ((a : ℂ) ^ 4) ^ ((1 : ℤ) * (((c : ℕ) : ℤ) * (((c : ℕ) : ℤ) + 1))) from
      (character_intCast hζ _).trans (by rw [ha]),
    ← zpow_natCast (a : ℂ) 4, ← zpow_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [show ((4 : ℕ) : ℤ) * (1 * (((c : ℕ) : ℤ) * (((c : ℕ) : ℤ) + 1))) =
    2 * ((c : ℕ) : ℤ) * (2 * ((c : ℕ) : ℤ)) + 2 * (2 * ((c : ℕ) : ℤ)) by push_cast; ring]

include ha in
/-- The unknot with framing `-1` in the colours of odd dimension. -/
theorem bracketEval_evenKirbyBracket_curl_mirror (hp2 : p ≠ 2) :
    bracketEval a (LinkDiagram.curl.mirror.evenKirbyBracket p) = colourSum hζ (-1) 0 := by
  have ha' : ((a⁻¹ : ℂˣ) : ℂ) ^ 4 = ζ⁻¹ := by rw [Units.val_inv_eq_inv_val, inv_pow, ha]
  rw [LinkDiagram.evenKirbyBracket_mirror, bracketEval_invert,
    bracketEval_evenKirbyBracket_curl hζ.inv ha' hp2, colourSum, colourSum]
  have hh : halfRoot hζ.inv ^ 2 = (halfRoot hζ)⁻¹ ^ 2 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, halfRoot_sq hζ.inv hp2,
      Units.val_inv_eq_inv_val, inv_pow, halfRoot_sq hζ hp2]
  refine sum_congr rfl fun c _ => ?_
  rw [cyclotomicBasis_zero_eq, cyclotomicBasis_zero_eq, qNat_odd_congr hh, qNat_inv,
    character_intCast, character_intCast, inv_zpow']
  ring_nf

end OhtsukiGauss
