/-
From the torsion identity to the affine equation of least squares.
-/
import Canon.Lemmas.FloerApplications.LensSpace.AffineShift.Classes
import Canon.Lemmas.FloerApplications.LensSpace.AffineShift.Torsion
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The affine equation of least squares

If the Alexander polynomial modulo `t^p - 1` satisfies the torsion identity of a lens space
`L(p, q)` with the class `k`, and `Γ` is what the surgery formula of the Walker invariant gives,
then the least squares of a linear lattice with numerator `p` and denominator `q` are, along an
affine map of the classes with slope `1 / k`, those of a surgery of slope `p` with the folded
torsion as torsion numbers.  The unit of the torsion identity is `-1` by the least squares modulo
eight, and the additive constant is fixed by the sum over the classes.

## Main results

* `FarFloer.LensSpace.exists_affine_leastSquare_eq`: the equation.
-/

open Finset Greene

open scoped LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

/-- The sum of `(2 i - c)²` over an initial segment. -/
theorem sum_range_two_mul_sub_sq (n : ℕ) (c : ℚ) :
    ∑ i ∈ range n, (2 * (i : ℚ) - c) ^ 2 =
      n * (2 * ((n : ℚ) - 1) * (2 * n - 1) / 3 - 2 * c * (n - 1) + c ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The Dedekind sum with first argument one. -/
theorem dedekindSum_one (p : ℕ) (hp : 2 ≤ p) :
    (p : ℚ) * dedekindSum 1 p = ((p : ℚ) - 1) * (p - 2) / 12 := by
  have h := leastSquare_one_sub [(p : ℤ)] (by simpa using hp)
  have hc : classRep (p : ℤ) 1 (1 - (p : ℤ) - 1) = -(p : ℤ) := by
    rw [classRep, show 1 - (p : ℤ) - 1 + (p + 1 - 1) = 0 by ring, Int.zero_emod]
    ring
  simp only [num_cons, num_nil, den_nil, den_cons, leastSquare, hc, List.length_singleton,
    mul_one, sub_zero, Int.toNat_natCast] at h
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  push_cast at h
  field_simp at h
  linarith

variable {p : ℕ} [NeZero p]

/-- The second difference of `(2 i - p)² / p` on the classes. -/
theorem secondDifference_sq_val (hp : 2 ≤ p) (x : ZMod p) :
    (2 * ((x - 1).val : ℚ) - p) ^ 2 / p + (2 * ((x + 1).val : ℚ) - p) ^ 2 / p -
        2 * ((2 * (x.val : ℚ) - p) ^ 2 / p) = 8 / p - if x = 0 then 8 else 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h1 := val_add_one (x - 1)
  have h2 := val_add_one x
  rw [sub_add_cancel] at h1
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, ZMod.val_zero, Nat.cast_zero] at h1
    have : ((0 : ZMod p) + 1) ≠ 0 := by
      rw [zero_add]
      intro e
      have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 p).1 (by simpa using e))
      omega
    rw [if_neg this, ZMod.val_zero, Nat.cast_zero] at h2
    rw [if_pos rfl, ZMod.val_zero, Nat.cast_zero, h2,
      show ((0 - 1 : ZMod p).val : ℚ) = p - 1 by linarith]
    field_simp
    ring
  · rw [if_neg hx] at h1
    rw [if_neg hx]
    by_cases hx1 : x + 1 = 0
    · rw [if_pos hx1, hx1, ZMod.val_zero, Nat.cast_zero] at h2
      rw [hx1, ZMod.val_zero, Nat.cast_zero, show ((x - 1).val : ℚ) = p - 2 by linarith,
        show ((x.val : ℕ) : ℚ) = p - 1 by linarith]
      field_simp
      ring
    · rw [if_neg hx1] at h2
      rw [h2, show ((x - 1).val : ℚ) = x.val - 1 by linarith]
      field_simp
      ring

/-- A function on the classes whose second difference vanishes is constant. -/
theorem apply_eq_of_secondDifference {f : ZMod p → ℚ}
    (h : ∀ x, f (x - 1) + f (x + 1) - 2 * f x = 0) : ∀ x, f x = f 0 :=
  apply_eq_of_mixed_difference (c := 1) (d := 1) (c' := 1) (d' := 1) (one_mul 1) (one_mul 1)
    fun x => by
      have := h (x + 1)
      rw [add_sub_cancel_right] at this
      linarith

/-- The value at one is the sum of the coefficients. -/
theorem coeff_sum_eq_eval₂_one (f : ℤ[T;T⁻¹]) :
    f.coeff.sum (fun _ a => a) = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, ← hf, ← hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl]
  | C_mul_T n a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    simp

/-- **The affine equation of least squares.** -/
theorem exists_affine_leastSquare_eq (hp : 2 ≤ p) {q k : ℤ} (hk : (p : ℤ) ∣ q * k ^ 2 + 1)
    {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : num l = p)
    (hden : den l ≡ q [ZMOD p]) {Δ : ℤ[T;T⁻¹]} (hsymm : LaurentPolynomial.invert Δ = Δ)
    (hone : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1)
    (hid : ∃ (η : ℤˣ) (j : ZMod p), AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ *
        (AddMonoidAlgebra.single (k : ZMod p) 1 - 1) *
        (AddMonoidAlgebra.single ((q * k : ℤ) : ZMod p) 1 - 1) =
      (η : ℤ) • (AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) ^ 2))
    (hΓ : Casson.IsWalkerInvariant.gamma Δ =
      (p : ℚ) * (dedekindSum q p + dedekindSum 1 p)) :
    ∃ a φ₀ : ℤ, a * k ≡ 1 [ZMOD p] ∧ ∀ i : ℕ, i ≤ p →
      leastSquare l (1 - p - den l + 2 * (φ₀ + a * i)) =
        l.length + 1 + 8 * (foldedTorsion Δ p i : ℚ) - (2 * (i : ℚ) - p) ^ 2 / p := by
  obtain ⟨η, j, hid⟩ := hid
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hsymm' : ∀ s, Δ.coeff (-s) = Δ.coeff s := fun s => by
    conv_rhs => rw [← hsymm, LaurentPolynomial.invert_apply]
  have hone' : Δ.coeff.sum (fun _ a => a) = 1 := (coeff_sum_eq_eval₂_one Δ).trans hone
  -- the classes
  set kk := (k : ZMod p) with hkk
  set d := (den l : ZMod p) with hd
  set aa : ZMod p := -(d * kk) with haa
  have hdq : d = (q : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ _).2 hden
  have hdk : d * kk * kk = -1 := by
    rw [hdq, hkk]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hk
    push_cast at this
    linear_combination this
  have hak : aa * kk = 1 := by rw [haa]; linear_combination -hdk
  have hadk : aa * (d * kk) = d := by linear_combination d * hak
  have haq : (-(kk * kk)) * d = 1 := by linear_combination -hdk
  -- the functions on the classes
  let G : ZMod p → ℚ := fun x =>
    (l.length : ℚ) + 1 + 8 * (foldedTorsionClass Δ p x : ℚ) - (2 * (x.val : ℚ) - p) ^ 2 / p
  let φ₀ : ZMod p := d - aa * (j + 1)
  let K : ZMod p → ℚ := fun x => classSquare l (φ₀ + aa * x)
  let D : ZMod p → ℤ := fun x =>
    (AddMonoidAlgebra.mapDomain (Int.cast : ℤ → ZMod p) Δ).coeff x
  let P : (ZMod p → ℚ) → ZMod p → ℚ := fun f x =>
    f (x - kk - d * kk) - f (x - kk) - f (x - d * kk) + f x
  have hG2 : ∀ x, G (x - 1) + G (x + 1) - 2 * G x = 8 * (D x : ℚ) - 8 / p := by
    intro x
    have h1 := secondDifference_sq_val hp x
    have h2 := congrArg (fun t : ℤ => (t : ℚ))
      (secondDifference_foldedTorsionClass p hsymm' hone' x)
    simp only [G, D]
    split_ifs at h1 h2 <;> push_cast at h2 <;> linarith
  have hPD : ∀ x, P (fun y => (D y : ℚ)) x = ((η : ℤ) : ℚ) *
      ((if x = j + 2 then 1 else 0) - 2 * (if x = j + 1 then 1 else 0) +
        if x = j then 1 else 0) := by
    intro x
    have h := congrArg (fun f : AddMonoidAlgebra ℤ (ZMod p) => ((f.coeff x : ℤ) : ℚ)) hid
    have e : ∀ (f : AddMonoidAlgebra ℤ (ZMod p)) (u v : ZMod p),
        f * (AddMonoidAlgebra.single u 1 - 1) * (AddMonoidAlgebra.single v 1 - 1) =
          f * AddMonoidAlgebra.single (u + v) 1 - f * AddMonoidAlgebra.single u 1 -
            f * AddMonoidAlgebra.single v 1 + f := fun f u v => by
      rw [show AddMonoidAlgebra.single (u + v) (1 : ℤ) =
        AddMonoidAlgebra.single u 1 * AddMonoidAlgebra.single v 1 by simp]
      ring
    rw [e, show AddMonoidAlgebra.single j (1 : ℤ) * (AddMonoidAlgebra.single 1 1 - 1) ^ 2 =
      AddMonoidAlgebra.single j 1 * (AddMonoidAlgebra.single 1 1 - 1) *
        (AddMonoidAlgebra.single 1 1 - 1) by ring, e, Int.cast_mul q k, ← hdq, ← hkk] at h
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_mul_single_apply, mul_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, ← sub_eq_add_neg] at h
    push_cast at h
    simp only [P, D, sub_sub]
    simp only [eq_sub_iff_add_eq, @eq_comm _ _ x] at h
    rw [show j + 2 = j + (1 + 1) by ring]
    linear_combination h
  -- the equation of `G`
  have hPG : ∀ x, P G x = 8 * ((η : ℤ) : ℚ) * ((if x = j + 1 then 1 else 0) - 1 / p) := by
    let f : ZMod p → ℚ := fun x => P G x - 8 * ((η : ℤ) : ℚ) * (if x = j + 1 then 1 else 0)
    have hf : ∀ x, f (x - 1) + f (x + 1) - 2 * f x = 0 := fun x => by
      have h0 := hPD x
      have h1 := hG2 (x - kk - d * kk)
      have h2 := hG2 (x - kk)
      have h3 := hG2 (x - d * kk)
      have h4 := hG2 x
      simp only [f, P] at h0 ⊢
      simp only [sub_eq_iff_eq_add (a := x), add_assoc, one_add_one_eq_two, add_left_inj]
      simp only [show x - 1 - kk = x - kk - 1 by ring, show x + 1 - kk = x - kk + 1 by ring,
        show x - 1 - d * kk = x - d * kk - 1 by ring, show x + 1 - d * kk = x - d * kk + 1 by ring,
        show x - kk - 1 - d * kk = x - kk - d * kk - 1 by ring,
        show x - kk + 1 - d * kk = x - kk - d * kk + 1 by ring]
      linear_combination h1 - h2 - h3 + h4 + 8 * h0
    have hsum : ∑ x, f x = -(8 * ((η : ℤ) : ℚ)) := by
      have hs : ∀ c : ZMod p, ∑ x, G (x - c) = ∑ x, G x := fun c =>
        Equiv.sum_comp (Equiv.subRight c) G
      simp only [f, P, sum_sub_distrib, sum_add_distrib, sub_sub, hs, ← mul_sum,
        Finset.sum_ite_eq', mem_univ, if_true]
      ring
    intro x
    have hc := apply_eq_of_secondDifference hf
    rw [sum_congr rfl (fun y _ => hc y), sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have := hc x
    simp only [f] at this hsum ⊢
    field_simp
    linear_combination (p : ℚ) * this + hsum
  -- the equation of `K`
  have hPK : ∀ x, P K x = 8 / p - 8 * if x = j + 1 then 1 else 0 := by
    intro x
    set y := φ₀ + aa * x - 1 - d with hy
    have h := classSquare_mixed_difference hl hnum y
    have hiff : y + 1 = 0 ↔ x = j + 1 := by
      constructor
      · intro e
        have e' : aa * x = aa * (j + 1) := by linear_combination e
        have := congrArg (kk * ·) e'
        simpa [← mul_assoc, mul_comm kk aa, hak] using this
      · intro e
        simp only [hy, φ₀, e]
        ring
    simp only [P, K]
    rw [← hd] at h
    rw [show φ₀ + aa * (x - kk - d * kk) = y by rw [hy]; linear_combination -hak - hadk,
      show φ₀ + aa * (x - kk) = y + d by rw [hy]; linear_combination -hak,
      show φ₀ + aa * (x - d * kk) = y + 1 by rw [hy]; linear_combination -hadk,
      show φ₀ + aa * x = y + 1 + d by rw [hy]; ring]
    by_cases hx : x = j + 1
    · rw [if_pos (hiff.2 hx)] at h
      rw [if_pos hx]
      linarith
    · rw [if_neg (fun e => hx (hiff.1 e))] at h
      rw [if_neg hx]
      linarith
  have hconst : ∀ x, G x + ((η : ℤ) : ℚ) * K x = G 0 + ((η : ℤ) : ℚ) * K 0 := by
    refine apply_eq_of_mixed_difference (c := kk) (d := d * kk) (c' := aa) (d' := -kk)
      hak (by linear_combination -hdk) (f := fun x => G x + ((η : ℤ) : ℚ) * K x) fun x => ?_
    have h1 := hPG (x + kk + d * kk)
    have h2 := hPK (x + kk + d * kk)
    simp only [P, add_sub_cancel_right, show x + kk + d * kk - kk = x + d * kk by ring,
      show x + d * kk - d * kk = x by ring] at h1 h2 ⊢
    linear_combination h1 + ((η : ℤ) : ℚ) * h2
  -- the two sums agree
  have hsumK : ∀ c, ∑ x, K (x + c) = (p : ℚ) * l.length + 4 * p * dedekindSum q p := fun c => by
    rw [show ∑ x, K (x + c) = ∑ x, K x from Equiv.sum_comp (Equiv.addRight c) K]
    simp only [K]
    rw [show ∑ x, classSquare l (φ₀ + aa * x) = ∑ x : ZMod p, classSquare l x from
      Equiv.sum_comp ((Units.mulLeft ⟨aa, kk, hak, by rw [mul_comm]; exact hak⟩).trans
        (Equiv.addLeft φ₀)) (classSquare l), sum_classSquare hl hnum, dedekindSum_congr hden]
  have hsumG : ∑ x, G x = (p : ℚ) * l.length + 4 * p * dedekindSum q p := by
    have hF := two_mul_sum_foldedTorsionClass p hsymm' hone'
    rw [hΓ] at hF
    have hq : ∑ x : ZMod p, (2 * (x.val : ℚ) - p) ^ 2 / p = ((p : ℚ) ^ 2 + 2) / 3 := by
      rw [← sum_div, sum_nbij' (t := range p) (g := fun i : ℕ => (2 * (i : ℚ) - p) ^ 2)
        (fun x : ZMod p => x.val) (fun i : ℕ => (i : ZMod p))
        (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun i _ => mem_univ _)
        (fun x _ => ZMod.natCast_zmod_val x)
        (fun i hi => ZMod.val_natCast_of_lt (mem_range.1 hi)) (fun x _ => rfl),
        sum_range_two_mul_sub_sq]
      field_simp
      ring
    simp only [G, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, ← mul_sum, hq, mul_one]
    have := dedekindSum_one p hp
    linear_combination 4 * hF + 4 * this
  -- the sign
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, G x = K (x + c) := by
    rcases Int.units_eq_one_or η with rfl | rfl
    · rcases (show p = 2 ∨ 3 ≤ p by omega) with rfl | hp3
      · refine ⟨1, fun x => ?_⟩
        have h0 : ∀ y, K y + K (y + 1) = ∑ z, K (z + 0) := fun y => by
          have e : ∀ z : ZMod 2, z = y ∨ z = y + 1 := by revert y; decide
          have hne : y ≠ y + 1 := by revert y; decide
          rw [show (Finset.univ : Finset (ZMod 2)) = {y, y + 1} by
            ext z; simpa using e z, sum_pair hne, add_zero, add_zero]
        simp only [Units.val_one, Int.cast_one, one_mul] at hconst
        have h2 : ∑ z, (G z + K (z + 0)) = 2 * (G 0 + K 0) := by
          simp only [add_zero, hconst, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            Nat.cast_ofNat]
        rw [sum_add_distrib, hsumG, hsumK] at h2
        have := hconst x
        have h0x := h0 x
        rw [hsumK] at h0x
        linarith
      · exfalso
        simp only [Units.val_one, Int.cast_one, one_mul] at hconst
        -- compare the second differences modulo eight
        set x₀ := 1 - kk * φ₀ with hx₀
        set b := (-(kk * kk) * aa).val with hb
        have hbd : d * (b : ZMod p) = aa := by
          rw [hb, ZMod.natCast_zmod_val]; linear_combination aa * haq
        have hz : φ₀ + aa * (x₀ - 1) = 0 := by rw [hx₀]; linear_combination -φ₀ * hak
        have hK0 : K (x₀ - 1) = classSquare l (0 : ZMod p) := by simp only [K, hz]
        obtain ⟨r₁, hr₁⟩ := exists_classSquare_den_mul hl hnum b
        obtain ⟨r₂, hr₂⟩ := exists_classSquare_den_mul hl hnum (2 * b)
        rw [← hd] at hr₁ hr₂
        have hK1 : K x₀ = classSquare l (d * (b : ZMod p)) := by
          simp only [K, hbd]
          congr 1
          linear_combination hz
        have hK2 : K (x₀ + 1) = classSquare l (d * ((2 * b : ℕ) : ZMod p)) := by
          simp only [K, Nat.cast_mul, Nat.cast_ofNat]
          congr 1
          linear_combination hz - 2 * hbd
        rw [← hK1] at hr₁
        rw [← hK2] at hr₂
        have h := hG2 x₀
        push_cast at hr₁ hr₂
        have hdvd : (p : ℤ) ∣ den l * b * b - 1 := by
          refine ⟨-(D x₀ + r₂ - 2 * r₁), ?_⟩
          qify
          have e1 := hconst (x₀ - 1)
          have e2 := hconst x₀
          have e3 := hconst (x₀ + 1)
          rw [hK0] at e1
          field_simp at hr₁ hr₂ h
          linear_combination (-1 / 8 : ℚ) * h + ((p : ℚ) / 8) * (e1 + e3 - 2 * e2) -
            (1 / 8 : ℚ) * hr₂ + (1 / 4 : ℚ) * hr₁
        have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
        push_cast at e
        rw [← hd] at e
        have hb' : (b : ZMod p) = -(kk * kk) * aa := by rw [hb, ZMod.natCast_zmod_val]
        have hneg : d * (b : ZMod p) * b + 1 = 0 := by
          rw [hbd, hb']
          linear_combination (-(aa * kk) - 1) * hak
        have h2 : ((2 : ℕ) : ZMod p) = 0 := by
          push_cast
          linear_combination hneg - e
        rw [ZMod.natCast_eq_zero_iff] at h2
        have := Nat.le_of_dvd (by norm_num) h2
        omega
    · refine ⟨0, fun x => ?_⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        ← sub_eq_add_neg] at hconst
      have h2 : ∑ z, (G z - K (z + 0)) = (p : ℚ) * (G 0 - K 0) := by
        simp only [add_zero, hconst, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      rw [sum_sub_distrib, hsumG, hsumK, sub_self] at h2
      have h3 := (mul_eq_zero.1 h2.symm).resolve_left hp0
      rw [add_zero]
      linarith [hconst x]
  refine ⟨-(den l * k), (φ₀ + aa * c).val, ?_, fun i hi => ?_⟩
  · refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ?_
    push_cast
    rw [← hd, ← hkk, ← haa]
    exact hak
  · have h := hc (i : ZMod p)
    simp only [G, K] at h
    rw [show φ₀ + aa * ((i : ZMod p) + c) =
      ((((φ₀ + aa * c).val : ℤ) + -(den l * k) * i : ℤ) : ZMod p) by
        push_cast
        rw [ZMod.natCast_zmod_val, ← hd, ← hkk, ← haa]
        ring, classSquare_intCast hnum, hnum] at h
    rw [← h, show (i : ZMod p) = ((i : ℤ) : ZMod p) from (Int.cast_natCast i).symm,
      foldedTorsionClass_intCast]
    rcases hi.lt_or_eq with hi | rfl
    · rw [Int.cast_natCast, ZMod.val_natCast_of_lt hi]
    · simp
      ring

end FarFloer.LensSpace
