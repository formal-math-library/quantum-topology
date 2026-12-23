/-
Brackets of surgery presentations at a square root of minus one.
-/
import Canon.Lemmas.Checks.BracketQuarterTurn
import Canon.Lemmas.LinkPoly.ChebyshevNonvanishing
import Canon.WRT.LinkTrace

/-!
# Brackets of surgery presentations at a square root of `-1`

Let `A ^ 2 = -1`.  Then a circle has the value `2`, the colour `e_n` the value `n + 1` and the twist
factor `A ^ (n ^ 2)`, and the Kauffman bracket of a coloured diagram only depends on its linking
matrix.

## Main statements

* `ComplementaryLemmas.LinkTrace.multiBracketAt_chebyshevS`: the bracket of a diagram coloured by Chebyshev
  polynomials.
* `ComplementaryLemmas.LinkTrace.traceBracket_fin_zero`: the bracket of a presentation without surgery
  components.
* `ComplementaryLemmas.LinkTrace.traceBracket_eq_zero`: in characteristic `5` and at the level `p = 10` the
  bracket of a presentation with surgery components and the trivial colour on the others vanishes.
-/

open Checks Diagram Finset LinkPoly Polynomial WRT
open scoped Matrix

namespace ComplementaryLemmas.LinkTrace

variable {F : Type*} [CommRing F] {A : Fˣ}

/-- The bracket of a diagram coloured by Chebyshev polynomials. -/
theorem multiBracketAt_chebyshevS (hA : A ^ 2 = -1) (D : PD) (o : D.Orientation)
    (j : D.Component → ℕ) :
    multiBracketAt A D (fun s => Chebyshev.S F (j s)) =
      ((A ^ ((fun s => (j s : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ fun s => (j s : ℤ)) : Fˣ) : F) *
        ∏ s, ((j s : F) + 1) := by
  have h := QuarterTurn.multiBracketAt_chebyshevS_mul (A := (-1 : Fˣ)) (u := -A) D o
    (by rw [neg_sq, hA]) j
  have h1 : multiBracketAt (-1 : Fˣ) D (fun s => Chebyshev.S F (j s)) =
      ∏ s, (-1) ^ j s * ((j s : F) + 1) := by
    have h2 := map_multiBracketAt (Int.castRingHom F) (-1 : ℤˣ) D fun s => Chebyshev.S ℤ (j s)
    rw [multiBracketAt_neg_one] at h2
    simpa [Chebyshev.S_eval_neg_two] using h2.symm
  have hinv : (-A)⁻¹ = A := inv_eq_of_mul_eq_one_right (by rw [neg_mul, ← sq, hA, neg_neg])
  rw [neg_mul_neg, mul_one, h1, zpow_neg, ← inv_zpow, hinv, prod_mul_distrib,
    prod_pow_eq_pow_sum] at h
  have hsign : ((((-1 : Fˣ) ^ ∑ s, j s : Fˣ)) : F) * (-1) ^ ∑ s, j s = 1 := by
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow, neg_mul_neg, one_mul,
      one_pow]
  rw [h, Units.val_mul]
  linear_combination ((A ^ ((fun s => (j s : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ
    fun s => (j s : ℤ)) : Fˣ) : F) * (∏ s, ((j s : F) + 1)) * hsign

/-- The twist factors. -/
theorem twistFactor_eq (hA : A ^ 2 = -1) (n : ℕ) : twistFactor A n = A ^ n ^ 2 := by
  have h4 : A ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hA, neg_one_sq]
  rw [twistFactor, ← hA, ← pow_mul, ← pow_add, show 2 * n + n * (n + 2) = n ^ 2 + 4 * n by ring,
    pow_add, pow_mul A 4, h4, one_pow, mul_one]

/-- The bracket of a presentation without surgery components. -/
theorem traceBracket_fin_zero (hA : A ^ 2 = -1) (r : ℕ) (D : PD) (o : D.Orientation) {k : ℕ}
    (lab : D.Component → Fin (0 + k)) (E : D.Component ≃ Fin k)
    (hE : ∀ s, lab s = Fin.natAdd 0 (E s)) (f : Fin (0 + k) → ℤ) (c : Fin k → ℕ)
    (B : Matrix (Fin k) (Fin k) ℤ)
    (hB : ∀ s t, B (E s) (E t) = framedLinkingMatrix D o (fun s => f (lab s)) s t) :
    traceBracket A r D o lab f c = (∏ i, (c i : F)) *
      ((A ^ ((fun i => (c i : ℤ) - 1) ⬝ᵥ B *ᵥ fun i => (c i : ℤ) - 1) : Fˣ) : F) := by
  have hcol (s : D.Component) : Fin.addCases (motive := fun _ => F[X])
      (fun _ : Fin 0 => twistedColor A (range (r - 1)) (f (lab s) - D.linking o s s))
      (fun i => bandColor A (c i) (f (lab s) - D.linking o s s)) (lab s) =
        bandColor A (c (E s)) (f (lab s) - D.linking o s s) := by
    generalize f (lab s) - D.linking o s s = m
    rw [hE, Fin.addCases_right]
  unfold traceBracket
  rw [funext hcol]
  by_cases h0 : ∃ i, c i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [prod_eq_zero (mem_univ i) (by rw [hi, Nat.cast_zero]), zero_mul]
    refine multiBracketAt_eq_zero_of_eq_zero A D _ (E.symm i) ?_
    rw [E.apply_symm_apply, hi, bandColor, Nat.cast_zero, zero_sub, Chebyshev.S_neg_one, mul_zero]
  obtain ⟨j, rfl⟩ : ∃ j : Fin k → ℕ, c = fun i => j i + 1 :=
    ⟨fun i => c i - 1, funext fun i =>
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (not_exists.1 h0 i))).symm⟩
  have hband (s : D.Component) : bandColor A (j (E s) + 1) (f (lab s) - D.linking o s s) =
      C ((A ^ ((j (E s) : ℤ) ^ 2 * (f (lab s) - D.linking o s s)) : Fˣ) : F) *
        Chebyshev.S F (j (E s)) := by
    rw [bandColor, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      twistFactor_eq hA, zpow_mul]
    rfl
  rw [funext hband, multiBracketAt_C_mul, multiBracketAt_chebyshevS hA D o, ← Units.coe_prod,
    LinkPoly.prod_zpow_eq_zpow_sum, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  have hx : (fun i => ((j i + 1 : ℕ) : ℤ) - 1) = fun i => (j i : ℤ) :=
    funext fun i => by push_cast; ring
  have hexp : (fun i => (j i : ℤ)) ⬝ᵥ B *ᵥ (fun i => (j i : ℤ)) =
      ∑ s, (j (E s) : ℤ) ^ 2 * (f (lab s) - D.linking o s s) +
        (fun s => (j (E s) : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ fun s => (j (E s) : ℤ) := by
    rw [add_comm, ← QuarterTurn.dotProduct_framedLinkingMatrix D o (fun s => f (lab s))]
    simp only [dotProduct, Matrix.mulVec, ← E.sum_comp, hB]
  rw [mul_comm, hx, hexp, ← E.prod_comp]
  simp only [Nat.cast_add, Nat.cast_one]

/-- In characteristic `5` and at the level `p = 10`, the bracket of a presentation with a surgery
component and the trivial colour on the components of the banded link vanishes. -/
theorem traceBracket_eq_zero (h5 : (5 : F) = 0) (hA : A ^ 2 = -1) (D : PD) (o : D.Orientation)
    {n k : ℕ} (lab : D.Component → Fin (n + k)) (f : Fin (n + k) → ℤ) {i₀ : Fin n}
    {s₀ : D.Component} (hs₀ : lab s₀ = Fin.castAdd k i₀) :
    traceBracket A 5 D o lab f (fun _ => 1) = 0 := by
  classical
  let a (s : D.Component) (i : ℕ) : F := Fin.addCases (motive := fun _ => F)
    (fun _ => ((i : F) + 1) * ((A ^ ((i : ℤ) ^ 2 * (f (lab s) - D.linking o s s)) : Fˣ) : F))
    (fun _ => if i = 0 then 1 else 0) (lab s)
  have hδ : -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) = 2 := by
    rw [hA, inv_neg, inv_one, Units.val_neg, Units.val_one]
    norm_num
  have hcol (s : D.Component) : Fin.addCases (motive := fun _ => F[X])
      (fun _ : Fin n => twistedColor A (range (5 - 1)) (f (lab s) - D.linking o s s))
      (fun _ : Fin k => bandColor A 1 (f (lab s) - D.linking o s s)) (lab s) =
        ∑ i ∈ range 4, C (a s i) * Chebyshev.S F i := by
    simp only [a]
    generalize f (lab s) - D.linking o s s = m
    generalize lab s = x
    induction x using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      refine sum_congr rfl fun i _ => ?_
      rw [hδ, Chebyshev.S_eval_two, twistFactor_eq hA, Int.cast_natCast, zpow_mul]
      rfl
    | right i =>
      simp only [Fin.addCases_right]
      simp [bandColor, twistFactor]
  have hsymm : (Matrix.of (D.linking o)).IsSymm := Matrix.IsSymm.ext fun a b =>
    PD.IsPlanar.sum_sign_comm D.isPlanar o (fun d => D.componentOf d = b)
      (fun d => D.componentOf d = a) (fun d => by rw [D.componentOf_edge])
      (fun d => by rw [D.componentOf_opp]) (fun d => by rw [D.componentOf_edge])
      fun d => by rw [D.componentOf_opp]
  have hpair {i : ℕ} (hi : i < 4) : a s₀ i * (i + 1) +
      a s₀ ((i + 2) % 4) * (((i + 2) % 4 : ℕ) + 1) = 0 := by
    simp only [a, hs₀, Fin.addCases_left]
    generalize f (Fin.castAdd k i₀) - D.linking o s₀ s₀ = m
    have h : A ^ ((((i + 2) % 4 : ℕ) : ℤ) ^ 2 * m) = A ^ ((i : ℤ) ^ 2 * m) := by
      refine QuarterTurn.zpow_eq_of_dvd hA ?_
      rw [← sub_mul]
      refine Dvd.dvd.mul_right ?_ m
      interval_cases i <;> norm_num
    rw [h]
    obtain ⟨q, hq⟩ : 5 ∣ (i + 1) ^ 2 + ((i + 2) % 4 + 1) ^ 2 := by interval_cases i <;> decide
    generalize (i + 2) % 4 = i' at hq ⊢
    have hq' := congrArg (Nat.cast (R := F)) hq
    push_cast at hq'
    linear_combination ((A ^ ((i : ℤ) ^ 2 * m) : Fˣ) : F) * (hq' + q * h5)
  unfold traceBracket
  rw [funext hcol, multiBracketAt_sum_C_mul]
  simp only [multiBracketAt_chebyshevS hA D o]
  refine sum_involution (fun j _ => Function.update j s₀ ((j s₀ + 2) % 4)) (fun j hj => ?_)
    (fun j hj _ h => ?_) (fun j hj => ?_) fun j hj => ?_
  · have hi : j s₀ < 4 := mem_range.1 (Fintype.mem_piFinset.1 hj s₀)
    have hN : A ^ ((fun s => ((Function.update j s₀ ((j s₀ + 2) % 4) s : ℕ) : ℤ)) ⬝ᵥ
        Matrix.of (D.linking o) *ᵥ fun s => ((Function.update j s₀ ((j s₀ + 2) % 4) s : ℕ) : ℤ)) =
          A ^ ((fun s => (j s : ℤ)) ⬝ᵥ Matrix.of (D.linking o) *ᵥ fun s => (j s : ℤ)) := by
      refine QuarterTurn.zpow_eq_of_dvd hA (QuarterTurn.four_dvd_sub hsymm fun s => ?_)
      obtain rfl | hs := eq_or_ne s s₀
      · rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hs, sub_self]
        exact dvd_zero _
    have herase : ∏ s ∈ univ.erase s₀, a s (Function.update j s₀ ((j s₀ + 2) % 4) s) *
        ((Function.update j s₀ ((j s₀ + 2) % 4) s : ℕ) + 1) =
          ∏ s ∈ univ.erase s₀, a s (j s) * ((j s : F) + 1) :=
      prod_congr rfl fun s hs => by rw [Function.update_of_ne (ne_of_mem_erase hs)]
    have hprod (j : D.Component → ℕ) (x : F) : (∏ s, a s (j s)) * (x * ∏ s, ((j s : F) + 1)) =
        x * (a s₀ (j s₀) * (j s₀ + 1) * ∏ s ∈ univ.erase s₀, a s (j s) * ((j s : F) + 1)) := by
      rw [mul_prod_erase univ (fun s => a s (j s) * ((j s : F) + 1)) (mem_univ s₀),
        prod_mul_distrib, mul_left_comm]
    rw [hprod, hprod, hN, herase, Function.update_self, ← mul_add, ← add_mul, hpair hi, zero_mul,
      mul_zero]
  · have := congrFun h s₀
    rw [Function.update_self] at this
    omega
  · refine Fintype.mem_piFinset.2 fun s => ?_
    obtain rfl | hs := eq_or_ne s s₀
    · rw [Function.update_self]
      exact mem_range.2 (Nat.mod_lt _ (by norm_num))
    · rw [Function.update_of_ne hs]
      exact Fintype.mem_piFinset.1 hj s
  · have hi : j s₀ < 4 := mem_range.1 (Fintype.mem_piFinset.1 hj s₀)
    rw [Function.update_self, Function.update_idem, show ((j s₀ + 2) % 4 + 2) % 4 = j s₀ by omega,
      Function.update_eq_self]

end ComplementaryLemmas.LinkTrace
