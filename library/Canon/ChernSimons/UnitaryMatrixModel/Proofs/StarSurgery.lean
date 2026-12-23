/-
The surgery sum of U(N) over a star of chains, with its constants.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.ChainSign
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.ChainPhase
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.ChainValue
import Canon.ChernSimons.UnitaryMatrixModel.Proofs.StarValue

/-!
# The surgery sum over a star of chains

With `S = i ^ K l ^ (-N/2) det exp (-2 πi a b / l)`, `K = N (N - 1) / 2`, twists
`exp (πi (|a|² - |ρ|²) / l)` and the phase `ω = i ^ K exp (πi N / 4) exp (-3 πi |ρ|² / l)` of a
curl, the normalised sum over a star whose signature is that of the chains less `τ` is a root of
unity of `N` and `τ`, times `exp (-πi |ρ|² φ / l)` with the number `φ` of Lawrence and Rozansky,
times the sum of the summands over a period, over `N! l ^ N P ^ (N/2)`.

## Main definitions

* `ChernSimons.rawStarValue`, `ChernSimons.normalisedStarValue`

## Main results

* `ChernSimons.normalisedStarValue_eq`: this evaluation.
-/

noncomputable section

open Finset Canon Matrix
open WRT (chainSign)

namespace ChernSimons

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- The number of pairs of indices. -/
def pairCount (N : ℕ) : ℕ := ∑ i : Fin N, (Ioi i).card

/-- The phase `i ^ K`. -/
def pairPhase (N : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / 2 * pairCount N)

/-- The phase `ω` of a curl. -/
def curlPhase (N l : ℕ) : ℂ :=
  pairPhase N * Complex.exp (Real.pi * Complex.I / 4 * N) *
    expPiI (-(3 * ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12)) / l)

/-- The sum over the colours of the centre and the chains, in determinants. -/
def rawStarValue (N l : ℕ) (cs : ι → List (ℤ × ℤ)) (b d : ℤ) (k : ℕ) : ℂ :=
  ∑ u : Fin N → Fin l with Function.Injective u,
    (∏ i, expPiI ((b : ℚ) * (((u i : ℕ) : ℚ) + d / 2) ^ 2 / l)) *
      (∏ m, chainDetValue l (cs m) fun i => ((u i : ℕ) : ℚ) + d / 2) /
      weylSineProd l 1 (fun i => ((u i : ℕ) : ℚ) + d / 2) ^ k

/-- The surgery sum with the scales of `S`, the twists at `ρ` and the framing correction for the
signature `σ`. -/
def normalisedStarValue (N l : ℕ) (cs : ι → List (ℤ × ℤ)) (b d : ℤ) (k : ℕ) (σ : ℤ) : ℂ :=
  (pairPhase N / (Real.sqrt l : ℂ) ^ N) ^ ((∑ m, (cs m).length) + 2) *
    expPiI (-((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 *
      (b + ∑ m, (((cs m).map Prod.fst).sum : ℚ))) / l) /
      ((N.factorial : ℂ) ^ ((∑ m, (cs m).length) + 1) * curlPhase N l ^ σ) *
    rawStarValue N l cs b d k

/-- Reversing `p` changes the Weyl denominator by the sign of the pairs. -/
theorem weylSineProd_neg (l : ℕ) (p : ℤ) (x : Fin N → ℚ) :
    weylSineProd l (-p) x = (-1) ^ pairCount N * weylSineProd l p x := by
  rw [weylSineProd, weylSineProd, pairCount, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  rw [mul_neg, div_neg, Complex.sin_neg]
  ring

/-- The denominator at `p` is that at `|p|` up to the sign. -/
theorem weylSineProd_eq_natAbs (l : ℕ) (p : ℤ) (hp : p ≠ 0) (x : Fin N → ℚ) :
    weylSineProd l p x = ((p.sign : ℂ)) ^ pairCount N * weylSineProd l p.natAbs x := by
  rcases lt_or_gt_of_ne hp with h | h
  · conv_lhs => rw [show p = -(p.natAbs : ℤ) by omega]
    rw [weylSineProd_neg, Int.sign_eq_neg_one_of_neg h]
    push_cast
    rfl
  · conv_lhs => rw [show p = (p.natAbs : ℤ) by omega]
    rw [Int.sign_eq_one_of_pos h]
    simp

/-- The alternant with the half sum of the roots is the Weyl denominator. -/
theorem chainDetValue_nil_eq (l : ℕ) (x : Fin N → ℚ) :
    chainDetValue l [] x = weylSineProd l 1 x := by
  have h := det_chainWave_centred l 1 0 x
  simp only [chainWave, Int.cast_zero, zero_mul, neg_zero, zero_div, AddChar.map_zero_eq_one,
    prod_const_one, one_mul, zero_add, Int.cast_one, mul_one] at h
  rw [chainDetValue, weylSineProd]
  simp only [Int.cast_one, mul_one]
  exact h

/-- **The normalised surgery sum over a star.** -/
theorem normalisedStarValue_eq {l : ℕ} (hl : 0 < l) (cs : ι → List (ℤ × ℤ)) {b d : ℤ} {k : ℕ}
    (ht : ∀ m t, t <:+ (cs m).map Prod.fst → chainMatrix t 0 0 ≠ 0)
    (hadm : ∀ m, ChainAdmissible N l (cs m) d)
    (hc : Even (b * (d + l) + ∑ m, headParity N (cs m) - k * ((N : ℤ) - 1)))
    (hcop : Pairwise fun m m' => IsCoprime (chainMatrix ((cs m).map Prod.fst) 0 0)
      (chainMatrix ((cs m').map Prod.fst) 0 0))
    (p : ι → ℕ) (q : ι → ℤ) (hp : ∀ m, (chainMatrix ((cs m).map Prod.fst) 0 0).natAbs = p m)
    (hq : ∀ m, (chainMatrix ((cs m).map Prod.fst) 0 0).sign *
      chainMatrix ((cs m).map Prod.fst) 1 0 = q m) (τ : ℤ) :
    normalisedStarValue N l cs b d k (∑ m, chainSign ((cs m).map Prod.fst) - τ) =
      (-1) ^ pairCount N * (pairPhase N * Complex.exp (Real.pi * Complex.I / 4 * N)) ^ τ *
        expPiI (-((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 *
          (b + 3 * τ + ∑ m, (12 * dedekindSum (q m) (p m) - (q m : ℚ) / p m))) / l) /
        ((N.factorial : ℂ) * (l : ℂ) ^ N * (Real.sqrt (∏ m, (p m : ℝ)) : ℂ) ^ N) *
        ∑ v : Fin N → Fin ((∏ m, p m) * l) with
            (∀ i j, i ≠ j → ¬ (l : ℤ) ∣ (v i : ℕ) - (v j : ℕ)),
          starSummand l (fun m => (p m : ℤ)) q b k fun i => ((v i : ℕ) : ℚ) + d / 2 := by
  set A : ι → List ℤ := fun m => (cs m).map Prod.fst with hA
  set P : ι → ℤ := fun m => chainMatrix (A m) 0 0 with hPdef
  set Q : ι → ℤ := fun m => chainMatrix (A m) 1 0 with hQdef
  set σ : ι → ℤ := fun m => chainSign (A m) with hσ
  set E : ℚ := (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 with hE
  have hP0 : ∀ m, P m ≠ 0 := fun m => ht m _ (List.suffix_refl _)
  have hp0 : ∀ m, (p m : ℝ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.2 (by rw [← hp m]; exact Int.natAbs_ne_zero.2 (hP0 m))
  -- the colours of the chains
  have hI := fun m => (chainDetValue_eq (N := N) hl (ht m) (hadm m)).1
  set C : ι → ℂ := fun m => (N.factorial : ℂ) ^ (cs m).length *
    ((Real.sqrt ((l : ℝ) ^ (cs m).length / (p m : ℝ)) : ℂ) *
      Complex.exp (Real.pi * Complex.I / 4 * σ m)) ^ N *
      expPiI (E * ((chainMatrix (A m) 0 1 : ℚ) / P m) / l) with hC
  have hraw : rawStarValue N l cs b d k = (∏ m, C m) *
      ∑ v : Fin N → Fin ((∏ m, (P m).natAbs) * l) with
          (∀ i j, i ≠ j → ¬ (l : ℤ) ∣ (v i : ℕ) - (v j : ℕ)),
        starSummand l P Q b k fun i => ((v i : ℕ) : ℚ) + d / 2 := by
    rw [← sum_center_eq_sum_starSummand hl P Q (fun m => headParity N (cs m)) hP0 hcop hI hc,
      mul_sum, rawStarValue]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun m _ => (chainDetValue_eq (N := N) hl (ht m) (hadm m)).2 _ fun i =>
      ⟨2 * (u i : ℕ) + d, by push_cast; ring, (u i : ℕ) + d, by ring⟩, prod_mul_distrib]
    simp only [hC, hE, hσ, hA, hPdef, hp]
    ring
  -- positive denominators
  have hpos : ∀ x : Fin N → ℚ, starSummand l P Q b k x =
      (∏ m, ((P m).sign : ℂ) ^ pairCount N) * starSummand l (fun m => (p m : ℤ)) q b k x := by
    intro x
    have hr : ∀ m, (q m : ℚ) / ((p m : ℤ) : ℚ) = (Q m : ℚ) / (P m : ℚ) := fun m => by
      rw [← hq m, ← hp m]
      rcases lt_or_gt_of_ne (hP0 m) with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, show ((P m).natAbs : ℤ) = -P m by omega]
        push_cast
        rw [neg_one_mul, neg_div_neg_eq]
      · rw [Int.sign_eq_one_of_pos h, show ((P m).natAbs : ℤ) = P m by omega]
        push_cast
        rw [one_mul]
    rw [starSummand, starSummand]
    simp only [hr]
    rw [prod_congr rfl fun m (_ : m ∈ univ) => weylSineProd_eq_natAbs l (P m) (hP0 m) x,
      prod_mul_distrib]
    simp only [hPdef, hA, hp]
    ring
  have hsign : ∀ m, ((P m).sign : ℂ) ^ pairCount N =
      pairPhase N ^ (((cs m).length : ℤ) - σ m) := fun m => by
    rw [show ((cs m).length : ℤ) = ((A m).length : ℤ) by simp [hA]]
    simp only [hPdef, hσ, pairPhase]
    have hI' : ∀ n : ℕ, Complex.I ^ n = Complex.exp ((n : ℂ) * (Real.pi / 2 * Complex.I)) :=
      fun n => by rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [WRT.sign_eq_I_pow_mul_exp (ht m), hI', ← Complex.exp_add, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hdd : ∀ m, (((A m).sum : ℤ) : ℚ) + ((Q m : ℚ) - chainMatrix (A m) 0 1) / P m -
      3 * (σ m : ℚ) = 12 * dedekindSum (q m) (p m) := fun m => by
    rw [← hq m, ← hp m]; exact chain_framing_phase (ht m)
  have hqp : ∀ m, (q m : ℚ) / p m = (Q m : ℚ) / P m := fun m => by
    rw [← hq m, ← hp m]
    rcases lt_or_gt_of_ne (hP0 m) with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, ← Int.cast_natCast (R := ℚ) (P m).natAbs,
        show ((P m).natAbs : ℤ) = -P m by omega]
      push_cast
      rw [neg_one_mul, neg_div_neg_eq]
    · rw [Int.sign_eq_one_of_pos h, ← Int.cast_natCast (R := ℚ) (P m).natAbs,
        show ((P m).natAbs : ℤ) = P m by omega]
      push_cast
      rw [one_mul]
  have hprodabs : ∏ m, (P m).natAbs = ∏ m, p m := prod_congr rfl fun m _ => hp m
  rw [normalisedStarValue, hraw, hprodabs]
  simp only [hpos, ← mul_sum]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  -- the constants
  set L := ∑ m, (cs m).length with hL
  set Z := pairPhase N with hZ
  have hZ0 : Z ≠ 0 := Complex.exp_ne_zero _
  have hl0 : (Real.sqrt l : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hl)).ne'
  have hsq : (Real.sqrt (∏ m, (p m : ℝ)) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (prod_pos fun m _ => ?_)).ne'
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (hp0 m).symm
  have hCp : ∏ m, C m = (N.factorial : ℂ) ^ L *
      ((Real.sqrt l : ℂ) ^ L / (Real.sqrt (∏ m, (p m : ℝ)) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4 * (∑ m, σ m : ℤ))) ^ N *
      expPiI (E * (∑ m, (chainMatrix (A m) 0 1 : ℚ) / P m) / l) := by
    simp only [hC, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow, prod_expPiI, ← Complex.exp_sum,
      ← hL]
    congr 1
    · congr 2
      congr 1
      · rw [← Complex.ofReal_prod, ← Real.sqrt_prod _ fun m _ => by positivity,
          ← Complex.ofReal_pow, ← Complex.ofReal_div, hL, ← prod_pow_eq_pow_sum]
        congr 1
        rw [prod_div_distrib, Real.sqrt_div (prod_nonneg fun m _ => by positivity),
          Real.sqrt_prod _ fun m _ => by positivity]
        congr 1
        refine prod_congr rfl fun m _ => ?_
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (l : ℝ)) (cs m).length), ← pow_mul,
          mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg l)]
      · congr 1
        push_cast
        rw [mul_sum]
    · congr 1
      rw [mul_sum, sum_div]
  have hsgn : ∏ m, ((P m).sign : ℂ) ^ pairCount N = Z ^ ((L : ℤ) - ∑ m, σ m) := by
    rw [prod_congr rfl fun m _ => hsign m, hL, Nat.cast_sum, ← sum_sub_distrib]
    simp only [hZ, pairPhase, ← Complex.exp_int_mul, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [sum_mul]
  rw [hCp, hsgn]
  have hph : -(E * ((b : ℚ) + ∑ m, ((A m).sum : ℚ))) / l -
        (-(3 * E) / l) * ((∑ m, σ m - τ : ℤ) : ℚ) +
        E * (∑ m, (chainMatrix (A m) 0 1 : ℚ) / P m) / l =
      -(E * (b + 3 * τ + ∑ m, (12 * dedekindSum (q m) (p m) - (q m : ℚ) / p m))) / l := by
    have : ∑ m, (12 * dedekindSum (q m) (p m) - (q m : ℚ) / p m) =
        ∑ m, ((((A m).sum : ℤ) : ℚ) - 3 * (σ m : ℚ) - (chainMatrix (A m) 0 1 : ℚ) / P m) :=
      sum_congr rfl fun m _ => by rw [← hdd m, hqp m]; ring
    rw [this]
    simp only [sum_sub_distrib, ← mul_sum]
    push_cast
    ring
  have hexp : ∀ x : ℚ, ∀ z : ℤ, expPiI x ^ z = expPiI (x * z) := fun x z => by
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm]
  simp only [curlPhase, ← hE, ← hZ, mul_zpow, hexp]
  -- the powers of the phases
  set F := Complex.exp (Real.pi * Complex.I / 4 * N) with hF
  have hF0 : F ≠ 0 := Complex.exp_ne_zero _
  have hw : Complex.exp (Real.pi * Complex.I / 4 * ((∑ m, σ m : ℤ) : ℂ)) ^ N =
      F ^ (∑ m, σ m) := by
    rw [← Complex.exp_nat_mul, hF, ← Complex.exp_int_mul]
    congr 1
    ring
  have hone : Z ^ ((L : ℤ) - ∑ m, σ m) * Z ^ ((L : ℤ) - ∑ m, σ m) = 1 := by
    rw [← hsgn, ← prod_mul_distrib]
    refine prod_eq_one fun m _ => ?_
    rw [← mul_pow, ← Int.cast_mul, ← Int.sign_mul,
      Int.sign_eq_one_of_pos (mul_self_pos.2 (hP0 m)), Int.cast_one, one_pow]
  have hZ2 : Z ^ (2 : ℤ) = (-1) ^ pairCount N := by
    rw [hZ, pairPhase, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsqrt : (Real.sqrt l : ℂ) * (Real.sqrt l : ℂ) = (l : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg l), Complex.ofReal_natCast]
  rw [mul_pow, div_pow (_ ^ L) _ N, hw, ← hph, AddChar.map_add_eq_mul, AddChar.map_sub_eq_div,
    div_pow, ← pow_mul, ← pow_mul, ← zpow_natCast Z, show ((L + 2 : ℕ) : ℤ) =
      ((L : ℤ) - ∑ m, σ m) + 2 + ((∑ m, σ m) - τ) + τ by push_cast; ring,
    zpow_add₀ hZ0, zpow_add₀ hZ0, zpow_add₀ hZ0, hZ2, ← hsqrt, mul_pow]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  have hx : expPiI (-(3 * E) / l * ((∑ m, σ m - τ : ℤ) : ℚ)) ≠ 0 := by
    rw [expPiI_apply]; exact Complex.exp_ne_zero _
  have hFz : F ^ (∑ m, σ m) = F ^ (∑ m, σ m - τ) * F ^ τ := by
    rw [← zpow_add₀ hF0]; congr 1; ring
  rw [hFz, pow_succ (N.factorial : ℂ) L]
  have h1 : Z ^ (∑ m, σ m - τ) ≠ 0 := zpow_ne_zero _ hZ0
  have h2 : F ^ (∑ m, σ m - τ) ≠ 0 := zpow_ne_zero _ hF0
  simp only [hA, show univ.sum σ = ∑ m, σ m from rfl]
  generalize Z ^ ((L : ℤ) - ∑ m, σ m) = W at hone ⊢
  generalize Z ^ (∑ m, σ m - τ) = Zs at h1 ⊢
  generalize F ^ (∑ m, σ m - τ) = Fs at h2 ⊢
  generalize expPiI (-(3 * E) / l * ((∑ m, σ m - τ : ℤ) : ℚ)) = X at hx ⊢
  field_simp
  rw [show N * (L + 2) = L * N + N * 2 by ring, pow_add, pow_two W, hone]
  ring

end ChernSimons

end
