import Canon.Bridge.Proofs.WRT.StarSurgery.Formula
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Lemmas.WRT.HomologySphereValue
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Chains
import Canon.Lemmas.EichlerIntegral.BrieskornStar
import Mathlib.Data.Nat.ChineseRemainder

/-!
# The surgery formula for three coprime chains of Euler number `1 / (p₁ p₂ p₃)`

For pairwise coprime multiplicities the box of the surgery formula is the residues modulo their
product `P`, and every point gives the same sum, the Gauss sum with poles of
`EichlerIntegral.sum_gaussPole_eq`. So Witten's invariant at `r` is, up to the scale and a phase,
the radial value at `1/r` of the Eichler integral of `EichlerIntegral.brieskornChi`.

## Main results

* `WRT.starSum_eq_radialValue`
* `WRT.exists_starChains`
* `WRT.IsWittenValue.eq_brieskornValue`
* `WRT.IsHomologySphereValue.sub_one_mul_eq_brieskornValue`
-/

noncomputable section

open Finset Canon Canon.CartanDatum EichlerIntegral
open scoped FourierTransform Manifold ContDiff Real

namespace WRT

/-- The radial value at `1/r` of the Eichler integral of `brieskornChi`, as a finite sum. -/
def brieskornRadialSum (a b c r : ℕ) : ℂ :=
  -(∑ n ∈ range (2 * (a * b * c) * r), (n : ℂ) * (brieskornChi a b c n *
      Complex.exp (π * Complex.I * (n : ℂ) ^ 2 / (2 * (a * b * c) * r : ℕ)))) /
    (2 * (a * b * c) * r : ℕ)

/-- The quadratic Gauss sum of an even modulus. -/
theorem sum_exp_neg_sq {N : ℕ} (hN : 0 < N) :
    ∑ m ∈ range (2 * N), Complex.exp (-(π * Complex.I * (m : ℂ) ^ 2 / (2 * N : ℕ))) =
      (Real.sqrt (2 * N) : ℂ) * Complex.exp (-(π * Complex.I / 4)) := by
  have h := sum_expPiI_gauss (P := -1) (by norm_num) hN 0
  norm_num [expPiI_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun m _ => congrArg Complex.exp ?_) (h.trans ?_)
  · push_cast
    ring
  · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf

/-- The term of the surgery formula at a point of the box, moved to the origin. -/
theorem starTerm_eq_shift (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : ∀ i, 0 < p i) {r : ℕ}
    (hr : 0 < r) (hH : ∑ i, (q i : ℝ) / p i = 1 / (∏ i, p i : ℕ)) (x : Fin 3 → ℕ)
    (X : ℤ) (d : Fin 3 → ℤ) (hd : ∀ i, (x i : ℤ) = X + p i * d i) (n : ℤ) :
    (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
        ((𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
            -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
          ((∏ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i))) /
            (Real.sin (π * (n / r)) : ℂ))) =
      Complex.exp (-(π * Complex.I * ((n + 2 * r * X : ℤ) : ℂ) ^ 2 /
          (2 * (∏ i, p i) * r : ℕ))) *
        ((∏ i, Complex.sin ((π : ℂ) * ((n + 2 * r * X : ℤ) : ℂ) / (r * p i))) /
          Complex.sin ((π : ℂ) * ((n + 2 * r * X : ℤ) : ℂ) / r)) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hp' : ∀ i, (p i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  have hx : ∀ i, (x i : ℝ) = X + p i * d i := fun i => by exact_mod_cast hd i
  have hxC : ∀ i, (x i : ℂ) = X + p i * d i := fun i => by exact_mod_cast hd i
  have hsin : ∀ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i)) =
      Complex.sin ((π : ℂ) * ((n + 2 * r * X : ℤ) : ℂ) / (r * p i)) := fun i => by
    rw [← Complex.sin_add_int_mul_two_pi ((π : ℂ) * ((n + 2 * r * X : ℤ) : ℂ) / (r * p i)) (d i)]
    congr 1
    have := hp' i
    rw [hxC i]
    push_cast
    field_simp
    ring
  have hden : ((Real.sin (π * (n / r)) : ℝ) : ℂ) =
      Complex.sin ((π : ℂ) * ((n + 2 * r * X : ℤ) : ℂ) / r) := by
    rw [Complex.ofReal_sin, ← Complex.sin_add_int_mul_two_pi _ X]
    congr 1
    push_cast
    field_simp
  simp only [hsin, hden, ← mul_assoc]
  congr 2
  simp only [Real.fourierChar_apply, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(n * ∑ i, q i * d i + r * ∑ i, q i * (2 * X * d i + p i * d i ^ 2)), ?_⟩
  have e1 : ∑ i, (q i : ℝ) * x i / p i = X * (1 / (∏ i, p i : ℕ) : ℝ) + ∑ i, (q i : ℝ) * d i := by
    rw [← hH, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hp i).ne'
    rw [hx i]
    field_simp
  have e2 : ∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i = (X : ℝ) ^ 2 * (1 / (∏ i, p i : ℕ) : ℝ) +
      ∑ i, (q i : ℝ) * (2 * X * d i + p i * (d i : ℝ) ^ 2) := by
    rw [← hH, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hp i).ne'
    rw [hx i]
    field_simp
    ring
  have hP : ((∏ i, p i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hp i).ne')
  rw [e1, e2, hH]
  generalize hPdef : (∏ i, p i) = P at hP ⊢
  push_cast
  field_simp
  ring

/-- **The star sum is the radial value.** -/
theorem starSum_eq_radialValue (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : ∀ i, 0 < p i)
    (hcop : Pairwise (Function.onFun Nat.Coprime p))
    (hH : ∑ i, (q i : ℝ) / p i = 1 / (∏ i, p i : ℕ))
    (hhyp : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2) {r : ℕ} (hr : 0 < r) :
    ∑ x ∈ Fintype.piFinset fun i => range (p i),
        (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
          ∑ n ∈ range (2 * (∏ i, p i) * r) with ¬ r ∣ n,
            (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
                -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
              ((∏ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i))) /
                (Real.sin (π * (n / r)) : ℂ)) =
      -(1 / 4 : ℂ) * (∏ i, p i : ℕ) * ((Real.sqrt (2 * ((∏ i, p i) * r : ℕ)) : ℂ) *
        Complex.exp (-(π * Complex.I / 4)) * brieskornRadialSum (p 0) (p 1) (p 2) r) := by
  set P := ∏ i, p i with hPdef
  have hP3 : P = p 0 * p 1 * p 2 := by rw [hPdef, Fin.prod_univ_three]
  set L := 2 * P * r with hL
  set T : ℤ → ℂ := fun m => if (r : ℤ) ∣ m then 0 else
    Complex.exp (-(π * Complex.I * (m : ℂ) ^ 2 / (2 * P * r : ℕ))) *
      ((∏ i, Complex.sin ((π : ℂ) * (m : ℂ) / (r * p i))) /
        Complex.sin ((π : ℂ) * (m : ℂ) / r)) with hT
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hP0 : 0 < P := prod_pos fun i _ => hp i
  have hper : Function.Periodic T L := fun m => by
    have hdvd : (r : ℤ) ∣ m + L ↔ (r : ℤ) ∣ m :=
      dvd_add_left ⟨2 * P, by rw [hL]; push_cast; ring⟩
    simp only [hT, hdvd]
    refine if_congr Iff.rfl rfl ?_
    congr 1
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(m + (P * r : ℕ)), ?_⟩
      have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP0.ne'
      simp only [hL]
      push_cast
      field_simp
      ring
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      obtain ⟨k, hk⟩ : p i ∣ P := dvd_prod_of_mem _ (mem_univ i)
      rw [← Complex.sin_add_int_mul_two_pi ((π : ℂ) * (m : ℂ) / (r * p i)) k]
      congr 1
      have := Nat.cast_ne_zero (R := ℂ) |>.2 (hp i).ne'
      simp only [hL, hk]
      push_cast
      field_simp
    · rw [← Complex.sin_add_int_mul_two_pi ((π : ℂ) * (m : ℂ) / r) P]
      congr 1
      simp only [hL]
      push_cast
      field_simp
  have hbox : ∀ x ∈ Fintype.piFinset fun i => range (p i),
      (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
          ∑ n ∈ range (2 * (∏ i, p i) * r) with ¬ r ∣ n,
            (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
                -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
              ((∏ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i))) /
                (Real.sin (π * (n / r)) : ℂ)) = ∑ m ∈ range L, T m := fun x _ => by
    obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset x p univ (fun i _ => (hp i).ne')
      fun i _ j _ hij => hcop hij
    choose d hd using fun i => (Nat.modEq_iff_dvd.1 (hX i (mem_univ i)))
    rw [← hPdef, ← hL, mul_sum, sum_filter, ← sum_range_add_of_periodic hper (2 * r * (X : ℤ))]
    refine sum_congr rfl fun n _ => ?_
    have hiff : (r : ℤ) ∣ (n : ℤ) + 2 * r * (X : ℤ) ↔ r ∣ n :=
      (dvd_add_left ⟨2 * (X : ℤ), by ring⟩).trans Int.natCast_dvd_natCast
    simp only [hT, hiff, ite_not]
    refine if_congr Iff.rfl rfl ?_
    have h := starTerm_eq_shift p q hp hr hH x X d (fun i => by linarith [hd i]) n
    rw [← hPdef] at h
    simpa using h
  rw [sum_congr rfl hbox, sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  simp only [card_range, ← hPdef]
  have hTsum : ∑ m ∈ range L, T m = -(1 / 4 : ℂ) *
      ∑ m ∈ range (2 * (p 0 * p 1 * p 2) * r) with ¬ r ∣ m,
        Complex.exp (-(π * Complex.I * (m : ℂ) ^ 2 / (2 * (p 0 * p 1 * p 2) * r : ℕ))) *
          poleQuotient (p 0) (p 1) (p 2) r m := by
    rw [mul_sum, sum_filter, ← hP3]
    refine sum_congr rfl fun m _ => ?_
    simp only [hT, Int.natCast_dvd_natCast, ite_not]
    refine if_congr Iff.rfl rfl ?_
    have hs : ∀ z : ℂ, Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) =
        2 * Complex.I * Complex.sin z := fun z => by
      rw [Complex.sin, ← neg_mul]
      linear_combination (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) * Complex.I_sq
    have ha : ∀ i, (π : ℂ) * Complex.I * m / (r * p i) = π * m / (r * p i) * Complex.I :=
      fun i => by ring
    rw [poleQuotient, ha 0, ha 1, ha 2,
      show (π : ℂ) * Complex.I * m / r = π * m / r * Complex.I by ring, hs, hs, hs, hs,
      Fin.prod_univ_three, Int.cast_natCast]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hTsum, sum_gaussPole_eq (hcop (by decide)) (hcop (by decide)) (hcop (by decide)) (hp 0)
    (hp 1) (hp 2) hhyp hr, ← brieskornRadialSum, ← hP3, mul_assoc 2 P r,
    sum_exp_neg_sq (Nat.mul_pos hP0 hr)]
  push_cast
  ring

variable {k : ℕ} {L : SpatialFramedLink} {cs : Fin 3 → List ℤ}
  {e : Fin (seifertStrands (List.ofFn cs) 0) ≃ Fin L.numComponents}

/-- The normalised value of the model link of a star of Euler number `1 / P`. -/
theorem wittenSUFactor_mul_suModelValue_eq_brieskornValue
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (p : Fin 3 → ℕ)
    (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hcop : Pairwise (Function.onFun Nat.Coprime p))
    (hH : starEuler (List.ofFn cs) = 1 / (∏ i, p i : ℕ))
    (hhyp : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2) :
    Complex.I * (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) *
        Complex.exp (π * Complex.I / (k + 2 : ℕ)) *
        (L.wittenSUFactor 2 k * (suModelValue 2 k (List.ofFn cs) 0 /
          ((∑ a ∈ levelWeights 2 k,
              suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^ L.sigmaPos *
            (∑ a ∈ levelWeights 2 k,
              suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^ L.sigmaNeg))) =
      1 / 2 * Complex.exp (2 * π * Complex.I * ((1 / 2 + starPhase cs / 4 : ℚ) : ℂ) / (k + 2 : ℕ)) *
        brieskornRadialSum (p 0) (p 1) (p 2) (k + 2) := by
  have hp0 : ∀ i, 0 < p i := fun i => by
    rw [hp]
    exact Int.natAbs_pos.2 (ht i _ List.suffix_rfl)
  set q : Fin 3 → ℤ := fun i => (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 with hq
  have hpos : (0 : ℚ) < 1 / (∏ i, p i : ℕ) :=
    one_div_pos.2 (Nat.cast_pos.2 (prod_pos fun i _ => hp0 i))
  have hH' : ∑ i, (q i : ℝ) / p i = 1 / (∏ i, p i : ℕ) := by
    have e : ∀ i, (q i : ℝ) / p i =
        (((chainMatrix (cs i) 1 0 : ℚ) / chainMatrix (cs i) 0 0 : ℚ) : ℝ) := fun i => by
      have hP := ht i _ List.suffix_rfl
      rw [hp, hq]
      push_cast
      obtain h | h := lt_or_gt_of_ne hP
      · rw [Int.sign_eq_neg_one_of_neg h, Nat.cast_natAbs, abs_of_neg h]
        push_cast
        field_simp
      · rw [Int.sign_eq_one_of_pos h, Nat.cast_natAbs, abs_of_pos h]
        push_cast
        ring
    have hsum : ∑ i, ((chainMatrix (cs i) 1 0 : ℚ) / chainMatrix (cs i) 0 0) =
        1 / (∏ i, p i : ℕ) := by
      rw [← hH]
      simp [starEuler, Fin.sum_univ_three, add_assoc]
    rw [sum_congr rfl fun i _ => e i, ← Rat.cast_sum, hsum]
    push_cast
    rfl
  have hz := wittenSUFactor_mul_suModelValue_eq (k := k) he ht (hH ▸ hpos.ne') p q hp hq
  rw [starSum_eq_radialValue p q hp0 hcop hH' hhyp (Nat.succ_pos _), hH, sign_pos hpos] at hz
  have hph : Complex.exp (π * Complex.I / (k + 2 : ℕ)) *
      expPiI (starPhase cs / (2 * (k + 2 : ℕ))) =
      Complex.exp (2 * π * Complex.I * ((1 / 2 + starPhase cs / 4 : ℚ) : ℂ) / (k + 2 : ℕ)) := by
    rw [expPiI_apply, ← Complex.exp_add]
    congr 1
    push_cast
    have : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    field_simp
    ring
  rw [← hph, hz]
  set P := ∏ i, p i with hPdef
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (prod_pos fun i _ => hp0 i)
  have hsP : (Real.sqrt P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hP0).ne'
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hk : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsq : (Real.sqrt (2 * (P * (k + 2) : ℕ)) : ℂ) =
      (Real.sqrt P : ℂ) * (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hP0.le]
    push_cast
    congr 2
    ring
  have hs2 : (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) * (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) =
      2 * ((k + 2 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hexp : Complex.exp (π * Complex.I / 4 * ((1 : ℤ) : ℂ)) *
      Complex.exp (-(π * Complex.I / 4)) = 1 := by
    rw [← Complex.exp_add, Int.cast_one, mul_one, add_neg_cancel, Complex.exp_zero]
  rw [hsq, show ∏ i, (p i : ℂ) = (P : ℂ) by rw [hPdef, Nat.cast_prod]]
  simp only [SignType.coe_one, Int.cast_one, mul_one] at hexp ⊢
  set s := (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ)
  set E₁ := Complex.exp (π * Complex.I / 4)
  set E₂ := Complex.exp (-(π * Complex.I / 4))
  set A := Complex.exp (π * Complex.I / (k + 2 : ℕ))
  set B := expPiI (starPhase cs / (2 * (k + 2 : ℕ)))
  set F := brieskornRadialSum (p 0) (p 1) (p 2) (k + 2)
  field_simp
  linear_combination (-2 * (Complex.I ^ 2) * A * B * F * s * s) * hexp +
    (-2 * (Complex.I ^ 2) * A * B * F) * hs2 +
    (-4 * ((k + 2 : ℕ) : ℂ) * A * B * F) * Complex.I_sq

/-- At the lowest level the sum over the colours of the model is `1`. -/
theorem suModelValue_two_zero (cs : List (List ℤ)) : suModelValue 2 0 cs 0 = 1 := by
  have hS := levelKernel_one_ne_zero 0
  have hw : ∀ a ∈ levelWeights 2 0, a = fun _ => 0 := fun a ha => funext fun (i : Fin 1) => by
    simp [levelWeights] at ha
    simp [Subsingleton.elim i 0, ha.2]
  have hdim : suQuantumDimension 2 0 (fun _ => 0) = 1 := by
    have h := suQuantumDimension_two_mul (k := 0) fun _ => 0
    exact mul_right_cancel₀ hS (h.trans (by simp))
  have hchain : ∀ c : List ℤ, suChainValue 2 0 c (fun _ => 0) = 1 := fun c => by
    induction c with
    | nil => exact hdim
    | cons c cs ih =>
      rw [suChainValue, sum_levelWeights_two, sum_range_one, ih, mul_one, suTwistValue_two_zpow,
        ← AddChar.map_add_eq_mul]
      have h := suHopfValue_two_mul (k := 0) (fun _ => 0) (fun _ => 0)
      rw [mul_right_cancel₀ hS (h.trans (show _ = 1 * levelKernel 1 0 (0 + 2) 1 by simp)), mul_one]
      norm_num [expPiI_apply]
      ring_nf
      simp
  rw [suModelValue, sum_eq_single (fun _ => 0) (fun b hb hne => absurd (hw b hb) hne)
    (fun h => absurd (by simp [levelWeights]) h)]
  simp [hdim, hchain]

/-- At the lowest level both curls are `1`. -/
theorem sum_twist_two_zero (c : ℤ) :
    ∑ a ∈ levelWeights 2 0, suTwistValue 2 0 a ^ c * suQuantumDimension 2 0 a ^ 2 = 1 := by
  have h := suQuantumDimension_two_mul (k := 0) fun _ => 0
  rw [sum_levelWeights_two, sum_range_one, suTwistValue_two_zpow,
    mul_right_cancel₀ (levelKernel_one_ne_zero 0) (h.trans (show _ = 1 * _ from by simp)),
    ← AddChar.map_add_eq_mul]
  norm_num [expPiI_apply]
  ring_nf
  simp

/-- Pairwise coprime multiplicities are those of three chains of Euler number one over their
product. -/
theorem exists_starChains (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (hcop : Pairwise (Function.onFun Nat.Coprime p)) :
    ∃ cs : Fin 3 → List ℤ, (∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) ∧
      (p = fun i => (chainMatrix (cs i) 0 0).natAbs) ∧
        starEuler (List.ofFn cs) = 1 / (∏ i, p i : ℕ) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.mul_right
    (hcop (show (2 : Fin 3) ≠ 0 by decide)) (hcop (show (2 : Fin 3) ≠ 1 by decide)))
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 (hcop (show (1 : Fin 3) ≠ 0 by decide))
  push_cast at huv
  set q : Fin 3 → ℤ := ![u * s, u * t, v] with hq
  have hsum : q 0 * (p 1 * p 2 : ℤ) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1 := by
    simp only [hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination huv + u * (p 2 : ℤ) * hst
  have hc : ∀ i, IsCoprime (p i : ℤ) (q i) := by
    intro i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨q 1 * p 2 + q 2 * p 1, p 1 * p 2, by linear_combination hsum⟩
    · exact ⟨q 0 * p 2 + q 2 * p 0, p 0 * p 2, by linear_combination hsum⟩
    · exact ⟨q 0 * p 1 + q 1 * p 0, p 0 * p 1, by linear_combination hsum⟩
  choose cs hcol _ _ ht using fun i => exists_chainMatrix_col (by exact_mod_cast hp i) (hc i)
  refine ⟨cs, ht, funext fun i => ?_, ?_⟩
  · rcases hcol i with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  · have hr : ∀ i, (chainMatrix (cs i) 1 0 : ℚ) / chainMatrix (cs i) 0 0 = q i / p i := fun i => by
      rcases hcol i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    have h0 : ∀ i, (p i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
    have hsum' := congrArg (Int.cast : ℤ → ℚ) hsum
    push_cast at hsum'
    have := h0 0; have := h0 1; have := h0 2
    simp only [starEuler, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hr, add_zero, Fin.prod_univ_three]
    push_cast
    field_simp
    linear_combination hsum'

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier} {z : ℂ}

/-- **Witten's invariant of a star of Euler number `1 / P`.** -/
theorem IsWittenValue.eq_brieskornValue (h : IsWittenValue (k + 2) M o z)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) (hL : T.IsPresentedBy L)
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (p : Fin 3 → ℕ)
    (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hcop : Pairwise (Function.onFun Nat.Coprime p))
    (hH : starEuler (List.ofFn cs) = 1 / (∏ i, p i : ℕ))
    (hhyp : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2) :
    Complex.I * (Real.sqrt (2 * (k + 2 : ℕ)) : ℂ) *
        Complex.exp (π * Complex.I / (k + 2 : ℕ)) * z =
      1 / 2 * Complex.exp (2 * π * Complex.I * ((1 / 2 + starPhase cs / 4 : ℚ) : ℂ) / (k + 2 : ℕ)) *
        brieskornRadialSum (p 0) (p 1) (p 2) (k + 2) := by
  have hpos : (0 : ℚ) < 1 / (∏ i, p i : ℕ) := one_div_pos.2 (Nat.cast_pos.2 (prod_pos fun i _ => by
    rw [hp]
    exact Int.natAbs_pos.2 (ht i _ List.suffix_rfl)))
  have hne : ∃ i, cs i ≠ [] := by
    by_contra hall
    push Not at hall
    exact (hH ▸ hpos.ne') (by simp [starEuler, hall, chainMatrix])
  rw [h.eq_suModelValue hΦ hL he (by
    obtain ⟨i, hi⟩ := hne
    have := List.length_pos_iff.2 hi
    simp [seifertStrands]
    fin_cases i <;> simp at this <;> omega)]
  exact wittenSUFactor_mul_suModelValue_eq_brieskornValue he ht p hp hcop hH hhyp

end Manifold

section HomologySphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ T.carrier}

/-- **The invariant of a star of Euler number `1 / P` at `exp (2 π i / N)`** is half of the radial
value at `1 / N`, times a phase. -/
theorem IsHomologySphereValue.sub_one_mul_eq_brieskornValue {N : ℕ} (hN : 2 ≤ N) {τ : ℂ}
    (h : IsHomologySphereValue (Complex.exp (2 * π * Complex.I / N)) M o τ)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) (hL : T.IsPresentedBy L)
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (p : Fin 3 → ℕ)
    (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hcop : Pairwise (Function.onFun Nat.Coprime p))
    (hH : starEuler (List.ofFn cs) = 1 / (∏ i, p i : ℕ))
    (hhyp : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2) :
    (Complex.exp (2 * π * Complex.I / N) - 1) * τ =
      1 / 2 * Complex.exp (2 * π * Complex.I * ((1 / 2 + starPhase cs / 4 : ℚ) : ℂ) / N) *
        brieskornRadialSum (p 0) (p 1) (p 2) N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hpos : (0 : ℚ) < 1 / (∏ i, p i : ℕ) := one_div_pos.2 (Nat.cast_pos.2 (prod_pos fun i _ => by
    rw [hp]
    exact Int.natAbs_pos.2 (ht i _ List.suffix_rfl)))
  obtain ⟨hsum, -⟩ := sigma_of_isSeifertModel he (fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact ht i) (hH ▸ hpos.ne')
  have hcard : L.numComponents = seifertStrands (List.ofFn cs) 0 := by
    simpa using (Fintype.card_congr e).symm
  rcases k with _ | j
  · -- the level `2`, where every value is `1`
    have h2 : Complex.exp (2 * π * Complex.I / (0 + 2 : ℕ)) = -1 := by
      rw [← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    rw [h2] at h ⊢
    obtain ⟨-, rfl, -⟩ := isHomologySphereValue_neg_one_iff.1 h
    have hm := wittenSUFactor_mul_suModelValue_eq_brieskornValue (k := 0) he ht p hp hcop hH hhyp
    rw [suModelValue_two_zero, sum_twist_two_zero, sum_twist_two_zero, one_pow, one_pow,
      SpatialFramedLink.wittenSUFactor, hsum, hcard, Nat.sub_self, Nat.add_zero, pow_one,
      levelScale_two_eq] at hm
    rw [← hm]
    have h4 : Real.sqrt (2 * (0 + 2 : ℕ)) = 2 := by
      rw [show (2 : ℝ) * ((0 + 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, show (π : ℂ) * Complex.I / (0 + 2 : ℕ) = π / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    norm_num
    linear_combination (-2 : ℂ) * Complex.I_sq
  · set r := j + 1 + 2 with hr
    have hζ : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / r)) r :=
      Complex.isPrimitiveRoot_exp r (by omega)
    have hM := h.isIntegralHomologySphere
    have hfin : IsOfFinOrder (Complex.exp (2 * π * Complex.I / r)) :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨r, by omega, hζ.pow_eq_one⟩
    obtain ⟨J, hJ⟩ := exists_isUnifiedSurgeryValue M o hM
    obtain ⟨-, A, hA, hA4, hv⟩ := (isHomologySphereValue_iff_of_isPrimitiveRoot hζ (by omega)).1 h
    have hw : IsPrimitiveRoot (wittenRoot r : ℂ) (4 * r) := by
      obtain ⟨a, ha, hroot⟩ := exists_wittenRoot_eq_neg (r := r) (by omega)
      rw [hroot, Units.val_neg]
      exact isPrimitiveRoot_neg_of_four_mul (by omega) ha
    have hw4 : (wittenRoot r : ℂ) ^ 4 = Complex.exp (2 * π * Complex.I / r) := by
      rw [wittenRoot, Units.val_mk0, Even.neg_pow (by decide), ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
      ring
    have huniq : ∀ {B : ℂˣ}, IsPrimitiveRoot (B : ℂ) (4 * r) →
        (B : ℂ) ^ 4 = Complex.exp (2 * π * Complex.I / r) → ∀ t : ℂ,
          IsValue r B M o t → t = HabiroRingB.eval _ hfin J := fun {B} hB hB4 t hBt => by
      have := hJ.isValue_iff _ hfin B hB4 (by rwa [← hζ.eq_orderOf]) t
      rw [← hζ.eq_orderOf] at this
      exact this.1 hBt
    obtain ⟨-, _, _, _, _, -⟩ := id hM
    obtain ⟨t, htv, -⟩ := IsKirbyMelvinValue.existsUnique (M := M) (I := 𝓡 3)
      (by simp) (r := r) (by omega) o
    obtain ⟨s, hs, hts⟩ := (htv.of_diffeomorphic
      (o' := (BordismB.ClosedOrientedManifold.ofOther T).orientation) ⟨Φ, hΦ⟩).exists_isValue
    have hβ : (bettiNumber ℚ 1 (BordismB.ClosedOrientedManifold.ofOther T).carrier).toNat = 0 := by
      obtain ⟨N', hN', g, -⟩ := hL
      have hb' := hN'.toNat_bettiNumber_add_sigma
      rw [Canon.bettiNumber_congr ℚ g.toHomotopyEquiv 1, hsum, hcard] at hb'
      exact Nat.add_right_cancel (hb'.trans (zero_add _).symm)
    rw [hβ, pow_zero, one_mul] at hts
    have hsM : IsValue r (wittenRoot r) M o s :=
      hs.of_diffeomorphic (o' := o) ⟨Φ.symm, hΦ.diffeomorph_symm⟩
    have hzt : IsWittenValue r M o _ := htv.isWittenValue
    have := hzt.eq_brieskornValue hΦ hL he ht p hp hcop hH hhyp
    rw [← this, hts, huniq hw hw4 s hsM, ← huniq hA hA4 τ hv]
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsq : (Real.sqrt (2 * (r : ℝ)) : ℂ) * (Real.sqrt (2 / (r : ℝ)) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      rw [show (2 : ℝ) * r * (2 / r) = 2 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
      norm_num
    set x : ℂ := π / r with hx
    have hsin : ((Real.sin (π / (r : ℝ)) : ℝ) : ℂ) = Complex.sin x := by
      rw [Complex.ofReal_sin, hx]
      push_cast
      rfl
    rw [show (π : ℂ) * Complex.I / r = x * Complex.I by rw [hx]; ring,
      show 2 * (π : ℂ) * Complex.I / r = x * Complex.I + x * Complex.I by rw [hx]; ring,
      Complex.exp_add, Complex.ofReal_mul, hsin]
    set w := Complex.exp (x * Complex.I) with hw'
    have hsinw : 2 * Complex.I * Complex.sin x = w - w⁻¹ := by
      rw [Complex.sin, neg_mul, Complex.exp_neg, ← hw']
      linear_combination (w⁻¹ - w) * Complex.I_sq
    have hw0 : w * w⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    linear_combination (-(Complex.I * w * Complex.sin x * τ)) * hsq - w * τ * hsinw + τ * hw0

end HomologySphere

end WRT

end
