import Canon.Bridge.Proofs.WRT.StarSurgery.Inertia
import Canon.Bridge.Proofs.WRT.StarSurgery.StarSum
import Canon.Bridge.Proofs.WRT.StarSurgery.WittenModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum

/-!
# The surgery formula for Seifert manifolds over the sphere with three chains

For a manifold presented by the model link of three chains with continuants `(Pᵢ, Qᵢ)` and
non-zero Euler number `H = ∑ Qᵢ / Pᵢ`, Witten's invariant at `r = k + 2` is
`i sgn H exp (πi sgn H / 4) exp (πi φ / (2 r)) / (r D √D)` times a sum over the box of the
multiplicities of quadratic phase sums with poles, `D = ∏ |Pᵢ|`. All signs are exact.

## Main definitions

* `WRT.starPhase`: the number `φ`.

## Main results

* `WRT.suModelValue_two_mul`: the sum over the colours of the model.
* `WRT.wittenSUFactor_mul_suModelValue_eq`: the normalised value of the model link.
* `WRT.IsWittenValue.eq_starSum`: the surgery formula.
-/

noncomputable section

open Finset Canon Canon.CartanDatum
open scoped FourierTransform Manifold ContDiff Real

namespace WRT

variable {k : ℕ}

/-- The number `∑ (R / P - ∑ c)` over the chains plus three times the signature of the model. -/
def starPhase {s : ℕ} (cs : Fin s → List ℤ) : ℚ :=
  ∑ i, ((chainMatrix (cs i) 0 1 : ℚ) / chainMatrix (cs i) 0 0 - ((cs i).sum : ℤ)) +
    3 * ((∑ i, chainSign (cs i) : ℤ) -
      ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ) : ℤ)

/-- **The sum over the colours of the model.** -/
theorem suModelValue_two_mul {s : ℕ} (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) :
    suModelValue 2 k (List.ofFn cs) 0 *
        levelKernel 1 0 (k + 2) 1 ^ (∑ i, (cs i).length + 2) =
      (∏ i, chainFactor (k + 2) (cs i)) * ∑ i ∈ range (k + 1),
        starTerm (fun i => (chainMatrix (cs i) 0 0).natAbs)
          (fun i => (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0) (k + 2)
          ((i : ℤ) + 1) := by
  set S₁ := levelKernel 1 0 (k + 2) 1 with hS
  have hS₁ : S₁ ≠ 0 := levelKernel_one_ne_zero k
  rw [suModelValue, sum_levelWeights_two, sum_mul, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_zero, pow_zero, mul_one, List.map_ofFn, List.prod_ofFn]
  have hd := suQuantumDimension_two_mul (k := k) fun _ => n
  rw [← hS] at hd
  have hV : ∀ i, suChainValue 2 k (cs i) (fun _ => n) / suQuantumDimension 2 k (fun _ => n) *
      S₁ ^ (cs i).length = chainFactor (k + 2) (cs i) *
        (levelKernel (chainMatrix (cs i) 0 0).natAbs
          ((chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0) (k + 2) ((n : ℤ) + 1) /
            levelKernel 1 0 (k + 2) ((n : ℤ) + 1)) := fun i => by
    rw [← hd, mul_div_assoc', ← suChainValue_two_mul _ (ht i) fun _ => n, ← hS, pow_succ,
      ← mul_assoc, mul_div_mul_right _ _ hS₁]
    ring
  calc _ = (suQuantumDimension 2 k (fun _ => n) * S₁) ^ 2 *
        ∏ i, suChainValue 2 k (cs i) (fun _ => n) / suQuantumDimension 2 k (fun _ => n) *
          S₁ ^ (cs i).length := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, pow_add]
        simp only [Function.comp_apply]
        ring
    _ = _ := by
        rw [prod_congr rfl fun i _ => hV i, prod_mul_distrib, hd, starTerm]
        ring

/-- The product of the factors of the chains. -/
theorem prod_chainFactor {s : ℕ} (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (r : ℕ) :
    ∏ i, chainFactor r (cs i) =
      (-(Real.sqrt (2 * r) : ℂ)) ^ (∑ i, (cs i).length) *
        Complex.I ^ (∑ i, (cs i).length) *
        Complex.exp (-(π * Complex.I / 4) * (∑ i, chainSign (cs i) : ℤ)) /
        (Real.sqrt (∏ i, (chainMatrix (cs i) 0 0).natAbs : ℕ) : ℂ) *
        expPiI ((∑ i, ((chainMatrix (cs i) 0 1 : ℚ) / chainMatrix (cs i) 0 0 -
          ((cs i).sum : ℤ))) / (2 * r)) := by
  have h : ∀ i, chainFactor r (cs i) =
      (-(Real.sqrt (2 * r) : ℂ)) ^ (cs i).length * Complex.I ^ (cs i).length *
        Complex.exp (-(π * Complex.I / 4) * chainSign (cs i)) /
        (Real.sqrt (chainMatrix (cs i) 0 0).natAbs : ℂ) *
        expPiI (((chainMatrix (cs i) 0 1 : ℚ) / chainMatrix (cs i) 0 0 - ((cs i).sum : ℤ)) /
          (2 * r)) := fun i => by
    have e : Complex.exp (-(π * Complex.I / 4) * chainSign (cs i)) =
        Complex.exp (-(π * Complex.I / 2) * chainSign (cs i)) *
          Complex.exp (π * Complex.I / 4 * chainSign (cs i)) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [chainFactor, sign_eq_I_pow_mul_exp (ht i), e]
    ring
  simp only [h, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, ← Complex.exp_sum,
    prod_expPiI, Int.cast_sum]
  rw [← mul_sum, sum_div, ← Complex.ofReal_prod, Nat.cast_prod,
    Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _]

/-- The sign left by the curls and the chains. -/
theorem neg_one_pow_mul_exp_eq {L sp sn : ℕ} {S τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsum : sp + sn = L + 1) (hdiff : (sp : ℤ) - sn = S - τ) :
    (-1 : ℂ) ^ L * Complex.I ^ L * Complex.exp (-(π * Complex.I / 4) * (S : ℂ)) /
        ((-1) ^ sp * Complex.exp (π * Complex.I / 4 * ((S - τ : ℤ) : ℂ))) =
      (τ : ℂ) * Complex.exp (π * Complex.I / 4 * τ) := by
  have hS : (S : ℂ) = 2 * sp - L - 1 + τ := by
    have : S = 2 * (sp : ℤ) - L - 1 + τ := by omega
    rw [this]
    push_cast
    ring
  rw [← Complex.exp_pi_mul_I, show Complex.I = Complex.exp ((π : ℂ) / 2 * Complex.I) from
    (Complex.exp_pi_div_two_mul_I).symm, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_sub, Complex.exp_pi_div_two_mul_I]
  push_cast
  rw [hS]
  obtain rfl | rfl := hτ
  · rw [Int.cast_one, one_mul, ← mul_one (Complex.exp (π * Complex.I / 4 * 1)),
      ← Complex.exp_int_mul_two_pi_mul_I ((L : ℤ) - sp), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have e : ((-1 : ℤ) : ℂ) * Complex.exp (π * Complex.I / 4 * ((-1 : ℤ) : ℂ)) =
        Complex.exp (π * Complex.I + π * Complex.I / 4 * ((-1 : ℤ) : ℂ) +
          (((L : ℤ) - sp : ℤ) : ℂ) * (2 * π * Complex.I)) := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I]
      push_cast
      ring
    rw [e]
    congr 1
    push_cast
    ring

/-- The powers of the scale, the curls and the chains cancel. -/
theorem normalisation_eq {ℓ sp sn : ℕ} (hsum : sp + sn = ℓ + 1) {a S₁ r e₁ e₂ g₁ g₂ D R : ℂ}
    (ha : a ≠ 0) (hS : S₁ ≠ 0) (hr : r ≠ 0) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hD : D ≠ 0) (hR : R ≠ 0) (X Φ Z : ℂ) :
    a / r * S₁ / (2 * Complex.I) *
        (((-a) ^ ℓ * Complex.I ^ ℓ * X / R * Φ * (-2 / D * Z)) / S₁ ^ (ℓ + 2) /
          ((-1 * a * e₁ * g₁ / S₁) ^ sp * (1 * a * e₂ * g₂ / S₁) ^ sn)) =
      Complex.I * ((-1) ^ ℓ * Complex.I ^ ℓ * X / ((-1) ^ sp * (e₁ ^ sp * e₂ ^ sn))) *
        (Φ / (g₁ ^ sp * g₂ ^ sn)) / (r * D * R) * Z := by
  have hS' : S₁ ^ (ℓ + 2) = S₁ * (S₁ ^ sp * S₁ ^ sn) := by
    rw [← pow_add, hsum, pow_succ']
  have ha' : a ^ sp * a ^ sn = a ^ ℓ * a := by rw [← pow_add, hsum, pow_succ]
  have h1 : (-1 * a * e₁ * g₁ / S₁) ^ sp * (1 * a * e₂ * g₂ / S₁) ^ sn =
      (-1) ^ sp * (a ^ ℓ * a) * (e₁ ^ sp * e₂ ^ sn) * (g₁ ^ sp * g₂ ^ sn) /
        (S₁ ^ sp * S₁ ^ sn) := by
    rw [← ha', one_mul, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    field_simp
  rw [h1, hS', neg_pow a]
  field_simp
  linear_combination -(X * Φ * Z) * Complex.I_mul_I

variable {L : SpatialFramedLink} {cs : Fin 3 → List ℤ}
  {e : Fin (seifertStrands (List.ofFn cs) 0) ≃ Fin L.numComponents}

/-- **The normalised value of the model link.** -/
theorem wittenSUFactor_mul_suModelValue_eq (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (hH : starEuler (List.ofFn cs) ≠ 0)
    (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hq : q = fun i => (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0) :
    L.wittenSUFactor 2 k * (suModelValue 2 k (List.ofFn cs) 0 /
        ((∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
            L.sigmaPos *
          (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) ^
            L.sigmaNeg)) = Complex.I * ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ) *
        Complex.exp (π * Complex.I / 4 *
          ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ)) *
        expPiI (starPhase cs / (2 * (k + 2 : ℕ))) /
        ((k + 2 : ℕ) * (∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) *
        ∑ x ∈ Fintype.piFinset fun i => range (p i),
          (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * (k + 2 : ℕ)) : ℂ) *
            ∑ n ∈ range (2 * (∏ i, p i) * (k + 2)) with ¬ (k + 2) ∣ n,
              (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / (k + 2 : ℕ) +
                  -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
                ((∏ i, Complex.sin ((π : ℂ) *
                    ((((n / (k + 2 : ℕ) : ℝ) : ℂ) + 2 * x i) / p i))) /
                  (Real.sin (π * (n / (k + 2 : ℕ))) : ℂ)) := by
  classical
  set r := k + 2 with hr
  have hr0 : 0 < r := by omega
  set H' := starEuler (List.ofFn cs) with hH'
  set τ : ℤ := ((SignType.sign H' : SignType) : ℤ) with hτdef
  set ℓ := ∑ i, (cs i).length with hℓ
  have hN : seifertStrands (List.ofFn cs) 0 = ℓ + 1 := by
    simp [seifertStrands, hℓ, Fin.sum_univ_three]
    omega
  have hℓ0 : 0 < ℓ := by
    refine Nat.pos_of_ne_zero fun h0 => hH ?_
    have : ∀ i, cs i = [] := fun i => List.eq_nil_of_length_eq_zero
      ((sum_eq_zero_iff (s := univ)).1 h0 i (mem_univ i))
    simp [hH', starEuler, this, chainMatrix]
  obtain ⟨hsum, hdiff⟩ := sigma_of_isSeifertModel he (fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact ht i) hH
  rw [hN] at hsum
  rw [List.map_ofFn, List.sum_ofFn, ← hτdef] at hdiff
  simp only [Function.comp_apply] at hdiff
  have hτ : τ = 1 ∨ τ = -1 := by
    rcases lt_or_gt_of_ne hH with h | h
    · exact Or.inr (by rw [hτdef, sign_neg h]; rfl)
    · exact Or.inl (by rw [hτdef, sign_pos h]; rfl)
  set sp := L.sigmaPos with hsp
  set sn := L.sigmaNeg with hsn
  set a : ℂ := (Real.sqrt (2 * r) : ℂ) with ha
  set S₁ := levelKernel 1 0 r 1 with hS
  have hS₁ : S₁ ≠ 0 := levelKernel_one_ne_zero k
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  -- the scale
  have hwf : L.wittenSUFactor 2 k = a / r * S₁ / (2 * Complex.I) := by
    have hcard : L.numComponents = ℓ + 1 := by
      rw [← hN]; simpa using (Fintype.card_congr e).symm
    rw [SpatialFramedLink.wittenSUFactor, ← hsp, ← hsn, hsum, hcard, Nat.sub_self, Nat.add_zero,
      pow_one, levelScale_two_eq, ← hr, Complex.ofReal_mul]
    have h1 : Real.sqrt (2 / r) = Real.sqrt (2 * r) / r := by
      rw [eq_div_iff (Nat.cast_ne_zero.2 hr0.ne'),
        show (2 : ℝ) * r = 2 / r * (r * r) by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_mul_self (Nat.cast_nonneg r)]
    rw [h1, hS, levelKernel_one_zero, neg_div, expPiI_sub_expPiI_neg, Complex.ofReal_div, ← ha,
      Complex.ofReal_sin]
    push_cast
    field_simp
  -- the curls
  have hcurl : ∀ ε : ℤˣ,
      ∑ b ∈ levelWeights 2 k, suTwistValue 2 k b ^ (ε : ℤ) * suQuantumDimension 2 k b ^ 2 =
        (if ε = 1 then -1 else 1) * a * Complex.exp (π * Complex.I / 4 * ((ε : ℤ) : ℂ)) *
          expPiI (-(3 * ((ε : ℤ) : ℚ)) / (2 * r)) / S₁ := fun ε => by
    rw [show (∑ b ∈ levelWeights 2 k,
      suTwistValue 2 k b ^ (ε : ℤ) * suQuantumDimension 2 k b ^ 2) = _ from
        sum_twist_mul_dimension_sq_eq (m := 1) (k := k) ε]
    have h2 : ((Real.sqrt ((1 + 1 : ℕ) : ℝ) : ℂ)) * (Real.sqrt ((k + (1 + 1) : ℕ) : ℝ) : ℂ) = a :=
      by rw [ha, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; push_cast [hr]; rfl
    have h3 : levelPairing (k + (1 + 1)) (staircaseWeight (1 + 1)) (staircaseWeight (1 + 1)) =
        -S₁ := by
      simp [levelPairing_two, staircaseWeight, hS, hr]
    have h4 : -(3 * ((ε : ℤ) : ℚ) * tracelessForm (staircaseWeight (1 + 1))
        (staircaseWeight (1 + 1))) / ((k + (1 + 1) : ℕ) : ℚ) =
          -(3 * ((ε : ℤ) : ℚ)) / (2 * r) := by
      rw [tracelessForm_two, hr]
      simp [staircaseWeight]
      field_simp
    rw [h4, h3, show (Fin.revPerm : Equiv.Perm (Fin (1 + 1))) = Equiv.swap 0 1 by
      decide, Equiv.Perm.sign_swap (by decide), pow_one, ← h2]
    simp only [mul_one, Nat.cast_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [hr] <;> ring_nf
  have hYe := suModelValue_two_mul (k := k) cs ht
  rw [← hr, ← hS, ← hℓ, prod_chainFactor cs ht, ← hℓ, ← ha] at hYe
  subst hp hq
  rw [sum_star_levelKernel_eq _ (fun i => Int.natAbs_pos.2 (ht i _ List.suffix_rfl)),
    ← eq_div_iff (pow_ne_zero _ hS₁)] at hYe
  have hsign := neg_one_pow_mul_exp_eq (S := ∑ i, chainSign (cs i)) hτ hsum hdiff
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hc₁ := hcurl 1
  have hc₂ := hcurl (-1)
  rw [if_pos rfl, Units.val_one] at hc₁
  rw [if_neg hne, Units.val_neg, Units.val_one] at hc₂
  rw [hwf, hc₁, hc₂, hYe]
  simp only [← hr]
  have hg : ∀ x : ℚ, expPiI x ≠ 0 := fun x => by
    rw [expPiI_apply]
    exact Complex.exp_ne_zero _
  have hF : expPiI (starPhase cs / (2 * r)) =
      expPiI ((∑ i, ((chainMatrix (cs i) 0 1 : ℚ) / chainMatrix (cs i) 0 0 -
        ((cs i).sum : ℤ))) / (2 * r)) /
      (expPiI (-(3 * ((1 : ℤ) : ℚ)) / (2 * r)) ^ sp *
        expPiI (-(3 * ((-1 : ℤ) : ℚ)) / (2 * r)) ^ sn) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (hg _)) (pow_ne_zero _ (hg _))),
      ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    rw [starPhase, ← hH', ← hτdef, ← hdiff]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hE : Complex.exp (π * Complex.I / 4 * ((1 : ℤ) : ℂ)) ^ sp *
      Complex.exp (π * Complex.I / 4 * ((-1 : ℤ) : ℂ)) ^ sn =
      Complex.exp (π * Complex.I / 4 * (((∑ i, chainSign (cs i)) - τ : ℤ) : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← hdiff]
    congr 1
    push_cast
    ring
  rw [hF, mul_assoc Complex.I, ← hsign, ← hE]
  exact normalisation_eq hsum ha0 hS₁ (Nat.cast_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) (hg _) (hg _)
    (prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2
      (Int.natAbs_ne_zero.2 (ht i _ List.suffix_rfl)))
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (prod_pos fun i _ =>
      Int.natAbs_pos.2 (ht i _ List.suffix_rfl)))).ne') _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier} {z : ℂ}

/-- **The surgery formula.** -/
theorem IsWittenValue.eq_starSum (h : IsWittenValue (k + 2) M o z)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) (hL : T.IsPresentedBy L)
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (hH : starEuler (List.ofFn cs) ≠ 0)
    (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hq : q = fun i => (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0) :
    z = Complex.I * ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ) *
        Complex.exp (π * Complex.I / 4 *
          ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ)) *
        expPiI (starPhase cs / (2 * (k + 2 : ℕ))) /
        ((k + 2 : ℕ) * (∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) *
        ∑ x ∈ Fintype.piFinset fun i => range (p i),
          (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * (k + 2 : ℕ)) : ℂ) *
            ∑ n ∈ range (2 * (∏ i, p i) * (k + 2)) with ¬ (k + 2) ∣ n,
              (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / (k + 2 : ℕ) +
                  -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
                ((∏ i, Complex.sin ((π : ℂ) *
                    ((((n / (k + 2 : ℕ) : ℝ) : ℂ) + 2 * x i) / p i))) /
                  (Real.sin (π * (n / (k + 2 : ℕ))) : ℂ)) := by
  have hne : ∃ i, cs i ≠ [] := by
    by_contra hall
    push Not at hall
    exact hH (by simp [starEuler, hall, chainMatrix])
  rw [h.eq_suModelValue hΦ hL he (by
    obtain ⟨i, hi⟩ := hne
    have := List.length_pos_iff.2 hi
    simp [seifertStrands]
    fin_cases i <;> simp at this <;> omega)]
  exact wittenSUFactor_mul_suModelValue_eq he ht hH p q hp hq

end WRT

end
