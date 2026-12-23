/-
The superpolynomial of a torus knot from the bounds of the pairings.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Extraction
import Canon.Lemmas.DAHA.TypeA.Stable.Integrality
import Canon.Lemmas.DAHA.TypeA.Stable.JonesQuotient
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldFamily
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExistence

/-!
# The superpolynomial

The values at `t^(-ρ)` of the torus words are, up to a monomial, the quotient of the pairing by the
value of `P_λ`.  The integral forms make it a polynomial in `a` with integer Laurent coefficients
in `q` and `t`, and the bounds at `q = 0` and at `t = 0` normalise it.

## Main results

* `DAHA.TypeA.MacdonaldData.exists_torusPairing_quotient`: the quotient with its three bounds.
* `DAHA.TypeA.MacdonaldData.exists_superpolynomial`: the two integer polynomials.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

/-- The zero multiple of the rows is empty. -/
theorem scaleRows_zero (lam : YoungDiagram) : scaleRows 0 lam = ⊥ :=
  ext_rowLen fun j => by rw [rowLen_scaleRows, rowLen_bot, zero_mul]

/-- The empty partition pairs to zero with all partitions. -/
theorem rowDot_bot_left (ν : YoungDiagram) : rowDot ⊥ ν = 0 := by
  simp [rowDot, colLen_bot]

/-- The empty partition has moment zero. -/
theorem rowMoment_bot : rowMoment ⊥ = 0 := by
  simp [rowMoment]

/-- A nonzero coefficient of `c^σ` times an integer Laurent polynomial in `q = c²` and `t` sits in
a degree of the parity of `σ`. -/
theorem exists_eq_add_two_mul_of_coeff_ne_zero {φ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    {x : K} {σ i : ℤ} (hx : x * ((c ^ (-σ) : Kˣ) : K) ∈ parameterRing (c ^ 2) v)
    (hi : (φ x).coeff i ≠ 0) : ∃ s, i = σ + 2 * s := by
  obtain ⟨k, hk⟩ := exists_finsupp_of_mem_parameterRing hx
  have hxe : x = ((c ^ σ : Kˣ) : K) *
      k.sum fun p z => (z : K) * (((c ^ 2) ^ p.1 * v ^ (2 * p.2) : Kˣ) : K) := by
    rw [← hk, mul_left_comm, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, mul_one]
  by_contra hne
  refine hi ?_
  rw [hxe, Finsupp.sum, Finset.mul_sum, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, map_intCast, map_monomial_left hc hv, Units.val_zpow_eq_zpow_val,
    map_zpow₀, hc, ← RatFunc.single_zpow, ← zsmul_eq_mul, mul_smul_comm,
    HahnSeries.single_mul_single, HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne, smul_zero]
  exact fun he => hne ⟨p.1, he⟩

/-- The normalised quotient has the form of a superpolynomial. -/
theorem exists_superpolynomial_of_bounds {φ ψ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}
    (hw : LinearIndependent ℤ fun j : ℤ => (w : F) ^ j)
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (hv' : ψ (v : K) = HahnSeries.single 1 1) (hc' : ψ (c : K) = HahnSeries.single 0 (w : F))
    {Q : Polynomial K} {σ M : ℤ} {L : ℕ}
    (hint : ∀ i, Q.coeff i * ((c ^ (-σ) : Kˣ) : K) ∈ parameterRing (c ^ 2) v)
    (hord : ∀ i, HasOrderGE φ (-M) (Q.coeff i))
    (hlead : seriesPart φ (-M) Q = Polynomial.C ((w : F) ^ (2 * L)))
    (hordT : HasOrderGE ψ (2 * (L : ℤ)) (Q.coeff 0)) :
    ∃ (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ) (e : ℕ),
      MvPolynomial.coeff 0 HD₀ = 1 ∧ ∀ x : K,
        ((c ^ M * v ^ (2 * -(L : ℤ)) : Kˣ) : K) * Q.eval x =
          MvPolynomial.eval₂ (Int.castRingHom K) ![(c : K) ^ 2, (v : K) ^ 2] HD₀ +
            -x * (((v : K) ^ 2) ^ e)⁻¹ *
              MvPolynomial.eval₂ (Int.castRingHom K) ![(c : K) ^ 2, (v : K) ^ 2, -x] HD₁ := by
  -- the parity of `σ`
  have h00 : (φ (Q.coeff 0)).coeff (-M) = (w : F) ^ (2 * L) := by
    rw [← coeff_seriesPart, hlead, Polynomial.coeff_C_zero]
  obtain ⟨s, hs⟩ := exists_eq_add_two_mul_of_coeff_ne_zero hc hv (hint 0)
    (h00.trans_ne (pow_ne_zero _ w.ne_zero))
  -- the normalised quotient
  set u : Kˣ := c ^ M * v ^ (2 * -(L : ℤ)) with hu
  have hu' : u = c ^ (-σ) * ((c ^ 2) ^ (-s) * v ^ (2 * -(L : ℤ))) := by
    rw [hu, ← zpow_natCast c 2, ← zpow_mul, ← mul_assoc, ← zpow_add]
    congr 2
    push_cast
    omega
  set Z := Polynomial.C (u : K) * Q with hZ
  have hmem : ∀ i, Z.coeff i ∈ parameterRing (c ^ 2) v := fun i => by
    rw [hZ, Polynomial.coeff_C_mul, hu', Units.val_mul, mul_comm _ (Q.coeff i), ← mul_assoc]
    exact mul_mem (hint i) (monomial_mem_parameterRing _ _ _ _)
  choose kk hkk using fun i => exists_finsupp_of_mem_parameterRing (hmem i)
  set kz : ℕ → (ℤ × ℤ →₀ ℤ) := fun i => if Z.natDegree < i then 0 else kk i with hkz
  have hZk : ∀ i, Z.coeff i =
      (kz i).sum fun p z => (z : K) * (((c ^ 2) ^ p.1 * v ^ (2 * p.2) : Kˣ) : K) := fun i => by
    simp only [hkz]
    split_ifs with h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, Finsupp.sum_zero_index]
    · exact hkk i
  have hφu : φ (u : K) = HahnSeries.single M ((w : F) ^ (2 * -(L : ℤ))) := by
    rw [hu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀, map_zpow₀, hc, hv, ← RatFunc.single_zpow, ← HahnSeries.C_apply, ← map_zpow₀,
      HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  have hψu : ψ (u : K) = HahnSeries.single (2 * -(L : ℤ)) ((w : F) ^ M) := by
    rw [hu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀, map_zpow₀, hv', hc', ← RatFunc.single_zpow, ← HahnSeries.C_apply, ← map_zpow₀,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hq : ∀ i p, kz i p ≠ 0 → 0 ≤ p.1 := fun i p =>
    fst_nonneg_of_hasOrderGE hw hc hv (by
      rw [← hZk i, hZ, Polynomial.coeff_C_mul]
      exact ((hasOrderGE_of_eq_single hφu).mul (hord i)).mono (by omega))
  have hq0 : ∀ i j, kz i (0, j) = if i = 0 ∧ j = 0 then 1 else 0 := fun i j => by
    rw [apply_zero_of_coeff_left hw hc hv (z := if i = 0 then 1 else 0) ?_ j]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    have hmul := coeff_mul_of_hasOrderGE (hasOrderGE_of_eq_single hφu) (hord i)
    rw [add_neg_cancel] at hmul
    rw [← hZk i, hZ, Polynomial.coeff_C_mul, hmul, hφu,
      HahnSeries.coeff_single_same, ← coeff_seriesPart, hlead, Polynomial.coeff_C]
    split_ifs
    · rw [← zpow_natCast, ← zpow_add₀ w.ne_zero, Int.cast_one]
      rw [show (2 * -(L : ℤ)) + ((2 * L : ℕ) : ℤ) = 0 by omega, zpow_zero]
    · simp
  have ht : ∀ p, kz 0 p ≠ 0 → 0 ≤ p.2 := fun p =>
    snd_nonneg_of_hasOrderGE hw hv' hc' (by
      rw [← hZk 0, hZ, Polynomial.coeff_C_mul]
      exact ((hasOrderGE_of_eq_single hψu).mul hordT).mono (by omega))
  obtain ⟨HD₀, HD₁, e, h1, heval⟩ := exists_superpolynomial_form (q := c ^ 2) (v := v) Z kz hZk
    (fun i hi => by simp only [hkz, if_pos hi]) hq hq0 ht
  refine ⟨HD₀, HD₁, e, h1, fun x => ?_⟩
  have hval := heval x
  rw [hZ, Polynomial.eval_mul, Polynomial.eval_C, Units.val_pow_eq_pow_val] at hval
  exact hval

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v) {φ ψ : K →+* LaurentSeries F} {w : Fˣ}

/-- The quotient of the pairing of `(m, k)` at the empty partitions by the value of `P_λ`, with
its bounds at `q = 0` and at `t = 0`. -/
theorem exists_torusPairing_quotient (hgen : IndependentParameters (c ^ 2) v) (lam : YoungDiagram)
    (hQ : D.ValueBoundsQ φ w) (hT : D.ValueBoundsT ψ w) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : m.Coprime k) (hqb : D.QBound φ lam m k) (hql : D.QLead φ w lam m k)
    (htb : D.TBound ψ lam m k) :
    ∃ θ Q, D.IsTorusExpansion lam m k ⊥ θ ∧ D.torusPairing θ ⊥ = D.value ⊥ lam * Q ∧
      (∀ i, HasOrderGE φ (-((m : ℤ) * k * rowDot lam lam)) (Q.coeff i)) ∧
      seriesPart φ (-((m : ℤ) * k * rowDot lam lam)) Q =
        Polynomial.C ((w : F) ^ (2 * ((m + k - 1) * rowMoment lam))) ∧
      HasOrderGE ψ (2 * ((m : ℤ) + k - 1) * rowMoment lam) (Q.coeff 0) := by
  have hex : ∀ m k, 0 < m → m.Coprime k → ∀ ν, ∃ θ, D.IsTorusExpansion lam m k ν θ :=
    fun m k hm hcop ν => D.exists_torusExpansion lam hm hcop ν
  obtain ⟨θ, hθ⟩ := hex m k hm hcop ⊥
  obtain ⟨Q, hQe⟩ := D.dvd_torusPairing hgen lam hex hm hcop ⊥ θ hθ ⊥
  have hval : ∀ i, HasOrderGE φ 0 ((D.value ⊥ lam).coeff i) := fun i =>
    (hQ.order ⊥ lam i).mono (by simp [rowDot_bot_left])
  have hord : ∀ i, HasOrderGE φ (-((m : ℤ) * k * rowDot lam lam)) (Q.coeff i) :=
    hasOrderGE_coeff_of_mul hval (hQ.bot_ne_zero lam) fun i => by
      rw [← hQe]
      exact (hqb ⊥ θ hθ ⊥ i).mono
        (by simp [qDegree, rowDot_bot_left, rowDot_comm lam ⊥])
  have hdeg : qDegree lam m k (scaleRows 0 lam) (scaleRows 0 lam) =
      0 + -((m : ℤ) * k * rowDot lam lam) := by
    simp [qDegree, scaleRows_zero, rowDot_bot_left, rowDot_comm lam ⊥]
  have hlead := hql 0 0 θ (Or.inr hk) (by rwa [scaleRows_zero])
  rw [hdeg, scaleRows_zero, hQe, seriesPart_mul hval hord, zero_add 0, zero_add m,
    mul_comm (Polynomial.C _)] at hlead
  refine ⟨θ, Q, hθ, hQe, hord, mul_left_cancel₀ (hQ.bot_ne_zero lam) hlead, ?_⟩
  have h0 := htb ⊥ θ hθ ⊥
  rw [hQe, Polynomial.mul_coeff_zero] at h0
  have hne : (ψ ((D.value ⊥ lam).coeff 0)).coeff (2 * (rowMoment lam : ℤ)) ≠ 0 := by
    rw [hT.lead ⊥ lam, rowDot_bot_left]
    simp
  have h := hasOrderGE_coeff_of_mul (φ := ψ) (d := 2 * (rowMoment lam : ℤ))
    (e := 2 * ((m : ℤ) + k - 1) * rowMoment lam) (P := Polynomial.C ((D.value ⊥ lam).coeff 0))
    (Q := Polynomial.C (Q.coeff 0)) (fun i => ?_) (fun h => hne ?_) (fun i => ?_) 0
  · simpa using h
  · rw [Polynomial.coeff_C]
    split_ifs
    · exact hT.order ⊥ lam
    · exact hasOrderGE_zero ψ _
  · have := congrArg (fun P => Polynomial.coeff P 0) h
    simpa [coeff_seriesPart] using this
  · rw [← map_mul, Polynomial.coeff_C]
    split_ifs
    · refine h0.mono (le_of_eq ?_)
      rw [rowMoment_bot]
      push_cast
      ring
    · exact hasOrderGE_zero ψ _

/-- **The superpolynomial**: if `boxNorm P_λ` is a stable family over `ℤ[q⁻¹, t]` and the pairings
keep their bounds, the DAHA-Jones values of the words with first column `(m, k)` are monomials
times `HD₀(q, t) + (-a) t^(-e) HD₁(q, t, -a)` at `a = t^N`. -/
theorem exists_superpolynomial (hgen : IndependentParameters (c ^ 2) v) (lam : YoungDiagram)
    {J : Family K}
    (hJ : IsStable (Subring.closure {(((c ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}) v (lam.colLen 0) 0 J)
    (hJD : ∀ n, lam.colLen 0 ≤ n + 1 → boxNorm (c ^ 2) v lam • D.poly lam n = J n)
    (hvalue : D.value ⊥ lam =
      Polynomial.C (boxNorm (c ^ 2) v lam)⁻¹ * boxValue (c ^ 2) v lam)
    (hw : LinearIndependent ℤ fun j : ℤ => (w : F) ^ j)
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (hv' : ψ (v : K) = HahnSeries.single 1 1) (hc' : ψ (c : K) = HahnSeries.single 0 (w : F))
    (hQ : D.ValueBoundsQ φ w) (hT : D.ValueBoundsT ψ w) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : m.Coprime k) (hqb : D.QBound φ lam m k) (hql : D.QLead φ w lam m k)
    (htb : D.TBound ψ lam m k) :
    ∃ (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ) (e : ℕ),
      MvPolynomial.coeff 0 HD₀ = 1 ∧ ∀ n, lam.colLen 0 ≤ n + 1 →
        evalRho v (D.poly lam n) ≠ 0 ∧ ∃ a b : ℤ, ∀ g : FreeGroup (Fin 2),
          (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
            (evaluation n (c ^ 2) v (tauWord n c v g (ofLaurent (D.poly lam n))) /
        evalRho v (D.poly lam n)) = ((c ^ a * v ^ b : Kˣ) : K) *
              (MvPolynomial.eval₂ (Int.castRingHom K) ![(c : K) ^ 2, (v : K) ^ 2] HD₀ +
                -((v : K) ^ 2) ^ (n + 1) * (((v : K) ^ 2) ^ e)⁻¹ *
                  MvPolynomial.eval₂ (Int.castRingHom K)
                    ![(c : K) ^ 2, (v : K) ^ 2, -((v : K) ^ 2) ^ (n + 1)] HD₁) := by
  obtain ⟨θ, Q, hθ, hQe, hord, hlead, hordT⟩ :=
    D.exists_torusPairing_quotient hgen lam hQ hT hm hk hcop hqb hql htb
  set A := Subring.closure {(((c ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}
  have hA : A ≤ parameterRing (c ^ 2) v :=
    Subring.closure_le.2 (by
      rintro x (rfl | rfl)
      · exact Subring.subset_closure (by simp)
      · exact Subring.subset_closure (by simp))
  have hb := boxNorm_ne_zero hgen lam
  -- the evaluations of the words at the integral form
  obtain ⟨R, σ, hR, hRv⟩ := exists_rankPolynomial_evaluation (c := c) (v := v) (J := J)
    (d := lam.card) (A := A) (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))
    hJ (fun n hn => by
      rw [← hJD n hn]
      exact Submodule.smul_mem _ _ (D.degree lam n hn))
    (fun n hn i => by
      rw [← hJD n hn, map_smul, (D.isMacdonald lam n hn).symmetric]) hm hcop
  have hRP : ∀ n, lam.colLen 0 ≤ n + 1 → ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
        scaledEvaluation n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (D.poly lam n))) =
          ((v ^ (-((n : ℤ) * ((m + k) * lam.card))) : Kˣ) : K) *
            (Polynomial.C ((boxNorm (c ^ 2) v lam)⁻¹ * ((c ^ σ : Kˣ) : K)) * R).eval
              (((v : K) ^ 2) ^ (n + 1)) := fun n hn g h0 h1 => by
    have h := hRv n hn g h0 h1
    rw [← hJD n hn, map_smul, map_smul, map_smul, smul_eq_mul] at h
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
    linear_combination h
  obtain ⟨hPR, hJones⟩ := D.jonesValue_eq hgen hm hcop hθ hQe hRP
  -- the coefficients are integral
  have hbox : Q * boxValue (c ^ 2) v lam = Polynomial.C ((c ^ σ : Kˣ) : K) * R := by
    rw [hQe, hvalue, map_mul] at hPR
    refine mul_left_cancel₀ (Polynomial.C_ne_zero.2 (inv_ne_zero hb)) ?_
    rw [← mul_assoc, ← mul_assoc, mul_right_comm, hPR]
  have hint : ∀ i, Q.coeff i * ((c ^ (-σ) : Kˣ) : K) ∈ parameterRing (c ^ 2) v :=
    coeff_mem_of_mul_boxValue_eq lam hbox fun i => by
      rw [Polynomial.coeff_C_mul, mul_right_comm, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
      exact hA (hR i)
  -- the normalised quotient
  set L : ℕ := (m + k - 1) * rowMoment lam
  have hL : 2 * ((m : ℤ) + k - 1) * rowMoment lam = 2 * (L : ℤ) := by
    simp only [L]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  obtain ⟨HD₀, HD₁, e, h1, heval⟩ :=
    exists_superpolynomial_of_bounds hw hc hv hv' hc' hint hord hlead (hL ▸ hordT)
  refine ⟨HD₀, HD₁, e, h1, fun n hn => ?_⟩
  have hne : evalRho v (D.poly lam n) ≠ 0 := by
    rw [D.evalRho_poly hn, hvalue, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Units.ne_zero _)
      (mul_ne_zero (inv_ne_zero hb) (boxValue_eval_ne_zero hgen lam hn))
  refine ⟨hne, -((m : ℤ) * k * rowDot lam lam),
    -((n : ℤ) * ((m + k - 1) * lam.card)) + 2 * L, fun g h0 h1 => ?_⟩
  rw [hJones n hn hne g h0 h1, ← heval, ← mul_assoc _ _ (Polynomial.eval _ Q), ← Units.val_mul,
    mul_mul_mul_comm, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  congr 3
  ring

end MacdonaldData

end DAHA.TypeA
