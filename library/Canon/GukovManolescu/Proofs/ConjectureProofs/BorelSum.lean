/-
The Borel resummation conjecture, as we formalise it, fails for the knot `5₂`.
-/
import Canon.Analysis.BorelSummation
import Canon.GukovManolescu.Statements
import Canon.GukovManolescu.Proofs.ConjectureProofs.Pringsheim
import Canon.GukovManolescu.Proofs.ConjectureProofs.TwistExpansion
import Canon.GukovManolescu.Proofs.ConjectureProofs.TwistStateSum
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.GukovManolescu.BraidKnot

/-!
# No Borel sum for `5₂`

For the closure of the mirror image of the word `σ₀ σ₁³ σ₀ σ₁⁻¹`, a knot `5₂`, the coefficient
of `h ^ k` at `x ^ (1 / 2)` of the balanced expansion is minus one half of the alternating sum of
`(b (b + 1) / 2 - 1) ^ k / k!`, the coefficient of the partial theta series
`∑ (-1) ^ b q ^ (b (b + 1) / 2 - 1)`.  These numbers alternate in sign and grow like `k!`, so the
Borel transform has a singularity on the negative axis and has no continuation along it.

* `ConjectureProofs.GukovManolescu.boundaryCoeff_twistKnot`: the coefficients.
* `ConjectureProofs.GukovManolescu.not_exists_borelSum_series`: the conjecture fails as we read it,
  with Borel sums along the negative axis.  `GukovManolescu.exists_series_hasExpExpansion` states it
  with asymptotic expansions and with the mean of the Borel sums on either side of the axis.
-/

open scoped Manifold LaurentPolynomial Nat

open HomogeneousBraid MelvinMorton

namespace ConjectureProofs.GukovManolescu

/-- The word of the knot: the mirror image of `σ₀ σ₁³ σ₀ σ₁⁻¹`. -/
def twistKnotWord : List (Fin (2 + 1 - 1) × Bool) := twistWord.map fun x => (x.1, !x.2)

/-- The closure of the word is a knot. -/
theorem exists_isClosure_twistKnotWord :
    ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistKnotWord)) K₀ :=
  Braid.exists_isClosure_of_sameCycle (by norm_num) (by decide)

/-- The value at `x = e ^ (N h)` of a series in `h` with polynomial coefficients in `x`. -/
noncomputable def atColour (N : ℚ) : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
  (evalColour N).comp (PowerSeries.map xExp)

theorem atColour_map_C (N : ℚ) (f : PowerSeries ℚ) :
    atColour N (PowerSeries.map Polynomial.C f) = f := by
  ext k
  rw [atColour, RingHom.comp_apply, coeff_evalColour, Finset.sum_eq_single k]
  · simp [xExp]
  · intro j hj hjk
    have := Finset.mem_range.1 hj
    simp [xExp, PowerSeries.coeff_C, show k - j ≠ 0 by omega]
  · simp

theorem atColour_C_X (N : ℚ) : atColour N (PowerSeries.C Polynomial.X) = expSeries N := by
  rw [atColour, RingHom.comp_apply, PowerSeries.map_C, evalColour_C]
  simp [xExp, expSeries]

/-- The products at a colour. -/
theorem atColour_pochSeries (N : ℚ) (a c : ℕ) :
    atColour N (pochSeries a c) =
      ∏ i ∈ Finset.range c, (1 - expSeries (N - (a + i + 1 : ℕ))) := by
  rw [pochSeries, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one, map_mul, atColour_C_X, atColour_map_C, ← expSeries_add, sub_eq_add_neg N]

/-- The summands beyond the colour vanish. -/
theorem atColour_twistSummand_eq_zero {N b : ℕ} (hN : 1 ≤ N) (hb : N ≤ b) :
    atColour N (twistSummand b) = 0 := by
  have h : atColour N (pochSeries 0 b) = 0 := by
    rw [atColour_pochSeries]
    refine Finset.prod_eq_zero (i := N - 1) (Finset.mem_range.2 (by omega)) ?_
    rw [show ((0 + (N - 1) + 1 : ℕ) : ℚ) = N by rw [show 0 + (N - 1) + 1 = N by omega],
      sub_self, expSeries_zero, sub_self]
  simp [twistSummand, h]

/-- The substitution `q = e ^ h` on the powers of `T`. -/
theorem expExpansion_T (k : ℤ) :
    LaurentPolynomial.expExpansion (1 / 4 : ℚ) (LaurentPolynomial.T k) = expSeries (k / 4) := by
  rw [LaurentPolynomial.expExpansion, LaurentPolynomial.eval₂_T, PowerSeries.expUnit_zpow,
    mul_one_div]
  rfl

/-- **The coloured Jones polynomials at `q = e^h`.** -/
theorem expExpansion_normalized_twistWord (n : ℕ) :
    LaurentPolynomial.expExpansion (1 / 4 : ℚ) (ColoredJones.normalized (n + 1) 3 twistWord) =
      atColour (n + 1 : ℕ) (PowerSeries.C Polynomial.X) *
        ∑ b ∈ Finset.range (n + 1), atColour (n + 1 : ℕ) (twistSummand b) := by
  set ψ := LaurentPolynomial.expExpansion (1 / 4 : ℚ) with hψ
  have h4 : ψ (LaurentPolynomial.T 4) = expSeries 1 := by
    rw [hψ, expExpansion_T]
    norm_num
  have hγ : ∀ N j : ℕ, ψ (gammaProd (LaurentPolynomial.T 4) N j) =
      ∏ i ∈ Finset.range N, (1 - expSeries (j + i + 1 : ℕ)) := fun N j => by
    rw [gammaProd, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow, h4, expSeries_one_pow]
  rw [normalized_twistWord_eq_doubleSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [twistSummand, innerSum]
  simp only [map_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by have := Finset.mem_range.1 ha; omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = a + c + e :=
    ⟨n - (a + c), by have := Finset.mem_range.1 hb; omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, innerSummand, gaussBinom_symm]
  simp only [map_mul, map_pow, map_neg, map_one, map_gaussBinom, atColour_map_C, atColour_C_X,
    atColour_pochSeries, hγ, h4, expSeries_one_pow]
  have e1 : ∏ i ∈ Finset.range (a + c), (1 - expSeries (e + i + 1 : ℕ)) =
      ∏ i ∈ Finset.range (a + c),
        (1 - expSeries (((a + c + e + 1 : ℕ) : ℚ) - (0 + i + 1 : ℕ))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [Nat.cast_add, Nat.cast_add e, Nat.cast_sub (by omega : i ≤ a + c - 1),
      Nat.cast_sub (by omega : 1 ≤ a + c)]
    congr 2
    push_cast
    ring
  have e2 : ∏ i ∈ Finset.range c, (1 - expSeries (e + i + 1 : ℕ)) =
      ∏ i ∈ Finset.range c,
        (1 - expSeries (((a + c + e + 1 : ℕ) : ℚ) - (a + i + 1 : ℕ))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [Nat.cast_add, Nat.cast_add e, Nat.cast_sub (by omega : i ≤ c - 1),
      Nat.cast_sub (by omega : 1 ≤ c)]
    congr 2
    push_cast
    ring
  rw [e1, e2, neg_pow (expSeries ((a + c + e + 1 : ℕ) : ℚ)), ← expSeries_one_pow (a + c + e + 1),
    ← pow_mul, expSeries_one_pow ((a + c + e + 1) * a), expSeries_one_pow]
  have hexp : expSeries (((a + c + e) * (1 + a) + a + (a + 1).choose 2 +
      (a + c + 1).choose 2 : ℕ) : ℚ) =
      expSeries ((a + c + e + 1 : ℕ) : ℚ) * expSeries (((a + c + 1).choose 2 : ℕ) - 1) *
        expSeries ((a + 1).choose 2 : ℕ) * expSeries (((a + c + e + 1) * a : ℕ) : ℚ) := by
    rw [← expSeries_add, ← expSeries_add, ← expSeries_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  have hsign : ((-1 : PowerSeries ℚ)) ^ (a + c) * (-1) ^ a = (-1) ^ c := by
    rw [pow_add, mul_comm ((-1 : PowerSeries ℚ) ^ a) ((-1) ^ c), mul_assoc, ← mul_pow]
    simp
  rw [← hsign]
  ring

/-- The doubling of the exponents of a Laurent polynomial. -/
noncomputable def doubleT : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.isUnit_T 2).unit

theorem doubleT_C_mul_T (r : ℚ) (k : ℤ) :
    doubleT (LaurentPolynomial.C r * LaurentPolynomial.T k) =
      LaurentPolynomial.C r * LaurentPolynomial.T (2 * k) := by
  rw [doubleT, LaurentPolynomial.eval₂_C_mul_T]
  congr 1
  have h : ∀ m : ℕ, (((LaurentPolynomial.isUnit_T (R := ℚ) 2).unit ^ m :
      ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T (2 * m) := fun m => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_comm]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← LaurentPolynomial.T_add]
    simp

theorem doubleT_invert (p : ℚ[T;T⁻¹]) :
    LaurentPolynomial.invert (doubleT p) = doubleT (LaurentPolynomial.invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [doubleT_C_mul_T, map_mul, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_T, doubleT_C_mul_T]
    congr 2
    ring

/-- The expansion at the origin of a monomial. -/
theorem expansionAtOrigin_C_mul_T (a : ℚ) (k : ℤ) :
    LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      HahnSeries.single k a := by
  rw [LaurentPolynomial.expansionAtOrigin, LaurentPolynomial.eval₂_C_mul_T,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, ← RatFunc.single_zpow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- The expansion at the origin of a Laurent polynomial has the same coefficients. -/
theorem coeff_expansionAtOrigin (p : ℚ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.expansionAtOrigin p).coeff k = p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq]; rfl
  | C_mul_T m a =>
    rw [expansionAtOrigin_C_mul_T, HahnSeries.coeff_single,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp_all

theorem expansionAtOrigin_ne_zero {p : ℚ[T;T⁻¹]} (hp : p ≠ 0) :
    LaurentPolynomial.expansionAtOrigin p ≠ 0 := by
  intro h
  apply hp
  ext k
  have := coeff_expansionAtOrigin p k
  rw [h, HahnSeries.coeff_zero] at this
  simpa using this.symm

/-- The balanced expansion depends on the fraction only. -/
theorem balancedExpansion_congr {a b a' b' : ℚ[T;T⁻¹]} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : a * b' = a' * b) :
    LaurentPolynomial.balancedExpansion a b = LaurentPolynomial.balancedExpansion a' b' := by
  funext k
  have hi : ∀ {p : ℚ[T;T⁻¹]}, p ≠ 0 → LaurentPolynomial.invert p ≠ 0 := fun hp =>
    (map_ne_zero_iff _ LaurentPolynomial.invert.injective).2 hp
  have e1 : LaurentPolynomial.expansionAtOrigin a / LaurentPolynomial.expansionAtOrigin b =
      LaurentPolynomial.expansionAtOrigin a' / LaurentPolynomial.expansionAtOrigin b' := by
    rw [div_eq_div_iff (expansionAtOrigin_ne_zero hb) (expansionAtOrigin_ne_zero hb'), ← map_mul,
      h, map_mul]
  have e2 : LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.invert a) /
        LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.invert b) =
      LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.invert a') /
        LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.invert b') := by
    rw [div_eq_div_iff (expansionAtOrigin_ne_zero (hi hb)) (expansionAtOrigin_ne_zero (hi hb')),
      ← map_mul, ← map_mul, ← map_mul, h, map_mul]
  rw [LaurentPolynomial.balancedExpansion, LaurentPolynomial.balancedExpansion, e1, e2]

/-- A polynomial at `x = T²`. -/
noncomputable def doublePoly (p : Polynomial ℚ) : ℚ[T;T⁻¹] := doubleT (Polynomial.toLaurent p)

/-- The expansion of a polynomial at `x = T²` is a power series. -/
theorem expansionAtOrigin_doublePoly (p : Polynomial ℚ) :
    LaurentPolynomial.expansionAtOrigin (doublePoly p) =
      ((Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) p : PowerSeries ℚ) :
        LaurentSeries ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [doublePoly, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a =>
    rw [doublePoly, Polynomial.toLaurent_C_mul_T, doubleT_C_mul_T, expansionAtOrigin_C_mul_T,
      Polynomial.aeval_monomial, ← pow_mul, map_mul, map_pow, PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, one_pow, zero_add, mul_one]
    simp [mul_comm]

/-- The constant term of a polynomial at `X²`. -/
theorem constantCoeff_aeval_sq (p : Polynomial ℚ) :
    PowerSeries.constantCoeff (Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) p) =
      p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, hp, hr]
  | monomial m a => cases m <;> simp [Polynomial.aeval_monomial]

/-- A polynomial of degree at most `K` reversed, as a Laurent polynomial. -/
theorem invert_toLaurent_mul_T {p : Polynomial ℚ} {K : ℕ} (hp : p.natDegree ≤ K) :
    LaurentPolynomial.invert (Polynomial.toLaurent p) * LaurentPolynomial.T (K : ℤ) =
      Polynomial.toLaurent (Polynomial.reflect K p) := by
  refine Polynomial.induction_with_natDegree_le (fun p => LaurentPolynomial.invert
      (Polynomial.toLaurent p) * LaurentPolynomial.T (K : ℤ) =
        Polynomial.toLaurent (Polynomial.reflect K p)) K ?_ ?_ ?_ p hp
  · simp
  · intro n a _ hn
    rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn, Polynomial.toLaurent_C_mul_X_pow,
      Polynomial.toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, mul_assoc, ← LaurentPolynomial.T_add, Nat.cast_sub hn,
      neg_add_eq_sub]
  · intro p q _ _ hp' hq'
    rw [map_add, map_add, add_mul, hp', hq', Polynomial.reflect_add, map_add]

/-- The value at `x = e^θ` of a polynomial. -/
theorem expandColour_toLaurent (p : Polynomial ℚ) :
    expandColour (Polynomial.toLaurent p) = xExp p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, expandColour_C_mul_T]
    simp [xExp, PowerSeries.coe_expUnit, expSeries, PowerSeries.exp_pow_eq_rescale_exp,
      ← Polynomial.C_mul_X_pow_eq_monomial]

/-- **The boundary values of the knot at `x ^ (1 / 2)`.** -/
theorem boundaryCoeff_twistKnot
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistKnotWord)) K₀)
    {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]}
    (hP : MelvinMorton.IsRozanskyExpansion K₀.toSphere Δ P) (k : ℕ) :
    GukovManolescu.boundaryCoeff Δ P k 1 = -(abelValue (thetaPoly k)) / 2 := by
  set castQ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hcast
  have hcc : ∀ f : ℤ[T;T⁻¹], PowerSeries.constantCoeff (expandColour (castQ f)) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 f : ℤ) : ℚ) := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
    | C_mul_T m a =>
      rw [hcast, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
        LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
        expandColour_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
      simp [PowerSeries.coe_expUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mul, PowerSeries.coeff_rescale]
  have hΔne : PowerSeries.constantCoeff (expandColour (castQ Δ)) ≠ 0 := by
    rw [hcc, hP.1.2.2]
    simp
  choose M N I hdeg hval hsum using exists_sum_coeff_twistSummand
  set d : PowerSeries ℚ := xExp sumDenominator with hd
  have hd0 : PowerSeries.constantCoeff d ≠ 0 := by
    have hc : PowerSeries.constantCoeff (expSeries 1) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
      simp
    simp [hd, xExp, sumDenominator, hc, map_ofNat]
    norm_num
  set W : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.mk fun j => xExp Polynomial.X * xExp (N j) * (d ^ M j)⁻¹ with hW
  have hval' : ∀ n : ℕ, 1 ≤ n →
      MelvinMorton.largeColourSeries Δ P n = evalColour n W := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hJ : ColoredJones.ofLink K₀.toSphere (n + 1) =
        ColoredJones.normalized (n + 1) 3 twistWord := by
      rw [ColoredJones.ofLink_eq_invert_normalized hK₀ (Knot.Link.IsotopicB.refl _)]
      show LaurentPolynomial.invert (ColoredJones.normalized (n + 1) (2 + 1)
        ((twistWord : List (Fin (2 + 1 - 1) × Bool)).map fun x => (x.1, !x.2))) = _
      rw [ColoredJones.normalized_mirror]
      exact LaurentPolynomial.invert.symm_apply_apply _
    rw [← hP.2.2 (n + 1) hn, hJ, expExpansion_normalized_twistWord]
    ext m
    set B := n + 1 + m + 1 + ∑ j ∈ Finset.range (m + 1), I j with hB
    have hext : ∑ b ∈ Finset.range (n + 1), atColour (n + 1 : ℕ) (twistSummand b) =
        ∑ b ∈ Finset.range B, atColour (n + 1 : ℕ) (twistSummand b) :=
      Finset.sum_subset (fun i hi => Finset.mem_range.2 (by
          have := Finset.mem_range.1 hi; omega))
        fun b _ hb => atColour_twistSummand_eq_zero (by omega)
          (by simpa using Nat.le_of_not_lt (fun h => hb (Finset.mem_range.2 h)))
    rw [hext, ← map_sum, ← map_mul, atColour, RingHom.comp_apply, coeff_evalColour,
      coeff_evalColour]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    congr 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, hW, PowerSeries.coeff_mk, map_mul,
      map_sum (PowerSeries.coeff j)]
    have hdvd := dvd_mul_of_dvd_right (hsum j B) (xExp Polynomial.X * (d ^ M j)⁻¹)
    have hinv : (d ^ M j)⁻¹ * d ^ M j = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [map_pow]; exact pow_ne_zero _ hd0)
    have hlt : m - j < B - I j := by
      have := Finset.single_le_sum (f := I) (fun i _ => Nat.zero_le _) hj
      omega
    have h0 := PowerSeries.X_pow_dvd_iff.1 hdvd (m - j) hlt
    have e : xExp Polynomial.X * (d ^ M j)⁻¹ * xExp (sumDenominator ^ M j *
          (∑ b ∈ Finset.range B, PowerSeries.coeff j (twistSummand b)) - N j) =
        xExp Polynomial.X * xExp (∑ b ∈ Finset.range B, PowerSeries.coeff j (twistSummand b)) -
          xExp Polynomial.X * xExp (N j) * (d ^ M j)⁻¹ := by
      rw [map_sub, map_mul, map_pow, ← hd]
      linear_combination
        (xExp Polynomial.X * xExp (∑ b ∈ Finset.range B, PowerSeries.coeff j (twistSummand b))) *
          hinv
    rw [e, map_sub, sub_eq_zero] at h0
    exact h0
  -- both sides come from one series in two variables
  set D := expandColour (castQ Δ) with hD
  set V : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.mk fun j => expandColour (P j) * D⁻¹ ^ (2 * j + 1) with hV
  have hQ : ∀ j, PowerSeries.coeff j V * D ^ (2 * j + 1) = expandColour (P j) := fun j => by
    rw [hV, PowerSeries.coeff_mk, mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel _ hΔne,
      one_pow, mul_one]
  have hWV : V - W = 0 := eq_zero_of_forall_evalColour _ (N₀ := 1) fun n hn => by
    rw [map_sub, ← largeColourSeries_eq_evalColour hΔne hQ, hval' n hn, sub_self]
  have hcross : P k * Polynomial.toLaurent sumDenominator ^ M k =
      Polynomial.toLaurent (Polynomial.X * N k) * castQ Δ ^ (2 * k + 1) := by
    refine expandColour_injective ?_
    rw [map_mul, map_mul, map_pow, map_pow, expandColour_toLaurent, expandColour_toLaurent,
      ← hQ k, sub_eq_zero.1 hWV, hW, PowerSeries.coeff_mk, ← hD, ← hd, map_mul]
    have hinv : (d ^ M k)⁻¹ * d ^ M k = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [map_pow]; exact pow_ne_zero _ hd0)
    linear_combination (xExp Polynomial.X * xExp (N k) * D ^ (2 * k + 1)) * hinv
  -- the balanced expansion of the fraction `x N / D ^ M`
  have hΔ2 : LaurentPolynomial.eval₂ ((LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]).comp
      (Int.castRingHom ℚ)) (LaurentPolynomial.isUnit_T 2).unit Δ = doubleT (castQ Δ) := by
    clear hP hΔne hval' hD D hV V hQ hWV hcross
    induction Δ using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m a =>
      rw [hcast, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
        LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, doubleT,
        LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
      rfl
  have hinj : ∀ p : Polynomial ℚ, p.eval 0 ≠ 0 → doublePoly p ≠ 0 := by
    intro p hp h
    have := congrArg (fun f => (LaurentPolynomial.expansionAtOrigin f).coeff 0) h
    simp only [expansionAtOrigin_doublePoly, map_zero, HahnSeries.coeff_zero] at this
    apply hp
    rw [← constantCoeff_aeval_sq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [PowerSeries.coeff_coe] using this
  have hDM : doublePoly (sumDenominator ^ M k) ≠ 0 := hinj _ (by simp [sumDenominator])
  have hden : LaurentPolynomial.eval₂ ((LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]).comp
      (Int.castRingHom ℚ)) (LaurentPolynomial.isUnit_T 2).unit Δ ^ (2 * k + 1) ≠ 0 := by
    refine pow_ne_zero _ ?_
    rw [hΔ2]
    intro h
    apply hΔne
    rw [hD, ← expandAtExp_doubleExponents]
    have h' : doubleExponents (castQ Δ) = doubleT (castQ Δ) := rfl
    rw [h', h, map_zero, map_zero]
  rw [GukovManolescu.boundaryCoeff, ← doubleT, balancedExpansion_congr hden hDM
    (a' := (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doublePoly (Polynomial.X * N k))
    (by rw [hΔ2, doublePoly, doublePoly, map_pow, map_pow, mul_assoc, mul_assoc, ← map_pow doubleT,
          ← map_pow doubleT, ← map_mul doubleT, ← map_mul doubleT, hcross])]
  -- the expansion at infinity, by the symmetry of the denominator
  have hinvD : LaurentPolynomial.invert (Polynomial.toLaurent sumDenominator) *
      LaurentPolynomial.T 2 = Polynomial.toLaurent sumDenominator := by
    rw [sumDenominator]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, LaurentPolynomial.T_pow,
      add_mul, sub_mul, mul_assoc, ← LaurentPolynomial.T_add]
    norm_num
    ring
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℚ,
      LaurentPolynomial.invert (Polynomial.toLaurent (N k)) *
        LaurentPolynomial.T ((2 * M k - 2 : ℕ) : ℤ) = Polynomial.toLaurent R :=
    ⟨_, invert_toLaurent_mul_T (by have := hdeg k; omega)⟩
  have hinf : LaurentPolynomial.invert
        ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doublePoly (Polynomial.X * N k)) *
          doublePoly (sumDenominator ^ M k) =
      ((LaurentPolynomial.T 1 - LaurentPolynomial.T 3) * doublePoly R) *
        LaurentPolynomial.invert (doublePoly (sumDenominator ^ M k)) := by
    have h1 : doublePoly (sumDenominator ^ M k) =
        LaurentPolynomial.invert (doublePoly (sumDenominator ^ M k)) *
          LaurentPolynomial.T (4 * (M k : ℤ)) := by
      rw [doublePoly, map_pow Polynomial.toLaurent, map_pow doubleT, map_pow, doubleT_invert,
        show (LaurentPolynomial.T (4 * (M k : ℤ)) : ℚ[T;T⁻¹]) =
          doubleT (LaurentPolynomial.T 2) ^ M k by
        rw [← one_mul (LaurentPolynomial.T 2 : ℚ[T;T⁻¹]),
          ← map_one (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]), doubleT_C_mul_T, map_one, one_mul,
          LaurentPolynomial.T_pow]
        congr 1; ring,
        ← mul_pow, ← map_mul, hinvD]
    have hR' : doublePoly R = LaurentPolynomial.invert (doublePoly (N k)) *
        LaurentPolynomial.T (4 * (M k : ℤ) - 4) := by
      rw [doublePoly, doublePoly, ← hR, map_mul doubleT, doubleT_invert]
      congr 1
      rw [← one_mul (LaurentPolynomial.T _ : ℚ[T;T⁻¹]),
        ← map_one (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]), doubleT_C_mul_T, map_one, one_mul]
      have := hdeg k
      rw [Nat.cast_sub (by omega)]
      push_cast
      congr 1
      ring
    have hX : doublePoly (Polynomial.X * N k) = LaurentPolynomial.T 2 * doublePoly (N k) := by
      rw [doublePoly, doublePoly, map_mul, map_mul, Polynomial.toLaurent_X,
        ← one_mul (LaurentPolynomial.T 1 : ℚ[T;T⁻¹]),
        ← map_one (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]), doubleT_C_mul_T, map_one, one_mul]
      norm_num
    nth_rewrite 1 [h1]
    rw [hR', hX, map_mul, map_sub, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_T]
    have key : ((LaurentPolynomial.T (-1) - LaurentPolynomial.T (- -1)) *
          LaurentPolynomial.T (-2) * LaurentPolynomial.T (4 * (M k : ℤ)) : ℚ[T;T⁻¹]) =
        (LaurentPolynomial.T 1 - LaurentPolynomial.T 3) *
          LaurentPolynomial.T (4 * (M k : ℤ) - 4) := by
      simp only [sub_mul, ← LaurentPolynomial.T_add]
      congr 2 <;> ring
    linear_combination (LaurentPolynomial.invert (doublePoly (N k)) *
      LaurentPolynomial.invert (doublePoly (sumDenominator ^ M k))) * key
  rw [LaurentPolynomial.balancedExpansion]
  have hE2 : LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.invert
        ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doublePoly (Polynomial.X * N k))) /
        LaurentPolynomial.expansionAtOrigin
          (LaurentPolynomial.invert (doublePoly (sumDenominator ^ M k))) =
      LaurentPolynomial.expansionAtOrigin
          ((LaurentPolynomial.T 1 - LaurentPolynomial.T 3) * doublePoly R) /
        LaurentPolynomial.expansionAtOrigin (doublePoly (sumDenominator ^ M k)) := by
    rw [div_eq_div_iff (expansionAtOrigin_ne_zero
      ((map_ne_zero_iff _ LaurentPolynomial.invert.injective).2 hDM))
      (expansionAtOrigin_ne_zero hDM), ← map_mul, ← map_mul, hinf]
  rw [hE2]
  -- both expansions are power series times small powers of `T`
  set q : Polynomial ℚ →+* PowerSeries ℚ :=
    (Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2)).toRingHom with hq
  have hEq : ∀ p, LaurentPolynomial.expansionAtOrigin (doublePoly p) =
      ((q p : PowerSeries ℚ) : LaurentSeries ℚ) := expansionAtOrigin_doublePoly
  have hq0 : ∀ p : Polynomial ℚ, PowerSeries.constantCoeff (q p) = p.eval 0 :=
    constantCoeff_aeval_sq
  set u := q (sumDenominator ^ M k) with hu
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [hu, hq0]; simp [sumDenominator]
  have hdiv : ∀ p : Polynomial ℚ, LaurentPolynomial.expansionAtOrigin (doublePoly p) /
      LaurentPolynomial.expansionAtOrigin (doublePoly (sumDenominator ^ M k)) =
      ((q p * u⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) := fun p => by
    rw [div_eq_iff (expansionAtOrigin_ne_zero hDM), hEq, hEq, ← PowerSeries.coe_mul, mul_assoc,
      PowerSeries.inv_mul_cancel _ hu0, mul_one]
  have hTs : ∀ i : ℤ, LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.T i) =
      HahnSeries.single i (1 : ℚ) := fun i => by
    rw [LaurentPolynomial.expansionAtOrigin, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, ← RatFunc.single_zpow]
  have hshift : ∀ (i j : ℤ) (f : PowerSeries ℚ), j < i →
      (HahnSeries.single i (1 : ℚ) * (f : LaurentSeries ℚ)).coeff j = 0 := fun i j f h => by
    rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos (by omega)]
  have hX : q (Polynomial.X * N k) = PowerSeries.X ^ 2 * q (N k) := by
    simp [hq, map_mul]
  rw [map_mul, map_mul, mul_div_assoc, mul_div_assoc, hdiv, hdiv, hX, map_sub, map_sub, hTs, hTs,
    hTs, sub_mul, sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    hshift 3 (-1) _ (by norm_num), hshift 1 (-1) _ (by norm_num), mul_assoc,
    PowerSeries.coe_mul (PowerSeries.X ^ 2), PowerSeries.coe_pow, HahnSeries.ofPowerSeries_X,
    HahnSeries.single_pow, ← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, one_pow, one_mul, hshift _ 1 _ (by norm_num),
    HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_neg (by norm_num)]
  norm_num
  rw [hq0, hu, hq0, hval]
  simp [sumDenominator]
  field_simp

/-- **No Borel sum.**  The knot `5₂` has no Borel sum at `x ^ (1 / 2)` along the negative axis. -/
theorem not_exists_borelSum_series :
    ¬ ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
        ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
          ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ), ∀ m : ℤ, Odd m → 0 < m →
            GukovManolescu.IsTwoPowerIntegral c d (f m) ∧
            GukovManolescu.ConvergesInUnitDisc (f m) ∧
            ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Ioo (-δ) 0,
              PowerSeries.HasBorelSum
                (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k m : ℂ))
                (h : ℂ) ((GukovManolescu.evalExp (f m) h / 2 : ℝ) : ℂ) := by
  intro hall
  obtain ⟨K₀, hK₀⟩ := exists_isClosure_twistKnotWord
  obtain ⟨⟨Δ, hΔ, -⟩, h⟩ := hall K₀.toSphere
  obtain ⟨⟨P, hP, -⟩, h'⟩ := h Δ hΔ
  obtain ⟨c, d, f, hf⟩ := h' P hP
  obtain ⟨-, -, δ, hδ, hsum⟩ := hf 1 odd_one one_pos
  obtain ⟨g, hg, han, -⟩ := hsum (-δ / 2) ⟨by linarith, by linarith⟩
  -- the function on the positive axis
  set β : ℕ → ℝ := fun k => (((-1) ^ k * abelValue (thetaPoly k) / k ! : ℚ) : ℝ) with hβ
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by
    rw [hβ]
    exact Rat.cast_nonneg.2
      (div_nonneg (le_trans (by positivity) (le_abelValue_thetaPoly k)) (Nat.cast_nonneg _))
  set G : ℂ → ℂ := fun z => -2 * g (-z) with hG
  have hG' : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ fun k => (β k : ℂ)) 0 := by
    rw [hasFPowerSeriesAt_iff] at hg ⊢
    have ht : Filter.Tendsto (fun z : ℂ => -z) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    refine (ht.eventually hg).mono fun z hz => ?_
    simp only [zero_add] at hz ⊢
    have e : (fun n : ℕ =>
          z ^ n • (FormalMultilinearSeries.ofScalars ℂ fun k => (β k : ℂ)).coeff n) =
        fun n => -2 * ((-z) ^ n • (PowerSeries.borelSeries
          (PowerSeries.mk fun k => (GukovManolescu.boundaryCoeff Δ P k 1 : ℂ))).coeff n) := by
      funext n
      simp only [FormalMultilinearSeries.coeff_ofScalars, PowerSeries.borelSeries,
        PowerSeries.borelTransform, PowerSeries.coeff_mk, smul_eq_mul,
        boundaryCoeff_twistKnot hK₀ hP, hβ]
      rw [neg_pow z]
      push_cast
      ring
    rw [e]
    exact hz.mul_left _
  have hGan : ∀ u : ℝ, 0 ≤ u → AnalyticAt ℂ G u := by
    intro u hu
    have hu' := han (2 * u / δ) (by positivity)
    rw [Circle.exp_zero, Circle.coe_one, mul_one, ← Complex.ofReal_mul,
      show 2 * u / δ * (-δ / 2) = -u by field_simp, Complex.ofReal_neg] at hu'
    exact analyticAt_const.mul (hu'.fun_comp (by fun_prop))
  have hsum' := (summable_of_analyticAt_ray hβ0 hG' hGan (u := 64) (by norm_num))
  have hlow : ∀ k, (1 / 2 : ℝ) ≤ β k * 64 ^ k := by
    intro k
    have h1 := le_abelValue_thetaPoly k
    have h2 : (k ! : ℚ) * k ! ≤ (2 * k) ! := by
      rw [two_mul]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k k)
    have h3 : (1 / 2 : ℚ) ≤ (-1) ^ k * abelValue (thetaPoly k) / k ! * 64 ^ k := by
      have hk : (0 : ℚ) < k ! := by exact_mod_cast k.factorial_pos
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      nlinarith
    rw [hβ]
    have h4 := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at h4 ⊢
    exact h4
  have := hsum'.tendsto_atTop_zero
  have h5 := ge_of_tendsto this (Filter.Eventually.of_forall hlow)
  norm_num at h5

end ConjectureProofs.GukovManolescu
