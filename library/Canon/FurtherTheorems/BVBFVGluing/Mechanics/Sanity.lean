/-
Tests for first-order quantum mechanics on an interval.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.Pairing
import Canon.FurtherTheorems.BVBFVGluing.Mechanics

/-!
# Tests for first-order quantum mechanics

* The star product has the values of the source on positions and momenta, is associative, and is
  the product of operators whose momenta stand to the left of the positions.
* Without a Hamiltonian the state is the kernel of the identity.  In general it is this kernel times
  a star exponential; for a free particle it is an exponential.
* The kernel of the identity is a unit for the pairing.  The pairing integrates by parts with the
  weight `exp ((i/ħ) ∑ pᵢ qⁱ)`, and the states of adjacent intervals have the state of their union
  as pairing.  Two series need not have a pairing.
-/

noncomputable section

namespace FurtherTheorems.BVBFVGluing.MechanicsSanity

open BVBFV MvPolynomial

variable {κ : Type} [Fintype κ]

/-! ### The star product -/

/-- The constant `1` is a unit of the star product. -/
theorem starProduct_one (f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) :
    starProduct f 1 = f ∧ starProduct 1 f = f :=
  ⟨by rw [← C_1, starProduct_C, one_smul], one_starProduct f⟩

/-- **The star products of positions and momenta**: `qˢ ⋆ pᵣ = qˢ pᵣ + i ħ δ`, and the other
products are those of polynomials. -/
theorem starProduct_variables [DecidableEq κ] (s r : κ) :
    starProduct (X (Sum.inl s)) (X (Sum.inr r)) =
        X (Sum.inl s) * X (Sum.inr r) + C (if s = r then hbarMonomial Complex.I 1 else 0) ∧
      starProduct (X (Sum.inr s)) (X (Sum.inl r)) = X (Sum.inr s) * X (Sum.inl r) ∧
      starProduct (X (Sum.inr s)) (X (Sum.inr r)) = X (Sum.inr s) * X (Sum.inr r) ∧
      starProduct (X (Sum.inl s)) (X (Sum.inl r)) = X (Sum.inl s) * X (Sum.inl r) := by
  have hp (f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) : starProduct (X (Sum.inr s)) f =
      X (Sum.inr s) * f := by
    rw [← mul_one (X (Sum.inr s)), starProduct_momentum_mul, one_starProduct, mul_one]
  refine ⟨?_, hp _, hp _, ?_⟩
  · rw [← one_mul (X (Sum.inr r)), starProduct_mul_momentum, (starProduct_one _).1, rightMomentum,
      pderiv_X, mul_comm, one_mul]
    by_cases h : s = r
    · subst h
      simp [smul_eq_C_mul]
    · simp [h]
  · rw [← one_mul (X (Sum.inl r)), starProduct_mul_position, (starProduct_one _).1, one_mul]

/-- The star product of the squares of a position and its momentum: `q² ⋆ p² = q² p² + 4 i ħ q p -
2 ħ²`. -/
theorem starProduct_squares (i : κ) :
    starProduct (X (Sum.inl i) ^ 2) (X (Sum.inr i) ^ 2) =
      X (Sum.inl i) ^ 2 * X (Sum.inr i) ^ 2 +
        C (hbarMonomial (4 * Complex.I) 1) * (X (Sum.inl i) * X (Sum.inr i)) -
          C (hbarMonomial 2 2) := by
  have h4 : hbarMonomial (4 * Complex.I) 1 = 4 * hbarMonomial Complex.I 1 := by
    rw [hbarMonomial, map_mul, mul_assoc, hbarMonomial, map_ofNat]
  have h2 : hbarMonomial 2 2 = -(2 * hbarMonomial Complex.I 1 ^ 2) := by
    rw [sq, hbarMonomial_mul, Complex.I_mul_I, hbarMonomial, hbarMonomial, map_neg, map_one,
      map_ofNat]
    norm_num
  have hX : pderiv (R := LaurentPolynomial ℂ) (Sum.inl i) (X (Sum.inr i)) = 0 :=
    pderiv_X_of_ne (Sum.inr_ne_inl : (Sum.inr i : κ ⊕ κ) ≠ Sum.inl i)
  rw [sq (X (Sum.inr i)), sq (X (Sum.inl i)), ← one_mul (X (Sum.inr i) * X (Sum.inr i)),
    ← mul_assoc, starProduct_mul_momentum, starProduct_mul_momentum, (starProduct_one _).1,
    rightMomentum, rightMomentum, h4, h2]
  simp only [map_add, Derivation.leibniz, pderiv_X_self, pderiv_C, hX, smul_eq_C_mul, smul_eq_mul,
    map_mul, map_neg, map_pow, map_ofNat, Derivation.map_one_eq_zero]
  ring

/-- The star product is associative. -/
theorem starProduct_associative (f g h : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) :
    starProduct (starProduct f g) h = starProduct f (starProduct g h) :=
  starProduct_assoc f g h

/-- **The star product is the product of operators** on the functions of `p`, where `p` multiplies
and stands to the left of `q`, which acts as `i ħ ∂/∂p`. -/
theorem exists_operator_starProduct :
    ∃ Op : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
        Module.End (LaurentPolynomial ℂ) (MvPolynomial κ (LaurentPolynomial ℂ)),
      Op 1 = 1 ∧ (∀ i f φ, Op (X (Sum.inr i) * f) φ = X i * Op f φ) ∧
        (∀ i f φ, Op (f * X (Sum.inl i)) φ = Op f (hbarMonomial Complex.I 1 • pderiv i φ)) ∧
          ∀ f g, Op (starProduct f g) = Op f * Op g := by
  let ev : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) →ₐ[LaurentPolynomial ℂ]
    MvPolynomial κ (LaurentPolynomial ℂ) := aeval (Sum.elim 0 X)
  have hev (φ) : ev (rename Sum.inr φ) = φ := by
    rw [aeval_rename]
    exact aeval_X_left_apply φ
  have hl (i) : ev (X (Sum.inl i)) = 0 := aeval_X _ _
  have hr (i) : ev (X (Sum.inr i)) = X i := aeval_X _ _
  have hrestrict (f h) : ev (starProduct f h) = ev (starProduct f (rename Sum.inr (ev h))) := by
    induction h using MvPolynomial.induction_on generalizing f with
    | C r => simp [ev]
    | add h h' ih ih' => rw [starProduct_add, map_add, ih, ih', map_add, map_add, starProduct_add,
        map_add]
    | mul_X h s ih =>
      rcases s with i | i
      · have h0 : starProduct f 0 = 0 := by rw [← C_0, starProduct_C, zero_smul, C_0]
        rw [starProduct_mul_position, map_mul, map_mul, hl, mul_zero, mul_zero, map_zero, h0,
          map_zero]
      · rw [starProduct_mul_momentum, ih, map_mul, hr, map_mul, rename_X, starProduct_mul_momentum]
  have hposition (f g : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) (i : κ) :
      starProduct (f * X (Sum.inl i)) g = starProduct f g * X (Sum.inl i) +
        hbarMonomial Complex.I 1 • starProduct f (pderiv (Sum.inr i) g) := by
    have h : starProduct (X (Sum.inl i)) g = g * X (Sum.inl i) +
        hbarMonomial Complex.I 1 • pderiv (Sum.inr i) g := by
      classical
      have h1 : starTerm 1 (X (Sum.inl i)) g = pderiv (Sum.inr i) g := by
        simp [starTerm_succ, starTerm_zero, pderiv_X, Pi.single_apply]
      rw [starProduct_eq_sum g (N := 2) (by rw [totalDegree_X]; exact one_lt_two),
        Finset.sum_range_succ, Finset.sum_range_one, starTerm_zero, h1, mul_comm g]
      simp [hbarMonomial]
    have hf : f * X (Sum.inl i) = starProduct f (X (Sum.inl i)) := by
      rw [← one_mul (X (Sum.inl i)), starProduct_mul_position, (starProduct_one f).1, one_mul]
    rw [hf, starProduct_assoc, h, starProduct_add, starProduct_mul_position, starProduct_smul]
  refine ⟨LinearMap.mk₂ _ (fun f φ => ev (starProduct f (rename Sum.inr φ)))
    (fun f f' φ => by rw [add_starProduct, map_add])
    (fun c f φ => by rw [smul_starProduct, map_smul])
    (fun f φ φ' => by rw [map_add, starProduct_add, map_add])
    (fun c f φ => by rw [map_smul, starProduct_smul, map_smul]), ?_, fun i f φ => ?_,
    fun i f φ => ?_, fun f g => ?_⟩
  · refine LinearMap.ext fun φ => ?_
    rw [LinearMap.mk₂_apply, one_starProduct, hev]
    rfl
  · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, starProduct_momentum_mul, map_mul, hr]
  · rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, hposition, map_add, map_mul, hl, mul_zero,
      zero_add, pderiv_rename Sum.inr_injective, map_smul, map_smul, starProduct_smul, map_smul]
  · refine LinearMap.ext fun φ => ?_
    rw [LinearMap.mk₂_apply, Module.End.mul_apply, LinearMap.mk₂_apply, LinearMap.mk₂_apply,
      starProduct_assoc, hrestrict]

/-! ### The states -/

variable {t₁ t₂ t₃ : ℝ}

theorem coeff_zero_phaseFactor : MvPowerSeries.coeff 0 (phaseFactor κ) = 1 := by
  classical
  have h := coeff_phaseFactor (0 : κ →₀ ℕ) 0
  have h0 : (Finsupp.sumElim 0 0 : κ ⊕ κ →₀ ℕ) = 0 := by ext (i | i) <;> rfl
  rw [h0, if_pos rfl] at h
  rw [h]
  simp [hbarMonomial]

/-- The series of the state without a Hamiltonian are constant. -/
theorem coeff_coeff_mechanicsState_zero (h : t₁ ≤ t₂) (a : κ ⊕ κ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff a (mechanicsState 0 t₁ t₂)) =
      if k = 0 then MvPowerSeries.coeff a (phaseFactor κ) else 0 := by
  rw [coeff_mechanicsState, volume_orderedTimes k h]
  rcases k with _ | k
  · have h1 : hbarMonomial 1 0 = 1 := by simp [hbarMonomial]
    simp [h1]
  · have h0 (f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) : starProduct 0 f = 0 := by
      rw [← zero_smul (LaurentPolynomial ℂ) (1 : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)),
        smul_starProduct, zero_smul, zero_smul]
    simp [Function.iterate_succ_apply', h0]

/-- **Without a Hamiltonian** the state is `exp (-(i/ħ) ∑ pᵢ qⁱ)`, the kernel of the identity. -/
theorem coeff_mechanicsState_zero [DecidableEq κ] (h : t₁ ≤ t₂) (a b : κ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a b) (mechanicsState 0 t₁ t₂)) =
      if k = 0 ∧ a = b then hbarMonomial ((-Complex.I) ^ a.degree / ∏ i, (a i).factorial)
        (-a.degree) else 0 := by
  rw [coeff_coeff_mechanicsState_zero h, coeff_phaseFactor, ite_and]

/-- The star exponential `exp⋆ ((i/ħ) t H)`. -/
def starExponential (H : MvPolynomial (κ ⊕ κ) ℂ) (t : ℝ) : MvPowerSeries (κ ⊕ κ) StateRing :=
  fun a => PowerSeries.mk fun k => hbarMonomial ((Complex.I * t) ^ k / k.factorial) (-k) *
    coeff a ((starProduct (H.map LaurentPolynomial.C))^[k] 1)

theorem coeff_starExponential (H : MvPolynomial (κ ⊕ κ) ℂ) (t : ℝ) (a : κ ⊕ κ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff a (starExponential H t)) =
      hbarMonomial ((Complex.I * t) ^ k / k.factorial) (-k) *
        coeff a ((starProduct (H.map LaurentPolynomial.C))^[k] 1) := by
  rw [MvPowerSeries.coeff_apply, starExponential, PowerSeries.coeff_mk]

/-- **The state is the kernel of the identity times the star exponential** of the Hamiltonian with
the factor `(i/ħ) (t₂ - t₁)`. -/
theorem mechanicsState_eq_mul (H : MvPolynomial (κ ⊕ κ) ℂ) (h : t₁ ≤ t₂) :
    mechanicsState H t₁ t₂ = mechanicsState 0 t₁ t₂ * starExponential H (t₂ - t₁) := by
  classical
  refine MvPowerSeries.ext fun a => PowerSeries.ext fun k => ?_
  rw [coeff_mechanicsState, volume_orderedTimes k h, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, k) (by simp)]
  · rw [coeff_coeff_mechanicsState_zero h, if_pos rfl, coeff_starExponential, coeff_coe,
      mul_left_comm]
    congr 3
    rw [mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, mul_div_assoc]
  · rintro ⟨i, j⟩ hij hne
    rw [coeff_coeff_mechanicsState_zero h, if_neg, zero_mul]
    rintro rfl
    exact hne (by simpa using hij)

/-- **For a free particle**, and for every Hamiltonian `H (p)`, the star exponential is the
exponential. -/
theorem coeff_starExponential_rename (H : MvPolynomial κ ℂ) (t : ℝ) (a : κ ⊕ κ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff a (starExponential (rename Sum.inr H) t)) =
      hbarMonomial ((Complex.I * t) ^ k / k.factorial) (-k) *
        LaurentPolynomial.C (coeff a (rename Sum.inr H ^ k)) := by
  have hmul (f : MvPolynomial κ (LaurentPolynomial ℂ)) (g) :
      starProduct (rename Sum.inr f) g = rename Sum.inr f * g := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [rename_C, ← mul_one (C c), C_mul', smul_starProduct, one_starProduct,
        smul_mul_assoc, one_mul]
    | add f f' hf hf' => rw [map_add, add_starProduct, hf, hf', add_mul]
    | mul_X f i hf => rw [map_mul, rename_X, mul_comm, starProduct_momentum_mul, hf, mul_assoc]
  have hpow : (starProduct ((rename Sum.inr H : MvPolynomial (κ ⊕ κ) ℂ).map
      LaurentPolynomial.C))^[k] 1 = (rename Sum.inr H ^ k).map LaurentPolynomial.C := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_rename, hmul, ← map_rename, ← map_mul,
        pow_succ']
  rw [coeff_starExponential, hpow, coeff_map]

/-- **A constant Hamiltonian** `c` multiplies the state by `exp ((i/ħ) c (t₂ - t₁))`. -/
theorem coeff_zero_mechanicsState_C (c : ℂ) (h : t₁ ≤ t₂) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff 0
        (mechanicsState (C c : MvPolynomial (κ ⊕ κ) ℂ) t₁ t₂)) =
      hbarMonomial ((Complex.I * c * (t₂ - t₁ : ℝ)) ^ k / k.factorial) (-k) := by
  have hpow : (starProduct ((C c : MvPolynomial (κ ⊕ κ) ℂ).map LaurentPolynomial.C))^[k] 1 =
      C (LaurentPolynomial.C (c ^ k)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_C, starProduct_C, smul_eq_C_mul,
        ← C_mul, ← map_mul, pow_succ]
  have hC (x : ℂ) : LaurentPolynomial.C x = hbarMonomial x 0 := by simp [hbarMonomial]
  rw [coeff_mechanicsState, volume_orderedTimes k h, hpow, coe_C, MvPowerSeries.coeff_mul_C,
    coeff_zero_phaseFactor, one_mul, hC, hbarMonomial_mul, add_zero, mul_pow, mul_pow,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  congr 1
  ring

/-- For `H = q p` the order of the factors matters: at second order the coefficient of `q p` in the
state is `(i/ħ) ^ 2 (t₂ - t₁) ^ 2 / 2` times `i ħ`. -/
theorem coeff_mechanicsState_dilation (h : t₁ ≤ t₂) :
    PowerSeries.coeff 2 (MvPowerSeries.coeff
      (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1)
        (mechanicsState (X (Sum.inl ()) * X (Sum.inr ()) : MvPolynomial (Unit ⊕ Unit) ℂ) t₁ t₂)) =
      hbarMonomial (-Complex.I * (t₂ - t₁ : ℝ) ^ 2 / 2) (-1) := by
  have hstar : starProduct (X (Sum.inl ()) * X (Sum.inr ())) (X (Sum.inl ()) * X (Sum.inr ())) =
      hbarMonomial Complex.I 1 • (X (Sum.inl ()) * X (Sum.inr ())) +
        X (Sum.inr ()) * X (Sum.inr ()) * X (Sum.inl ()) * X (Sum.inl ()) := by
    rw [mul_comm, starProduct_momentum_mul, mul_comm (X (Sum.inr ())), starProduct_mul_position,
      ← one_mul (X (Sum.inr ())), starProduct_mul_momentum, (starProduct_one _).1, rightMomentum]
    simp [smul_eq_C_mul]
    ring
  have hmap : (X (Sum.inl ()) * X (Sum.inr ()) : MvPolynomial (Unit ⊕ Unit) ℂ).map
      LaurentPolynomial.C = X (Sum.inl ()) * X (Sum.inr ()) := by
    rw [map_mul, map_X, map_X]
  have hfirst : MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1)
      (phaseFactor Unit * (MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ()))) = 1 := by
    rw [← mul_assoc, coeff_add_single_mul_X, ← zero_add (Finsupp.single (Sum.inl ()) 1),
      coeff_add_single_mul_X, coeff_zero_phaseFactor]
  have hsecond : MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1)
      (phaseFactor Unit * (MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.X (Sum.inr ()) *
        MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inl ()))) = 0 := by
    rw [← mul_assoc, ← mul_assoc, add_comm, coeff_add_single_mul_X, coeff_mul_X_eq_zero]
    simp
  rw [coeff_mechanicsState, volume_orderedTimes 2 h, Function.iterate_succ_apply',
    Function.iterate_one, (starProduct_one _).1, hmap, hstar]
  simp only [coe_add, coe_smul, coe_mul, coe_X, mul_add, mul_smul_comm, map_add, map_smul, hfirst,
    hsecond, add_zero, smul_eq_mul, mul_one, hbarMonomial_mul]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.I_sq]
  simp
  ring

/-! ### The pairing -/

/-- **The kernel of the identity is a unit** for the pairing of states. -/
theorem isMechanicsPairing_identity (h : t₁ ≤ t₂) (ψ : MvPowerSeries (κ ⊕ κ) StateRing) :
    IsMechanicsPairing (mechanicsState 0 t₁ t₂) ψ ψ ∧
      IsMechanicsPairing ψ (mechanicsState 0 t₁ t₂) ψ := by
  classical
  have hmul (f : StateRing) (a : κ ⊕ κ →₀ ℕ) (k : ℕ) :
      PowerSeries.coeff k (MvPowerSeries.coeff a (mechanicsState 0 t₁ t₂) * f) =
        MvPowerSeries.coeff a (phaseFactor κ) * PowerSeries.coeff k f := by
    have hC : MvPowerSeries.coeff a (mechanicsState 0 t₁ t₂) =
        PowerSeries.C (MvPowerSeries.coeff a (phaseFactor κ)) := PowerSeries.ext fun k => by
      rw [coeff_coeff_mechanicsState_zero h, PowerSeries.coeff_C]
    rw [hC, PowerSeries.coeff_C_mul]
  refine ⟨fun a b k => ?_, fun a b k => ?_⟩
  · simp only [hmul, ← mul_assoc, pairingWeight_mul_coeff_phaseFactor, ite_mul, zero_mul, one_mul]
    refine ⟨(Set.finite_singleton a).subset fun m hm => by_contra fun h => hm (if_neg h), ?_⟩
    rw [finsum_eq_single _ a fun m hm => if_neg hm, if_pos rfl]
  · have hsymm (m : κ →₀ ℕ) : MvPowerSeries.coeff (Finsupp.sumElim m b) (phaseFactor κ) =
        MvPowerSeries.coeff (Finsupp.sumElim b m) (phaseFactor κ) := by
      rw [coeff_phaseFactor, coeff_phaseFactor]
      by_cases hm : m = b
      · rw [hm]
      · rw [if_neg hm, if_neg (Ne.symm hm)]
    simp only [mul_comm (MvPowerSeries.coeff _ ψ), hmul, hsymm, ← mul_assoc,
      pairingWeight_mul_coeff_phaseFactor, ite_mul, zero_mul, one_mul]
    refine ⟨(Set.finite_singleton b).subset fun m hm => by_contra fun h => hm (if_neg h), ?_⟩
    rw [finsum_eq_single _ b fun m hm => if_neg hm, if_pos rfl]

/-- Two series have at most one pairing. -/
theorem isMechanicsPairing_unique {ψ₁ ψ₂ ψ ψ' : MvPowerSeries (κ ⊕ κ) StateRing}
    (h : IsMechanicsPairing ψ₁ ψ₂ ψ) (h' : IsMechanicsPairing ψ₁ ψ₂ ψ') : ψ = ψ' := by
  refine MvPowerSeries.ext fun n => PowerSeries.ext fun k => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective n
  exact (h a b k).2.trans (h' a b k).2.symm

/-- **The states of adjacent intervals** have the state of their union as pairing. -/
theorem isMechanicsPairing_states (H : MvPolynomial (κ ⊕ κ) ℂ) (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₃) :
    IsMechanicsPairing (mechanicsState H t₁ t₂) (mechanicsState H t₂ t₃)
      (mechanicsState H t₁ t₃) :=
  isMechanicsPairing_mechanicsState H h₁ h₂

/-- **Integration by parts** with the weight `exp ((i/ħ) ∑ pᵢ qⁱ)`: a derivative by `pⱼ` on the
first factor goes over to `-(i/ħ) qʲ` on the second. -/
theorem isMechanicsPairing_pderiv (ψ₁ ψ₂ ψ : MvPowerSeries (κ ⊕ κ) StateRing) (j : κ) :
    IsMechanicsPairing (MvPowerSeries.pderiv _ (Sum.inr j) ψ₁) ψ₂ ψ ↔
      IsMechanicsPairing ψ₁ (PowerSeries.C (hbarMonomial (-Complex.I) (-1)) •
        (ψ₂ * MvPowerSeries.X (Sum.inl j))) ψ := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun k => ?_
  let f : (κ →₀ ℕ) → LaurentPolynomial ℂ := fun m =>
    hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a m) ψ₁ *
        MvPowerSeries.coeff (Finsupp.sumElim m b) (PowerSeries.C (hbarMonomial (-Complex.I) (-1)) •
        (ψ₂ * MvPowerSeries.X (Sum.inl j))))
  have hf (m : κ →₀ ℕ) : hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a m)
        (MvPowerSeries.pderiv _ (Sum.inr j) ψ₁) * MvPowerSeries.coeff (Finsupp.sumElim m b) ψ₂) =
      f (m + Finsupp.single j 1) := by
    simp only [f]
    rw [pairingWeight_add_single, ← sumElim_add_single_inl, map_smul, coeff_add_single_mul_X,
      MvPowerSeries.coeff_pderiv, sumElim_add_single_inr, Finsupp.sumElim_inr]
    have hc : hbarMonomial Complex.I 1 * hbarMonomial (-Complex.I) (-1) = 1 := by
      rw [hbarMonomial_mul, mul_neg, Complex.I_mul_I]
      simp [hbarMonomial]
    have hN : (m j : StateRing) + 1 = PowerSeries.C (m j + 1 : LaurentPolynomial ℂ) := by simp
    rw [hN, smul_eq_mul, mul_right_comm, mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul,
      mul_left_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul]
    linear_combination (exp := 1) -hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      (m j + 1) * PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a (m +
        Finsupp.single j 1)) ψ₁ * MvPowerSeries.coeff (Finsupp.sumElim m b) ψ₂) * hc
  have h0 (m : κ →₀ ℕ) (hm : m j = 0) : f m = 0 := by
    simp only [f]
    rw [map_smul, coeff_mul_X_eq_zero (n := Finsupp.sumElim m b) (s := Sum.inl j) hm, smul_zero,
      mul_zero, map_zero, mul_zero]
  simp only [hf]
  change _ ↔ (Function.support f).Finite ∧ _ = ∑ᶠ m, f m
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · exact (finsum_add_single h0 h₁).imp_right fun h => h₂.trans h.symm
  · have h₁' := h₁.preimage (add_left_injective (Finsupp.single j 1)).injOn
    exact ⟨h₁', h₂.trans (finsum_add_single h0 h₁').2⟩

/-- **Two series without a pairing**: both have all coefficients equal to `1`, and the sum of the
contractions is infinite. -/
theorem not_isMechanicsPairing [Nonempty κ] (ψ : MvPowerSeries (κ ⊕ κ) StateRing) :
    ¬ IsMechanicsPairing (fun _ => 1) (fun _ => 1) ψ := by
  intro h
  refine (h 0 0 0).1.not_infinite (Set.infinite_univ.mono fun m _ => ?_)
  have hm : (∏ i, Complex.I ^ m i * (m i).factorial : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hw : hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree ≠ 0 := fun h => hm <|
    (map_eq_zero LaurentPolynomial.C).1 ((LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 h)
  have hc (n : κ ⊕ κ →₀ ℕ) : MvPowerSeries.coeff n (fun _ => 1 : MvPowerSeries (κ ⊕ κ) StateRing) =
      1 := rfl
  rw [Function.mem_support, hc, hc, mul_one, PowerSeries.coeff_zero_one, mul_one]
  exact hw

end FurtherTheorems.BVBFVGluing.MechanicsSanity

end
