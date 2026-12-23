import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.ClosedSymbol

/-!
# Riemann's first relation for the periods of cusp forms of weight two

For cusp forms `f` and `g` of weight two the exterior product of the holomorphic differentials
`f dz` and `g dz` vanishes.  Therefore the pairing of their periods vanishes: for `R = S T`, the sum
of `P_f(s) (P_g(s R) - P_g(s R²))` over the cosets `Γ s` of `SL(2, ℤ)` is zero.

## Main results

* `ComplementaryLemmas.Haberland.symbolPairing_cuspPeriod_cuspPeriod`
-/

open Complex CongruenceSubgroup Filter Function ModularGroup
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped Real MatrixGroups ModularForm Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- A decaying function tends to zero at `i∞`. -/
theorem IsDecaying.isZeroAtImInfty {F : ℂ → ℂ} (hF : IsDecaying F) :
    IsZeroAtImInfty fun τ : ℍ ↦ F τ := by
  obtain ⟨c, hc, C, -, h⟩ := hF.exists_bound 1 one_pos
  have h1 : Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul C
  refine squeeze_zero_norm' ?_ (h1.comp tendsto_comap)
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with τ hτ using h τ hτ

namespace IsPrimitiveFamily

variable {H : Subgroup SL(2, ℤ)} {Φ Ψ : SL(2, ℤ) → ℂ → ℂ} {c d : SL(2, ℤ) → ℂ}

/-- The constants of a family of primitives are a closed symbol. -/
theorem isClosedSymbol (hΦ : IsPrimitiveFamily H Φ c) : IsClosedSymbol H c :=
  ⟨fun _ hh s ↦ hΦ.const_mul_left hh s, hΦ.const_mul_S, hΦ.const_add_const_add_const⟩

/-- In a family of primitives, translation by `n` is multiplication by `T ^ n`. -/
theorem apply_add_natCast (hΦ : IsPrimitiveFamily H Φ c) (s : SL(2, ℤ)) (n : ℕ) {z : ℂ}
    (hz : 0 < z.im) : Φ s (z + n) = Φ (s * T ^ n) z := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hΦ.add_one s _ (by simpa using hz), ih, mul_assoc, ← pow_succ']

/-- The differential `Φ s d(Ψ s)` has a decaying primitive. -/
theorem exists_isDecaying_hasDerivAt_mul [H.FiniteIndex] (hΦ : IsPrimitiveFamily H Φ c)
    (hΨ : IsPrimitiveFamily H Ψ d) (s : SL(2, ℤ)) :
    ∃ θ : ℂ → ℂ, IsDecaying θ ∧ ∀ z : ℂ, 0 < z.im → HasDerivAt θ (Φ s z * deriv (Ψ s) z) z := by
  obtain ⟨n, hn, -, hm⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero
    (s * T * s⁻¹)
  have hper {Φ : SL(2, ℤ) → ℂ → ℂ} {c : SL(2, ℤ) → ℂ} (hΦ : IsPrimitiveFamily H Φ c) {z : ℂ}
      (hz : 0 < z.im) : Φ s (z + n) = Φ s z := by
    rw [hΦ.apply_add_natCast s n hz, ← hΦ.mul_left _ hm s, conj_pow, inv_mul_cancel_right]
  have hper' {z : ℂ} (hz : 0 < z.im) : deriv (Ψ s) (z + n) = deriv (Ψ s) z := by
    rw [← deriv_comp_add_const]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_im_pos.mem_nhds hz] with w hw using hper hΨ hw
  have h1 : Periodic ((fun τ : ℍ ↦ Φ s τ * deriv (Ψ s) τ) ∘ ofComplex) (n : ℝ) := fun z ↦ by
    rw [ofReal_natCast, comp_apply, comp_apply]
    rcases lt_or_ge 0 z.im with hz | hz
    · have hz' : 0 < (z + n).im := by simpa using hz
      simp only [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz', hper hΦ hz, hper' hz]
    · rw [ofComplex_apply_of_im_nonpos hz, ofComplex_apply_of_im_nonpos (by simpa using hz)]
  have h2 : MDiff fun τ : ℍ ↦ Φ s τ * deriv (Ψ s) τ := by
    rw [mdifferentiable_iff]
    refine ((hΦ.isDecaying s).differentiableOn.mul
      (hΨ.isDecaying s).deriv.differentiableOn).congr fun z hz ↦ ?_
    simp only [comp_apply, ofComplex_apply_of_im_pos hz, Pi.mul_apply]
  have h3 : IsZeroAtImInfty fun τ : ℍ ↦ Φ s τ * deriv (Ψ s) τ := by
    simpa using! (hΦ.isDecaying s).isZeroAtImInfty.mul (hΨ.isDecaying s).deriv.isZeroAtImInfty
  obtain ⟨θ, hθ, hθ'⟩ := exists_isDecaying_hasDerivAt (by exact_mod_cast hn) h1 h2 h3
  refine ⟨θ, hθ, fun z hz ↦ ?_⟩
  simpa only [ofComplex_apply_of_im_pos hz] using hθ' z hz

/-- **Riemann's first relation for families of primitives.**  The pairing of the constants of two
families of primitives vanishes. -/
theorem symbolPairing_eq_zero [H.FiniteIndex] (hΦ : IsPrimitiveFamily H Φ c)
    (hΨ : IsPrimitiveFamily H Ψ d) : symbolPairing H c d = 0 := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ H)
  set ρ := arcPoint (-(1 / 2)) 0 with hρ
  have hρ0 : 0 < ρ.im := arcPoint_neg_half_im_pos
  have hρ1 : 0 < (ρ + 1).im := by simpa using hρ0
  have hρ2 : -ρ⁻¹ = ρ + 1 := by
    rw [hρ, neg_inv_arcPoint_zero (by norm_num), neg_neg, arcPoint_half]
  have hρ3 : -(ρ + 1)⁻¹ = ρ := by rw [← hρ2, inv_neg, inv_inv, neg_neg]
  choose θ hθ hθ' using hΦ.exists_isDecaying_hasDerivAt_mul hΨ
  have hθl (h : SL(2, ℤ)) (hh : h ∈ H) (s : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
      θ (h * s) z = θ s z := by
    refine (hθ _).eq_of_hasDerivAt (hθ s) (fun w hw ↦ ?_) (hθ' s) hz
    simpa only [hΦ.mul_left h hh, hΨ.mul_left h hh] using hθ' (h * s) w hw
  have hθT (s : SL(2, ℤ)) : θ s (ρ + 1) = θ (s * T) ρ := by
    refine IsDecaying.eq_of_hasDerivAt (F := fun z ↦ θ s (z + 1)) ?_ (hθ _) (fun w hw ↦ ?_)
      (hθ' _) hρ0
    · simpa using (hθ s).comp_add_real 1
    · have h1 := (hθ' s (w + 1) (by simpa using hw)).comp_add_const w 1
      rwa [hΦ.add_one s w hw, hΨ.deriv_add_one s hw] at h1
  -- the differences of the values at the two ends of the arc
  have hsum : ∑ q : SL(2, ℤ) ⧸ H, (θ q.out⁻¹ ρ - θ q.out⁻¹ (ρ + 1)) = 0 := by
    simp only [hθT, Finset.sum_sub_distrib]
    rw [sum_coset_mul_right (v := fun s ↦ θ s ρ) fun h hh s ↦ hθl h hh s hρ0, sub_self]
  have hkey (s : SL(2, ℤ)) : c s * (Ψ (s * (S * T)) ρ - Ψ (s * S) ρ) =
      (θ s ρ - θ s (ρ + 1)) + (θ (s * S) ρ - θ (s * S) (ρ + 1)) := by
    have h1 {z : ℂ} (hz : 0 < z.im) : HasDerivAt (fun z : ℂ ↦ -z⁻¹) (z ^ 2)⁻¹ z := by
      have h0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
      simpa using! (hasDerivAt_inv h0).neg
    have h2 {z : ℂ} (hz : 0 < z.im) :
        deriv (Ψ s) (-z⁻¹) * (z ^ 2)⁻¹ = deriv (Ψ (s * S)) z := by
      have h3 := ((hΨ.isDecaying s).differentiableAt (neg_inv_im_pos hz)).hasDerivAt.comp z (h1 hz)
      refine h3.unique ((((hΨ.isDecaying (s * S)).differentiableAt hz).hasDerivAt.add_const
        (d s)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_im_pos.mem_nhds hz] with w hw using hΨ.neg_inv s w hw
    have h4 := sub_eq_sub_of_hasDerivAt (F := fun z ↦ θ s (-z⁻¹))
      (G := fun z ↦ θ (s * S) z + c s * Ψ (s * S) z)
      (f := fun z ↦ (Φ (s * S) z + c s) * deriv (Ψ (s * S)) z) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      hρ0 hρ1
    · simp only [hρ2, hρ3] at h4
      rw [← mul_assoc, ← hΨ.add_one _ _ hρ0]
      linear_combination h4
    · refine ((hθ' s _ (neg_inv_im_pos hz)).comp z (h1 hz)).congr_deriv ?_
      rw [mul_assoc, h2 hz, hΦ.neg_inv s z hz]
    · refine ((hθ' (s * S) z hz).add (((hΨ.isDecaying (s * S)).differentiableAt
        hz).hasDerivAt.const_mul (c s))).congr_deriv ?_
      ring
  have hP (s : SL(2, ℤ)) : d s = -Ψ (s * (S * T)) ρ - -Ψ s ρ := by
    rw [hΨ.const_eq s]
    ring
  rw [hΦ.isClosedSymbol.symbolPairing_eq (A := fun s ↦ -Ψ s ρ)
    (fun h hh s ↦ by rw [hΨ.mul_left h hh]) (fun s ↦ by rw [hΨ.neg]) hP]
  simp only [smul_eq_mul, neg_sub_neg, hkey, Finset.sum_add_distrib]
  rw [sum_coset_mul_right (v := fun s ↦ θ s ρ - θ s (ρ + 1)) (fun h hh s ↦ by
    rw [hθl h hh s hρ0, hθl h hh s hρ1]) S, hsum, add_zero, smul_zero]

end IsPrimitiveFamily

/-- **Riemann's first relation.**  The pairing of the periods of two cusp forms of weight two
vanishes. -/
theorem symbolPairing_cuspPeriod_cuspPeriod {N : ℕ} [NeZero N] (f g : CuspForm (Gamma0 N) 2) :
    symbolPairing (Gamma0 N) (cuspPeriod f) (cuspPeriod g) = 0 := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 N)
  have h := (isPrimitiveFamily f).symbolPairing_eq_zero (isPrimitiveFamily g)
  rw [comap_gamma0, symbolPairing, finsum_eq_sum_of_fintype] at h
  rw [symbolPairing, finsum_eq_sum_of_fintype, ← mul_zero ((2 * π * I) ^ 2), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [cuspPeriod_eq, smul_eq_mul]
  ring

end ComplementaryLemmas.Haberland
