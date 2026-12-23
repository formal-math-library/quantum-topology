import Canon.Lemmas.ComplementaryLemmas.Sen.Logarithm
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Continuous homomorphisms that factor through `ℤ_p`

A continuous homomorphism from a profinite group to the units of a `p`-adic Banach algebra that
factors through an additive character `ℓ` is `σ ↦ exp(ℓ(σ) Φ)` near `1`, for some `Φ`.
-/

open Filter Topology

namespace ComplementaryLemmas.Sen

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- In a profinite group `σ^{m!}` tends to `1`. -/
theorem tendsto_pow_factorial (σ : G) : Tendsto (fun m : ℕ => σ ^ m.factorial) atTop (𝓝 1) := by
  refine tendsto_nhds.2 fun s hs h1 => ?_
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h1
  have : Finite (G ⧸ (V : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ V.isOpen'
  filter_upwards [eventually_ge_atTop (V : Subgroup G).index] with m hm
  obtain ⟨j, hj⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hm
  rw [Set.mem_preimage, hj, pow_mul]
  exact hV (pow_mem (Subgroup.pow_index_mem (V : Subgroup G) σ) j)

omit [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] in
/-- A continuous map `U` with `U(1) = 1` on a profinite group is close to `1` at a power of every
element, and at all further powers of it. -/
theorem exists_norm_pow_sub_one_le {U : G → A} (hU : Continuous U) (h1 : U 1 = 1) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ : G, ‖U (σ ^ N) - 1‖ ≤ ‖(p : ℚ_[p])‖ := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hopen : IsOpen {σ : G | ‖U σ - 1‖ < ‖(p : ℚ_[p])‖} :=
    isOpen_lt (hU.sub continuous_const).norm continuous_const
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen
    (by simpa [h1] using hp0)
  have : Finite (G ⧸ (V : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ V.isOpen'
  refine ⟨(V : Subgroup G).index, Subgroup.index_ne_zero_of_finite, fun σ => ?_⟩
  exact (hV (Subgroup.pow_index_mem (V : Subgroup G) σ)).le

/-- Let `U` be a continuous homomorphism from a closed subgroup `H` of a profinite group to the
units of `A` that factors through a continuous additive character `ℓ`. Then the logarithm of `U(σ)`
is `ℓ(σ) Φ` for all `σ ∈ H`, for one element `Φ` of `A`. -/
theorem exists_tendsto_smul [CompleteSpace A] {U : G → A} (hU : Continuous U) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (h1 : U 1 = 1) (hmul : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * U τ)
    {ℓ : G → ℚ_[p]} (hℓ : Continuous ℓ) (hℓmul : ∀ σ τ, ℓ (σ * τ) = ℓ σ + ℓ τ)
    (hker : ∀ σ ∈ H, ℓ σ = 0 → U σ = 1) :
    ∃ Φ : A, ∀ σ ∈ H, Tendsto (fun m : ℕ =>
      ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (U σ ^ m.factorial - 1)) atTop (𝓝 (ℓ σ • Φ)) := by
  have hℓ1 : ℓ 1 = 0 := by
    have := hℓmul 1 1
    rw [mul_one] at this
    exact add_eq_left.1 this.symm
  have hℓpow (σ : G) (n : ℕ) : ℓ (σ ^ n) = n * ℓ σ := by
    induction n with
    | zero => simp [hℓ1]
    | succ n ih => rw [pow_succ, hℓmul, ih]; push_cast; ring
  have hUpow {σ : G} (hσ : σ ∈ H) (n : ℕ) : U (σ ^ n) = U σ ^ n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hmul _ (pow_mem hσ n) _ hσ, ih, pow_succ]
  obtain ⟨N, hN, hNU⟩ := exists_norm_pow_sub_one_le (p := p) hU h1
  have hN0 : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hlog {σ : G} (hσ : σ ∈ H) := exists_logarithm (p := p) (a := U σ ^ N)
    (by rw [← hUpow hσ]; exact hNU σ)
  -- an element of `H` at which `ℓ` is largest
  obtain ⟨σ₀, hσ₀, hmax⟩ := hH.isCompact.exists_isMaxOn ⟨1, one_mem H⟩ hℓ.norm.continuousOn
  obtain ⟨L, hL⟩ := hlog hσ₀
  refine ⟨(ℓ σ₀)⁻¹ • (N : ℚ_[p])⁻¹ • L, fun τ hτ => ?_⟩
  have hmaxτ : ‖ℓ τ‖ ≤ ‖ℓ σ₀‖ := hmax hτ
  by_cases h0 : ℓ σ₀ = 0
  · have hτ0 : ℓ τ = 0 := by rwa [h0, norm_zero, norm_le_zero_iff] at hmaxτ
    rw [hker τ hτ hτ0, hτ0, zero_smul]
    simp
  -- `U(τ)` is a limit of powers of `U(σ₀)`
  let a : ℤ_[p] := ⟨ℓ τ / ℓ σ₀, by
    rw [norm_div]
    exact div_le_one_of_le₀ hmaxτ (norm_nonneg _)⟩
  have ha : (a : ℚ_[p]) * ℓ σ₀ = ℓ τ := div_mul_cancel₀ _ h0
  have : (comap (Nat.cast : ℕ → ℤ_[p]) (𝓝 a)).NeBot := comap_neBot fun t ht => by
    obtain ⟨_, hn, n, rfl⟩ := mem_closure_iff_nhds.1 (PadicInt.denseRange_natCast a) t ht
    exact ⟨n, hn⟩
  let 𝒰 := Ultrafilter.of (comap (Nat.cast : ℕ → ℤ_[p]) (𝓝 a))
  have h𝒰 : Tendsto (fun n : ℕ => (n : ℚ_[p])) 𝒰 (𝓝 (a : ℚ_[p])) := by
    have h : Tendsto (Nat.cast : ℕ → ℤ_[p]) 𝒰 (𝓝 a) :=
      tendsto_comap.mono_left (Ultrafilter.of_le _)
    exact ((continuous_subtype_val.tendsto a).comp h).congr fun n => PadicInt.coe_natCast n
  obtain ⟨σ', hσ', hlim⟩ := hH.isCompact.ultrafilter_le_nhds (𝒰.map (σ₀ ^ ·))
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => pow_mem hσ₀ n)))
  have hlim : Tendsto (fun n : ℕ => σ₀ ^ n) 𝒰 (𝓝 σ') := hlim
  have hℓσ' : ℓ σ' = ℓ τ := by
    refine tendsto_nhds_unique ((hℓ.tendsto σ').comp hlim) ?_
    rw [← ha]
    exact (h𝒰.mul_const (ℓ σ₀)).congr fun n => (hℓpow σ₀ n).symm
  have hUσ' : U σ' = U τ := by
    have h : ℓ (σ' * τ⁻¹) = 0 := by
      have := hℓmul (σ' * τ⁻¹) τ
      rwa [inv_mul_cancel_right, hℓσ', right_eq_add] at this
    have := hmul (σ' * τ⁻¹) (mul_mem hσ' (inv_mem hτ)) τ hτ
    rwa [inv_mul_cancel_right, hker _ (mul_mem hσ' (inv_mem hτ)) h, one_mul] at this
  have hUlim : Tendsto (fun n : ℕ => U σ₀ ^ n) 𝒰 (𝓝 (U τ)) := by
    rw [← hUσ']
    exact ((hU.tendsto σ').comp hlim).congr fun n => hUpow hσ₀ n
  generalize ‖U σ₀ ^ N - 1‖ * ‖U σ₀ ^ N - 1‖ / ‖(p : ℚ_[p])‖ = c at hL
  have hc : 0 ≤ c := by simpa using (norm_nonneg _).trans (hL 1 one_ne_zero)
  have key (j : ℕ) (hj : j ≠ 0) :
      ‖(j : ℚ_[p])⁻¹ • ((U τ ^ N) ^ j - 1) - (a : ℚ_[p]) • L‖ ≤ ‖(j : ℚ_[p])‖ * c := by
    have hj0 : (j : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hj
    have h := ((((hUlim.pow N).pow j).sub_const 1).const_smul (j : ℚ_[p])⁻¹).sub (h𝒰.smul_const L)
    refine le_of_tendsto h.norm (Eventually.of_forall fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using mul_nonneg (norm_nonneg _) hc
    have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hn1 : ‖(n : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one n
    have h' : (j : ℚ_[p])⁻¹ • (((U σ₀ ^ n) ^ N) ^ j - 1) - (n : ℚ_[p]) • L =
        (n : ℚ_[p]) • (((n * j : ℕ) : ℚ_[p])⁻¹ • ((U σ₀ ^ N) ^ (n * j) - 1) - L) := by
      rw [smul_sub (n : ℚ_[p]), smul_smul, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ hn0, pow_mul (U σ₀ ^ N),
        ← pow_mul (U σ₀) N, mul_comm N, pow_mul]
    rw [h', norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hn1).trans ((hL _ (mul_ne_zero hn hj)).trans ?_)
    rw [Nat.cast_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hn1) hc
  have h := tendsto_quotient_factorial hN key
  rwa [smul_comm (N : ℚ_[p])⁻¹, ← mul_inv_cancel_right₀ h0 (a : ℚ_[p]), ha, mul_smul] at h

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- If the logarithm of `U(γ)` is `ℓ(γ) Φ`, then `(U(γ) - 1)/ℓ(γ)` tends to `Φ` for `γ → 1`. -/
theorem tendsto_inv_smul_sub_one [CompleteSpace A] {U : G → A} (hU : Continuous U) (h1 : U 1 = 1)
    {S : Set G} {ℓ : G → ℚ_[p]} {Φ : A} (hΦ : ∀ σ ∈ S, Tendsto (fun m : ℕ =>
      ((m.factorial : ℕ) : ℚ_[p])⁻¹ • (U σ ^ m.factorial - 1)) atTop (𝓝 (ℓ σ • Φ))) :
    Tendsto (fun γ => (ℓ γ)⁻¹ • (U γ - 1)) (𝓝[{γ ∈ S | ℓ γ ≠ 0}] 1) (𝓝 Φ) := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hU1 : Tendsto (fun γ => ‖U γ - 1‖) (𝓝 1) (𝓝 0) := by
    have := ((hU.sub (continuous_const (y := (1 : A)))).norm.tendsto 1)
    rwa [Pi.sub_apply, h1, sub_self, norm_zero] at this
  have h0 : Tendsto (fun γ => ‖Φ‖ * (‖U γ - 1‖ / ‖(p : ℚ_[p])‖)) (𝓝[{γ ∈ S | ℓ γ ≠ 0}] 1) (𝓝 0) := by
    simpa using ((hU1.div_const ‖(p : ℚ_[p])‖).const_mul ‖Φ‖).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ h0)
  filter_upwards [nhdsWithin_le_nhds (hU1.eventually_lt_const hp0), self_mem_nhdsWithin]
    with γ hγ ⟨hγS, hγ0⟩
  obtain ⟨L, hL⟩ := exists_logarithm hγ.le
  have hL' : L = ℓ γ • Φ := by
    have := tendsto_quotient_factorial one_ne_zero (a := U γ) (L := L) (by rwa [pow_one])
    rw [Nat.cast_one, inv_one, one_smul] at this
    exact tendsto_nhds_unique this (hΦ γ hγS)
  have hL1 := hL 1 one_ne_zero
  rw [Nat.cast_one, inv_one, one_smul, pow_one, norm_one, one_mul, hL'] at hL1
  have hle : ‖U γ - 1‖ ≤ ‖ℓ γ • Φ‖ := by
    by_contra! h
    have hx : ‖U γ - 1‖ * ‖U γ - 1‖ / ‖(p : ℚ_[p])‖ < ‖U γ - 1‖ := by
      rw [div_lt_iff₀ hp0]
      exact mul_lt_mul_of_pos_left hγ ((norm_nonneg _).trans_lt h)
    have := IsUltrametricDist.norm_add_le_max (U γ - 1 - ℓ γ • Φ) (ℓ γ • Φ)
    rw [sub_add_cancel] at this
    exact this.not_gt (max_lt (hL1.trans_lt hx) h)
  have hγ0' : 0 < ‖ℓ γ‖ := norm_pos_iff.2 hγ0
  rw [norm_norm, show (ℓ γ)⁻¹ • (U γ - 1) - Φ = (ℓ γ)⁻¹ • (U γ - 1 - ℓ γ • Φ) by
    rw [smul_sub (ℓ γ)⁻¹ _ (ℓ γ • Φ), inv_smul_smul₀ hγ0], norm_smul, norm_inv,
    inv_mul_le_iff₀ hγ0']
  refine hL1.trans ?_
  rw [mul_div_assoc, ← mul_assoc, ← norm_smul]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end ComplementaryLemmas.Sen
