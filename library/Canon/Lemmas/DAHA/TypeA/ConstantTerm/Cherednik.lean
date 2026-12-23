/-
Macdonald polynomials are determined by constant terms.
-/
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Nondegenerate
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Orthogonality

/-!
# Macdonald polynomials by constant terms

For parameters `q` and `t = v²` that are independent variables, the Macdonald polynomial of a
partition is the monic triangular polynomial that is orthogonal to all lower monomials for the
constant term with the density.  No symmetry and no operator enters.

## Main results

* `DAHA.TypeA.isMacdonaldPolynomial_iff_cherednik`: the definition of Macdonald polynomials by
  constant terms.
-/

noncomputable section

open MvPowerSeries (C X coeff constantCoeff)
open SymmetricFunction

namespace DAHA.TypeA

variable {n : ℕ} {μ : YoungDiagram} {c : Exponent n}

/-- A dominated exponent has no negative entries. -/
theorem nonneg_of_isDominated (h : IsDominated c μ) (j : Fin (n + 1)) : 0 ≤ c j := by
  have h1 := h.1 (Finset.univ.erase j)
  have h2 := h.2
  rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)] at h2
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at h1
  rw [partialSum, Finset.sum_range_succ, ← partialSum] at h2
  omega

/-- Domination does not see the order of the entries. -/
theorem IsDominated.comp (h : IsDominated c μ) (σ : Equiv.Perm (Fin (n + 1))) :
    IsDominated (c ∘ σ) μ :=
  ⟨fun s => by simpa using h.1 (s.map σ.toEmbedding), (Equiv.sum_comp σ c).trans h.2⟩

/-- The variables `q` and `v` are algebraically independent. -/
theorem algebraicIndependent_series {L : Type*} [Field L] [CharZero L]
    {κ : MvPowerSeries (Fin 2) ℚ →+* L} (hκ : Function.Injective κ) :
    AlgebraicIndependent ℚ ![κ (X 0), κ (X 1)] := by
  have h : Function.Injective (κ.comp MvPolynomial.coeToMvPowerSeries.ringHom) :=
    hκ.comp (MvPolynomial.coe_injective _ _)
  have h' := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' (f := RingHom.toRatAlgHom _) h
  convert h' using 1
  ext i
  fin_cases i <;> simp

variable (n) in
/-- The description by constant terms over a field that contains the power series. -/
theorem exists_constantTerm {K : Type*} [Field K] [CharZero K] {q v : Kˣ}
    {κ : MvPowerSeries (Fin 2) ℚ →+* K} (hκ : Function.Injective κ) (hq : κ (X 0) = q)
    (hv : κ (X 1) = v) :
    ∃ δ : MvPowerSeries (Fin 2) (Laurent ℚ n),
      (∀ m, X 0 ^ m ∣ δ * (∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
            (1 - X 1 ^ 2 * X 0 ^ k * C (mon (rootExponent p)))) -
          ∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
            (1 - X 0 ^ k * C (mon (rootExponent p)))) ∧
      ∀ (μ : YoungDiagram) (P : Laurent K n), μ.colLen 0 ≤ n + 1 →
        (IsMacdonaldPolynomial q v μ P ↔
          (∀ σ : Equiv.Perm (Fin (n + 1)), P.coeff (partitionExponent n μ ∘ σ) = 1) ∧
          (∀ a, P.coeff a ≠ 0 → IsDominated a μ) ∧
          ∀ c, IsDominated c μ → (∀ σ : Equiv.Perm (Fin (n + 1)), c ≠ partitionExponent n μ ∘ σ) →
            constantTerm κ δ (P * mon (-c)) = 0) := by
  obtain ⟨ε, hprod, hG⟩ := exists_density n
  refine ⟨_, hprod, fun μ P hμ => ?_⟩
  set δ := (∏ p ∈ Finset.univ.offDiag, (1 - C (mon (rootExponent p)))) * ε
  have hswap : ∀ p : Fin (n + 1) × Fin (n + 1), p ∈ Finset.univ.offDiag ↔
      Equiv.prodComm _ _ p ∈ Finset.univ.offDiag := fun p => by simp [eq_comm]
  have hneg : (δ, δ) ∈ substitutionGraph (AddEquiv.neg _) 0 := by
    simpa using hG (AddEquiv.neg _) 0 (Equiv.prodComm _ _) 0 hswap (fun _ => Or.inl rfl)
      fun p => ⟨neg_sub _ _, by simp⟩
  have hperm : ∀ σ : Equiv.Perm (Fin (n + 1)), (δ, δ) ∈
      substitutionGraph (AddEquiv.arrowCongr σ.symm (.refl ℤ)) 0 := fun σ => by
    simpa using hG (AddEquiv.arrowCongr σ.symm (.refl ℤ)) 0 (Equiv.prodCongr σ.symm σ.symm) 0
      (fun p => by simp) (fun _ => Or.inl rfl) fun p => ⟨by
        ext j
        simp [eps, Pi.single_apply, Equiv.eq_symm_apply], by simp⟩
  have hadj : ∀ f g : Laurent K n, (∀ i, simpleSwap i f = f) → (∀ i, simpleSwap i g = g) →
      constantTerm κ δ (macdonaldOperator n q v f * invertVars g) =
        constantTerm κ δ (macdonaldOperator n q v g * invertVars f) := fun f g hf hg =>
    constantTerm_macdonaldOperator hq hv (fun j => hG _ _ (Equiv.prodComm _ _)
      (fun p => if p.1 = j then 1 else 0) hswap (fun p => by split_ifs <;> simp) fun p =>
        ⟨neg_sub _ _, by simp [eps, Pi.single_apply, eq_comm]⟩) hf hg
  have hex : ∀ ν : YoungDiagram, ν.colLen 0 ≤ n + 1 →
      ∃ Q : Laurent K n, IsMacdonaldPolynomial q v ν Q := fun ν hν => by
    have h := algebraicIndependent_series hκ
    rw [hq, hv] at h
    obtain ⟨F, hF, -⟩ := existsUnique_isMacdonaldFunction (μ := ν) (q := (q : K))
      (t := (v : K) ^ 2)
      (by simpa using FurtherTheory.algebraicIndependent_zpow h one_ne_zero two_ne_zero)
    exact ⟨_, isMacdonaldPolynomial_projection h hF hν⟩
  have hto : ∀ P : Laurent K n, IsMacdonaldPolynomial q v μ P →
      (∀ σ : Equiv.Perm (Fin (n + 1)), P.coeff (partitionExponent n μ ∘ σ) = 1) ∧
        (∀ a, P.coeff a ≠ 0 → IsDominated a μ) ∧ ∀ c, IsDominated c μ →
          (∀ σ : Equiv.Perm (Fin (n + 1)), c ≠ partitionExponent n μ ∘ σ) →
            constantTerm κ δ (P * mon (-c)) = 0 := fun P hP => by
    refine ⟨fun σ => by rw [coeff_comp_perm hP.symmetric, hP.monic],
      fun a ha => (hP.triangular a ha).2, fun c hc hne => ?_⟩
    obtain ⟨ν, σ, hν, hνc, -⟩ := exists_partitionExponent_eq_comp (nonneg_of_isDominated hc)
    rw [← constantTerm_mul_mon_comp hperm hP.symmetric c σ, ← hνc]
    exact constantTerm_mul_mon_eq_zero hneg hperm hadj hex hP hν
      (dominanceLE_of_isDominated hν hμ (hνc ▸ hc.comp σ)) fun e => hne σ⁻¹ (by
        rw [← e, hνc]
        ext j
        simp)
  refine ⟨hto P, fun ⟨h1, h2, h3⟩ => ?_⟩
  obtain ⟨Q, hQ⟩ := hex μ hμ
  obtain ⟨k1, k2, k3⟩ := hto Q hQ
  have hδ0 : constantCoeff δ = ∏ p ∈ Finset.univ.offDiag, (1 - mon (rootExponent p)) := by
    obtain ⟨r, hr⟩ := hprod 1
    simpa [map_prod, sub_eq_zero] using congrArg constantCoeff hr
  have h0 : P - Q = 0 := eq_zero_of_constantTerm_eq_zero hκ hδ0 fun c hc => by
    have hc' : P.coeff c ≠ Q.coeff c := by simpa [sub_eq_zero] using hc
    have hd : IsDominated c μ := by
      by_contra h
      exact hc' (by rw [not_imp_comm.1 (h2 c) h, not_imp_comm.1 (k2 c) h])
    have ho : ∀ σ : Equiv.Perm (Fin (n + 1)), c ≠ partitionExponent n μ ∘ σ := fun σ e =>
      hc' (by rw [e, h1, k1])
    rw [sub_mul, map_sub, h3 c hd ho, k3 c hd ho, sub_zero]
  rwa [sub_eq_zero.1 h0]

/-- **The definition of Macdonald polynomials by constant terms**, as Cherednik has it, for `A_n`.
Let `q` and `v` be independent variables, so that `θ` writes the elements of `K` as quotients of
power series in them, and let `t = v²`.  The series `δ` is the product of the
`(1 - q^k X_i / X_j) / (1 - t q^k X_i / X_j)` over `i ≠ j` and `k ≥ 0`, expanded in powers of `q`
and `v`; the first clause gives it modulo each `q^m` and so determines it.  Then `P` is the
Macdonald polynomial of `μ` if and only if its coefficients on the orbit of `μ` are `1`, its other
exponents are lower, and the constant term of `P X^(-c) δ` is zero for every lower exponent `c`.

Exponents of sum `|μ|` stand for the weights of `A_n`.  The source prints `P_b X_c δ`, which comes
to the same for root systems with `-1` in the Weyl group.  For `A_n` with `n ≥ 2` that condition
would be empty for most `b`, so the inverse of `X_c` is meant. -/
theorem isMacdonaldPolynomial_iff_cherednik {K : Type*} [Field K] {q v : Kˣ}
    (θ : K →+* FractionRing (MvPowerSeries (Fin 2) ℚ))
    (hq : θ q = algebraMap _ _ (X 0 : MvPowerSeries (Fin 2) ℚ))
    (hv : θ v = algebraMap _ _ (X 1 : MvPowerSeries (Fin 2) ℚ)) (n : ℕ) :
    ∃ δ : MvPowerSeries (Fin 2) (Laurent ℚ n),
      (∀ m, X 0 ^ m ∣ δ * (∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
            (1 - X 1 ^ 2 * X 0 ^ k * C (mon (eps p.1 - eps p.2)))) -
          ∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
            (1 - X 0 ^ k * C (mon (eps p.1 - eps p.2)))) ∧
      ∀ (μ : YoungDiagram) (P : Laurent K n), μ.colLen 0 ≤ n + 1 →
        (IsMacdonaldPolynomial q v μ P ↔
          (∀ σ : Equiv.Perm (Fin (n + 1)), P.coeff (partitionExponent n μ ∘ σ) = 1) ∧
          (∀ a, P.coeff a ≠ 0 → IsDominated a μ) ∧
          ∀ c, IsDominated c μ → (∀ σ : Equiv.Perm (Fin (n + 1)), c ≠ partitionExponent n μ ∘ σ) →
            ∑ a ∈ P.coeff.support, θ (P.coeff a) * algebraMap (MvPowerSeries (Fin 2) ℚ) _
              (fun d => (coeff d δ).coeff (c - a)) = 0) := by
  have := charZero_of_injective_ringHom ((algebraMap (MvPowerSeries (Fin 2) ℚ)
    (FractionRing (MvPowerSeries (Fin 2) ℚ))).comp C).injective
  set q' := Units.map (θ : K →* FractionRing (MvPowerSeries (Fin 2) ℚ)) q
  set v' := Units.map (θ : K →* FractionRing (MvPowerSeries (Fin 2) ℚ)) v
  obtain ⟨δ, hδ, h⟩ := exists_constantTerm n (q := q') (v := v')
    (IsFractionRing.injective (MvPowerSeries (Fin 2) ℚ) (FractionRing _)) hq.symm hv.symm
  refine ⟨δ, hδ, fun μ P hμ => ?_⟩
  have hP : IsMacdonaldPolynomial q v μ P ↔
      IsMacdonaldPolynomial q' v' μ (FurtherTheory.ParameterMap.mapCoeff θ P) :=
    ⟨FurtherTheory.ParameterMap.isMacdonaldPolynomial_map rfl rfl,
      isMacdonaldPolynomial_of_map rfl rfl⟩
  have hs : (FurtherTheory.ParameterMap.mapCoeff θ P).coeff.support = P.coeff.support := by
    ext a
    simp [FurtherTheory.ParameterMap.coeff_mapCoeff]
  rw [hP, h μ _ hμ]
  simp only [constantTerm_mul_mon, FurtherTheory.ParameterMap.coeff_mapCoeff, hs,
    map_eq_one_iff θ θ.injective, ne_eq, map_eq_zero]
  rfl

end DAHA.TypeA

end
