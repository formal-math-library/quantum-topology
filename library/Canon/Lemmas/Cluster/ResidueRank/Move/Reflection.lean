/-
The reflection of the ranks of a graph between two layers.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Layers
import Canon.Lemmas.Cluster.ResidueRank.Move.TupleSeries
import Canon.Lemmas.Cluster.ResidueRank.Move.Vanishing

/-!
# Reflection of residue ranks

Let a graph have no edges inside `U` and inside `T`. Reflecting `γ` at `T` and replacing the block
sizes on `U` by their complements changes the generating polynomial in the block sizes on `T` of
the ranks only by powers of the factors `1 + X j`.

## Main results

* `Cluster.ResidueRank.graphRank_reflection`: the identity.
-/

noncomputable section

open scoped Matrix

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [CharZero K]

section Data

variable {A : Type*} [CommRing A] [Algebra K A] {μ : ι → ℕ} (ψ : blockSymmetric K μ →ₐ[K] A)

/-- The reversed link polynomial over an algebra of the first layer. -/
def revLinkPoly (a : ι → ι → ℕ) (j : ι) : Polynomial A :=
  Polynomial.reflect (∑ k, a k j * μ k) ((linkPoly K a μ j).map ψ.toRingHom)

omit [CharZero K] [DecidableEq ι] in
/-- Reversed polynomials do not grow in degree. -/
theorem natDegree_reflect_map_le {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    {P : Polynomial R} {m : ℕ} (h : P.natDegree ≤ m) :
    (Polynomial.reflect m (P.map g)).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun q hq => ?_
  rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hq, Polynomial.coeff_map,
    Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hq), map_zero]

omit [DecidableEq ι] [CharZero K] in
/-- Its degree. -/
theorem natDegree_revLinkPoly_le (a : ι → ι → ℕ) (j : ι) :
    (revLinkPoly ψ a j).natDegree ≤ ∑ k, a k j * μ k :=
  natDegree_reflect_map_le _ (natDegree_linkPoly a j).le

omit [DecidableEq ι] [CharZero K] in
/-- It starts with one. -/
theorem coeff_zero_revLinkPoly (a : ι → ι → ℕ) (j : ι) : (revLinkPoly ψ a j).coeff 0 = 1 := by
  have hm : (linkPoly K a μ j).Monic := by
    refine Polynomial.monic_of_injective (f := (blockSymmetric K μ).val.toRingHom)
      Subtype.val_injective ?_
    rw [map_linkPoly]
    exact Polynomial.monic_prod_of_monic _ _ fun k _ => (monic_blockPoly k).pow _
  rw [revLinkPoly, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
    Polynomial.coeff_map, ← natDegree_linkPoly (K := K), hm.coeff_natDegree, map_one]

/-- The rank of a graph between two layers, vanishing cases included. -/
theorem graphRank_add_eq_tupleRank {U T : Finset ι} (hTU : Disjoint T U) {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T)) {a : ι → ι → ℕ}
    (ha : ∀ k j, a k j = if k ∈ U ∧ j ∈ T then
      (if (k, j) ∈ E then 1 else 0) + (if (j, k) ∈ E then 1 else 0) else 0)
    {γ : ι → ℤ} {ν : ι → ℕ} (hμ : ∀ k ∉ U, μ k = 0) (hν : ∀ k ∉ T, ν k = 0)
    (hμγ : ∀ k, μ k ≠ 0 → 0 < γ k) (hψ : Function.Surjective ψ) (l : A →ₗ[K] K) {c : K}
    (hc : c ≠ 0)
    (hl : ∀ s : blockSymmetric K μ, l (ψ s) = c * coeffResidue γ μ 1
      (blockVandermonde K μ * blockVandermonde K μ * (s : MvPolynomial (Var μ) K))) :
    graphRank K E γ (μ + ν) = tupleRank l (fun j => (revLinkPoly ψ a j,
      ((∑ k, a k j * μ k : ℕ) : ℤ) - (if j ∈ T then (γ j).toNat else 0 : ℕ) + 1,
      if j ∈ T then (γ j).toNat else 0)) ν := by
  by_cases h : ∃ j, (if j ∈ T then (γ j).toNat else 0) < ν j
  · obtain ⟨j, hj⟩ := h
    have hjT : j ∈ T := by
      by_contra hc
      simp [hc, hν j hc] at hj
    rw [if_pos hjT] at hj
    rw [tupleRank_eq_zero l _ (j := j) (by simpa [hjT] using hj),
      graphRank_eq_zero_of_lt (k := j) (by simp only [Pi.add_apply]; omega)]
  · push Not at h
    have hνγ : ∀ k, ν k ≠ 0 → k ∈ T ∧ 0 < γ k := fun k hk => by
      have hT : k ∈ T := by
        by_contra hc
        exact hk (hν k hc)
      have := h k
      rw [if_pos hT] at this
      exact ⟨hT, by omega⟩
    exact graphRank_add_eq_formRank hTU hE ha hμ hν hμγ (fun k hk => (hνγ k hk).2) ψ hψ l hc hl
      fun j hj => if_pos (hνγ j hj).1

end Data

variable {μ κ n : ι → ℕ} (f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k))

/-- The reversed link polynomials of the two layers are inverse to each other. -/
theorem revLinkPoly_mul (a : ι → ι → ℕ) (j : ι) :
    revLinkPoly (layerHom f K) a j * revLinkPoly (coLayerHom f K) a j = 1 := by
  have hsum : ∀ k, μ k + κ k = n k := fun k => by simpa using Fintype.card_congr (f k)
  rw [revLinkPoly, revLinkPoly, ← Polynomial.reflect_mul _ _
    (Polynomial.natDegree_map_le.trans (natDegree_linkPoly a j).le)
    (Polynomial.natDegree_map_le.trans (natDegree_linkPoly a j).le), map_linkPoly_mul,
    Polynomial.reflect_monomial, ← Finset.sum_add_distrib]
  simp only [← mul_add, hsum]
  rw [Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero]

omit [DecidableEq ι] [CharZero K] in
/-- The finite-dimensionality of the algebra of a layer. -/
theorem finiteDimensional_flagAlgebra : FiniteDimensional K (flagAlgebra f K) :=
  have : FiniteDimensional K (Coinvariant K n) := finiteDimensional_coinvariant
  FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (flagAlgebra f K))

omit [CharZero K] in
/-- A sum over a box is the series of its coefficients. -/
theorem coe_boxSum (T : Finset ι) (n : ι → ℕ) (g : (ι → ℕ) → ℕ)
    (hg : ∀ ν, g ν ≠ 0 → ∀ k, ν k ≤ if k ∈ T then n k else 0) :
    ((∑ ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range (n k + 1) else {0}),
        (g ν : MvPolynomial ι ℕ) * ∏ j ∈ T, MvPolynomial.X j ^ ν j : MvPolynomial ι ℕ) :
      MvPowerSeries ι ℕ) = fun d : ι →₀ ℕ => g d := by
  classical
  ext d
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  have hmem : ∀ ν, ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range (n k + 1) else {0}) ↔
      ∀ k, ν k ≤ if k ∈ T then n k else 0 := fun ν => by
    rw [Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    split_ifs <;> simp
  have hmon : ∀ ν, ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range (n k + 1) else {0}) →
      MvPolynomial.coeff d ((g ν : MvPolynomial ι ℕ) * ∏ j ∈ T, MvPolynomial.X j ^ ν j) =
        if ν = d then g ν else 0 := fun ν hν => by
    rw [Finset.prod_subset (Finset.subset_univ T) fun k _ hk => by
      have := (hmem ν).1 hν k
      rw [if_neg hk, Nat.le_zero] at this
      rw [this, pow_zero]]
    have : ∏ j, (MvPolynomial.X j : MvPolynomial ι ℕ) ^ ν j =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun v => pow_zero _,
        MvPolynomial.C_1, one_mul]
      rfl
    rw [this, ← map_natCast (MvPolynomial.C : ℕ →+* MvPolynomial ι ℕ),
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, Nat.cast_id, mul_one]
    exact if_congr ⟨fun h => by rw [← h]; rfl, fun h => Finsupp.ext fun i => congrFun h i⟩ rfl rfl
  rw [Finset.sum_congr rfl hmon, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra h0
    exact h ((hmem _).2 (hg _ fun hc => h0 hc.symm))

/-- **The reflection**: powers of `1 + X j` times the polynomials of ranks agree. -/
theorem graphRank_reflection {U T : Finset ι} (hTU : Disjoint T U) {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T)) {a : ι → ι → ℕ}
    (ha : ∀ k j, a k j = if k ∈ U ∧ j ∈ T then
      (if (k, j) ∈ E then 1 else 0) + (if (j, k) ∈ E then 1 else 0) else 0)
    {γ γ' : ι → ℤ} (hT : ∀ j ∈ T, γ' j = (∑ k, (a k j : ℤ) * (γ k).toNat) - γ j)
    (hoff : ∀ k ∉ T, γ' k = γ k) {μ : ι → ℕ} (hμ : ∀ k ∉ U, μ k = 0)
    (hμn : ∀ k, μ k ≤ (γ k).toNat) :
    (∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ι ℕ) ^
        ((∑ k, a k j * μ k) + (-γ j).toNat)) *
        ∑ ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range ((γ k).toNat + 1) else {0}),
          (graphRank K E γ (μ + ν) : MvPolynomial ι ℕ) * ∏ j ∈ T, MvPolynomial.X j ^ ν j =
      (∏ j ∈ T, (1 + MvPolynomial.X j) ^ (γ j).toNat) *
        ∑ ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range ((γ' k).toNat + 1) else {0}),
          (graphRank K E γ' ((fun k => if k ∈ U then (γ k).toNat - μ k else 0) + ν) :
            MvPolynomial ι ℕ) * ∏ j ∈ T, MvPolynomial.X j ^ ν j := by
  classical
  set κ : ι → ℕ := fun k => if k ∈ U then (γ k).toNat - μ k else 0
  set n : ι → ℕ := fun k => if k ∈ U then (γ k).toNat else 0
  have hκ : ∀ k ∉ U, κ k = 0 := fun k hk => if_neg hk
  have hsum : ∀ k, μ k + κ k = n k := fun k => by
    by_cases hk : k ∈ U
    · simp only [κ, n, if_pos hk]
      have := hμn k
      omega
    · simp only [κ, n, if_neg hk, hμ k hk]
  set f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k) := fun k =>
    finSumFinEquiv.trans (finCongr (hsum k))
  have : FiniteDimensional K (flagAlgebra f K) := finiteDimensional_flagAlgebra f
  set l := layerForm f K
  have hμ0 : ∀ k, μ k ≠ 0 → γ k = n k := fun k hk => by
    have hU : k ∈ U := by
      by_contra hc
      exact hk (hμ k hc)
    have := hμn k
    simp only [n, if_pos hU]
    omega
  have hκ0 : ∀ k, κ k ≠ 0 → γ' k = n k := fun k hk => by
    have hU : k ∈ U := by
      by_contra hc
      exact hk (hκ k hc)
    rw [hoff k fun hc => Finset.disjoint_left.1 hTU hc hU]
    simp only [κ, if_pos hU] at hk
    simp only [n, if_pos hU]
    omega
  obtain ⟨c, hc, hl⟩ := exists_layerForm (K := K) f (γ := γ) hμ0
  obtain ⟨c', hc', hl'⟩ := exists_layerForm_coLayerHom (K := K) f (γ := γ') hκ0
  set e : ι → Polynomial (flagAlgebra f K) := revLinkPoly (layerHom f K) a
  set h : ι → Polynomial (flagAlgebra f K) := revLinkPoly (coLayerHom f K) a
  set s : ι → ℕ := fun j => if j ∈ T then (γ j).toNat else 0
  set s' : ι → ℕ := fun j => if j ∈ T then (γ' j).toNat else 0
  set M : ι → ℕ := fun j => (∑ k, a k j * μ k) + (-γ j).toNat
  set M' : ι → ℕ := fun j => (γ j).toNat + (γ' j).toNat - M j
  have hΓ : ∀ j ∈ T, γ' j + γ j = ((∑ k, a k j * μ k : ℕ) : ℤ) + (∑ k, a k j * κ k : ℕ) := by
    intro j hj
    rw [hT j hj, sub_add_cancel, ← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ U
    · rw [← mul_add, hsum, Nat.cast_mul]
      simp only [n, if_pos hk]
    · rw [show a k j = 0 by rw [ha, if_neg fun hc => hk hc.1]]
      simp
  have hN : ∀ j ∈ T, M j + M' j = (γ j).toNat + (γ' j).toNat ∧
      (∑ k, a k j * κ k) ≤ M' j := fun j hj => by
    have := hΓ j hj
    simp only [M, M']
    omega
  set P : ι → Polynomial (flagAlgebra f K) × ℤ × ℕ := fun j =>
    (e j, (M j : ℤ) - s j + 1, s j)
  set P' : ι → Polynomial (flagAlgebra f K) × ℤ × ℕ := fun j =>
    (h j, (M' j : ℤ) - s' j + 1, s' j)
  -- the two series
  have hS : ∀ ν : ι → ℕ, (∀ k ∉ T, ν k = 0) → graphRank K E γ (μ + ν) = tupleRank l P ν := by
    intro ν hν
    rw [graphRank_add_eq_tupleRank (layerHom f K) hTU hE ha hμ hν
      (fun k hk => by have := hμn k; omega) (layerHom_surjective f) l hc hl]
    refine tupleRank_congr l (fun j => ?_) ν
    by_cases hs : s j = 0
    · exact Or.inr ⟨hs, hs⟩
    · refine Or.inl (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [P, M, s] at hs ⊢
      split_ifs at hs ⊢ with hj
      · omega
      · exact absurd rfl hs
  have hS' : ∀ ν : ι → ℕ, (∀ k ∉ T, ν k = 0) →
      graphRank K E γ' (κ + ν) = tupleRank l (T.piecewise P' P) ν := by
    intro ν hν
    rw [graphRank_add_eq_tupleRank (coLayerHom f K) hTU hE ha hκ hν
      (fun k hk => by
        rw [hκ0 k hk]
        have := hsum k
        omega) (coLayerHom_surjective f) l hc' hl']
    refine tupleRank_congr l (fun j => ?_) ν
    by_cases hj : j ∈ T
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
      by_cases hs : (γ' j).toNat = 0
      · exact Or.inr ⟨by simp [hj, hs], by simp [P', s', hj, hs]⟩
      · refine Or.inl (Prod.ext rfl (Prod.ext ?_ (by simp [P', s', hj])))
        have := hN j hj
        have := hΓ j hj
        simp only [P', M', M, s', if_pos hj]
        omega
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
      exact Or.inr ⟨by simp [hj], by simp [P, s, hj]⟩
  have key : ∀ D ⊆ T, (∏ j ∈ T, (1 + MvPowerSeries.X j) ^ M j) * tupleSeries l P =
      (∏ j ∈ D, (1 + MvPowerSeries.X j) ^ (γ j).toNat) *
        (∏ j ∈ T \ D, (1 + MvPowerSeries.X j) ^ M j) * tupleSeries l (D.piecewise P' P) := by
    intro D hD
    induction D using Finset.induction_on with
    | empty => simp
    | insert j D hj ih =>
      rw [Finset.insert_subset_iff] at hD
      have hjT := hD.1
      have h1 := tupleSeries_update l (D.piecewise P' P) j
        (revLinkPoly_mul (K := K) f a j) (coeff_zero_revLinkPoly _ a j)
        (m := M j) (m' := M' j) (n := (γ j).toNat) (n' := (γ' j).toNat)
        ((natDegree_revLinkPoly_le _ a j).trans (Nat.le_add_right _ _))
        ((natDegree_revLinkPoly_le _ a j).trans (hN j hjT).2) (hN j hjT).1
        (by simp [hj, P, s, hjT, e])
      have h2 : Function.update (D.piecewise P' P) j
          (h j, (M' j : ℤ) - (γ' j).toNat + 1, (γ' j).toNat) = (insert j D).piecewise P' P := by
        rw [Finset.piecewise_insert]
        simp [P', s', hjT]
      rw [ih hD.2, show T \ D = insert j (T \ insert j D) by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hi : i = j <;> simp [hi, hjT, hj],
        Finset.prod_insert (by simp), Finset.prod_insert hj, ← h2]
      calc _ = (∏ i ∈ D, (1 + MvPowerSeries.X i) ^ (γ i).toNat) *
            (∏ i ∈ T \ insert j D, (1 + MvPowerSeries.X i) ^ M i) *
              ((1 + MvPowerSeries.X j) ^ M j * tupleSeries l (D.piecewise P' P)) := by ring
        _ = _ := by rw [h1]; ring
  have hcoe := key T subset_rfl
  rw [Finset.sdiff_self, Finset.prod_empty, mul_one] at hcoe
  refine MvPolynomial.coe_injective (σ := ι) (R := ℕ) ?_
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_mul, map_prod, map_pow, map_add, map_one]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have hsum1 : ∀ (g : (ι → ℕ) → ℕ) (t : ι → Polynomial (flagAlgebra f K) × ℤ × ℕ) (q : ι → ℕ),
      (∀ j, (t j).2.2 = if j ∈ T then q j else 0) →
      (∀ ν : ι → ℕ, (∀ k ∉ T, ν k = 0) → g ν = tupleRank l t ν) →
      ((∑ ν ∈ Fintype.piFinset (fun k => if k ∈ T then Finset.range (q k + 1) else {0}),
        (g ν : MvPolynomial ι ℕ) * ∏ j ∈ T, MvPolynomial.X j ^ ν j : MvPolynomial ι ℕ) :
      MvPowerSeries ι ℕ) = tupleSeries l t := by
    intro g t q hq hg
    have hle : ∀ ν : ι → ℕ, tupleRank l t ν ≠ 0 → ∀ k, ν k ≤ if k ∈ T then q k else 0 := by
      intro ν hν k
      rw [← hq]
      by_contra hc
      exact hν (tupleRank_eq_zero l t (not_le.1 hc))
    refine Eq.trans ?_ (coe_boxSum T q (tupleRank l t) hle)
    congr 1
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [hg ν fun k hk => by simpa [hk] using Fintype.mem_piFinset.1 hν k]
  rw [hsum1 _ P (fun j => (γ j).toNat) (fun j => rfl) hS,
    hsum1 _ (T.piecewise P' P) (fun j => (γ' j).toNat) (fun j => by
      by_cases hj : j ∈ T <;> simp [P, P', s, s', hj]) hS']
  exact hcoe

end Cluster.ResidueRank

end
