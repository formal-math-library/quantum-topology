/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.NatLineSum
import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# Pairs of broken lines and products of sums over broken lines

In a cluster diagram with multipliers the terms of a theta function with one exponent are
finitely many, with positive integral coefficients, and add up to the sum over broken lines of
the rescaled diagram. So a theta function is finite when these sums are, and the structure
constants are the coefficients of the products of these sums at far points.

## Main statements

* `Cluster.ScatteringDiagram.IsClusterDiagram.finite_iff_finite_support_lineSum`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.eventually_brokenLinePairs`;
* `Cluster.ScatteringDiagram.IsClusterDiagram.brokenLinePairs_eq_empty`.
-/

open Matrix Finset Filter Topology

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- Near an integer point all points are far in its direction up to a degree. -/
theorem eventually_isFarPoint (r : ι → ℤ) (ν : ex →₀ ℕ) :
    ∀ᶠ z in 𝓝 (fun i => (r i : ℝ)), IsFarPoint z r ν := by
  classical
  refine ((Finset.eventually_all ((Finset.Iic ν).filter fun p => wallHeight p r ≠ 0)).2
    fun p hp => ?_).mono fun z hz p hp hne =>
      hz p (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hp, hne⟩)
  refine (isOpen_lt continuous_const
    (continuous_const.mul (continuous_intPairing (wallNormal p)))).mem_nhds ?_
  rw [Set.mem_ofPred_eq, Pi.mul_apply, intPairing_intCast, dotProduct_comm, ← wallHeight]
  exact mul_self_pos.2 (Int.cast_ne_zero.2 (Finset.mem_filter.1 hp).2)

variable {k : Type*} [Field k] [CharZero k]

/-- A finite sum of non-zero natural numbers is zero only over the empty set. -/
theorem finsum_mem_nat_eq_zero_iff {α : Type*} {s : Set α} (hs : s.Finite) {f : α → k}
    (hf : ∀ x ∈ s, f x ≠ 0 ∧ ∃ c : ℕ, f x = c) : ∑ᶠ x ∈ s, f x = 0 ↔ s = ∅ := by
  refine ⟨fun h0 => ?_, fun h => by rw [h, finsum_mem_empty]⟩
  choose g hg using fun x : α => fun hx : x ∈ s => (hf x hx).2
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.sum_attach,
    Finset.sum_congr rfl fun x _ => hg x.1 (hs.mem_toFinset.1 x.2), ← Nat.cast_sum,
    Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h0
  refine Set.eq_empty_of_forall_notMem fun x hx => (hf x hx).1 ?_
  rw [hg x hx, h0 ⟨x, hs.mem_toFinset.2 hx⟩ (Finset.mem_attach _ _), Nat.cast_zero]

variable [DecidableEq ι] {B : Matrix ι ex ℤ}

namespace ScatteringDiagram

variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}

/-- A term of a theta function of a cluster diagram has a non-zero natural coefficient and an
exponent `m + p*(ν)`. -/
theorem IsClusterDiagram.coeff_term_ne_zero (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) (x : ThetaTerm 𝔇 d m Q) :
    (x.coeff ≠ 0 ∧ ∃ c : ℕ, x.coeff = c) ∧
      ∃ ν : ex →₀ ℕ, x.exponent = m + wallExponent B ν := by
  rcases x with γ | hm0
  · obtain ⟨hnat, hexp⟩ := h.exists_nat_finalCoeff h.skew hm γ
    refine ⟨⟨?_, hnat⟩, hexp⟩
    change γ.finalCoeff ≠ 0
    rw [MultiplierBrokenLine.finalCoeff]
    rcases List.eq_nil_or_concat' γ.bends with hnil | ⟨l, b, hl⟩
    · simp [hnil]
    · simp only [hl, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
      suffices key : ∀ (R : ℝ × k × (ι → ℤ) → ℝ × k × (ι → ℤ) → Prop),
          (∀ a c, R a c → c.2.1 ≠ 0) → ∀ (L : List (ℝ × k × (ι → ℤ))) (a : ℝ × k × (ι → ℤ)),
            List.IsChain R (a :: L) → ∀ c ∈ L, c.2.1 ≠ 0 by
        refine key _ (fun a c hac => ?_) _ _ γ.bend_rule b (by simp [hl])
        obtain ⟨-, n, -, j, -, -, -, hc0⟩ := hac
        exact hc0
      intro R hR L
      induction L with
      | nil => simp
      | cons c L ih =>
        intro a hL c' hc'
        obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hL
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact hR a c' h1
        · exact ih c h2 c' hc'
  · refine ⟨⟨one_ne_zero, 1, Nat.cast_one.symm⟩, 0, ?_⟩
    rw [wallExponent_zero, add_zero]
    exact hm0.down.symm

/-- The terms of a theta function with one exponent are finitely many, and their coefficients add
up to the sum over broken lines of the rescaled diagram. -/
theorem IsClusterDiagram.finsum_mem_exponent_eq (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) (ν : ex →₀ ℕ) :
    {x : ThetaTerm 𝔇 d m Q | x.exponent = m + wallExponent B ν}.Finite ∧
      ∑ᶠ x ∈ {x : ThetaTerm 𝔇 d m Q | x.exponent = m + wallExponent B ν}, x.coeff =
        (𝔇.rescale d).lineSum 1 m Q ν := by
  classical
  by_cases h0 : m = 0
  · subst h0
    have : IsEmpty (MultiplierBrokenLine 𝔇 d 0 Q) := ⟨fun γ => γ.initial_ne_zero rfl⟩
    have : Finite (ThetaTerm 𝔇 d 0 Q) := inferInstance
    refine ⟨Set.toFinite _, ?_⟩
    rw [← coeff_lineSeries (𝔇.rescale d),
      lineSeries_zero h.skew (h.isConsistentFamily_rescale h.skew) hQ, MvPowerSeries.coeff_one]
    have hzero : (0 : ι → ℤ) = 0 + wallExponent B ν ↔ ν = 0 := by
      rw [zero_add, eq_comm]
      exact ⟨fun e => hinj (e.trans (wallExponent_zero B).symm),
        fun e => by rw [e, wallExponent_zero]⟩
    by_cases hν : ν = 0
    · have hset : {x : ThetaTerm 𝔇 d 0 Q | x.exponent = 0 + wallExponent B ν} =
          {Sum.inr ⟨rfl⟩} := by
        ext x
        rcases x with γ | ⟨_⟩
        · exact isEmptyElim γ
        · simpa [ThetaTerm.exponent] using hzero.2 hν
      rw [hset, finsum_mem_singleton, if_pos hν]
      rfl
    · have hset : {x : ThetaTerm 𝔇 d 0 Q | x.exponent = 0 + wallExponent B ν} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        rcases x with γ | ⟨_⟩
        · exact isEmptyElim γ
        · exact hν (hzero.1 hx)
      rw [hset, finsum_mem_empty, if_neg hν]
  · set a := m + wallExponent B ν
    set S : Set (MultiplierBrokenLine 𝔇 d m Q) := {γ | γ.finalExponent = a}
    have hset : {x : ThetaTerm 𝔇 d m Q | x.exponent = a} = Sum.inl '' S := by
      ext x
      rcases x with γ | hm0
      · simp [S, ThetaTerm.exponent]
      · exact absurd hm0.down h0
    have hfin : S.Finite := by
      obtain ⟨L, hL, -⟩ := exists_lines (𝔇 := 𝔇.rescale d) (q := (1 : kˣ)) (m₀ := m) hinj ν Q
        (hQ.isArrivalPoint a)
      refine Set.Finite.of_finite_image (f := fun γ => (rescaleLineEquiv h.1 hm γ).bends)
        (L.finite_toSet.subset ?_) ((bends_injective.comp
          (rescaleLineEquiv (𝔇 := 𝔇) (Q := Q) h.1 hm).injective).injOn)
      rintro l ⟨γ, hγ, rfl⟩
      refine Finset.mem_coe.2 ((hL _).2
        ⟨⟨γ.times_increasing, γ.times_neg, (rescaleLineEquiv h.1 hm γ).bend_rule⟩, hγ⟩)
    refine ⟨hset ▸ hfin.image _, ?_⟩
    rw [hset, finsum_mem_image Sum.inl_injective.injOn, ← quantumTheta_eq_lineSum hinj hQ h0 ν,
      ← multiplierTheta_eq_quantumTheta_rescale h.1 hm, multiplierTheta, if_neg h0,
      finsum_mem_def]
    exact finsum_congr fun γ => by simp [S, a, Set.indicator_apply, ThetaTerm.coeff]

/-- Finitely many broken lines end at a general point exactly when the sums over broken lines
there have finite support. -/
theorem IsClusterDiagram.finite_iff_finite_support_lineSum (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    Finite (MultiplierBrokenLine 𝔇 d m Q) ↔
      (Function.support ((𝔇.rescale d).lineSum 1 m Q)).Finite := by
  classical
  have key : ∀ ν, (𝔇.rescale d).lineSum 1 m Q ν ≠ 0 ↔
      {x : ThetaTerm 𝔇 d m Q | x.exponent = m + wallExponent B ν}.Nonempty := by
    intro ν
    obtain ⟨hf, hs⟩ := h.finsum_mem_exponent_eq hinj hQ hm ν
    rw [← hs, Ne, finsum_mem_nat_eq_zero_iff hf fun x _ => (h.coeff_term_ne_zero hm x).1,
      Set.nonempty_iff_ne_empty]
  constructor
  · intro hfin
    have : Finite (ThetaTerm 𝔇 d m Q) := inferInstance
    refine (Set.Finite.preimage (f := fun ν : ex →₀ ℕ => m + wallExponent B ν)
      (Set.injOn_of_injective fun a b e => hinj (add_left_cancel e))
      (Set.finite_range (ThetaTerm.exponent (𝔇 := 𝔇) (d := d) (m := m) (Q := Q)))).subset ?_
    intro ν hν
    obtain ⟨x, hx⟩ := (key ν).1 hν
    exact ⟨x, hx⟩
  · intro hfin
    have hT : Finite (ThetaTerm 𝔇 d m Q) := Set.finite_univ_iff.1
      ((hfin.biUnion fun ν _ => (h.finsum_mem_exponent_eq hinj hQ hm ν).1).subset fun x _ => by
        obtain ⟨ν, hν⟩ := (h.coeff_term_ne_zero hm x).2
        exact Set.mem_biUnion ((key ν).2 ⟨x, hν⟩) hν)
    exact Finite.of_injective (Sum.inl : _ → ThetaTerm 𝔇 d m Q) Sum.inl_injective

/-- No pair of broken lines has an exponent that is not `p + q + p*(ν)`. -/
theorem IsClusterDiagram.brokenLinePairs_eq_empty (h : 𝔇.IsClusterDiagram d) {p q r : ι → ℤ}
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q)
    (hr : ∀ ν : ex →₀ ℕ, r ≠ p + q + wallExponent B ν) (z : ι → ℝ) :
    𝔇.brokenLinePairs d z p q r = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨μ, hμ⟩ := (h.coeff_term_ne_zero hp x.1).2
  obtain ⟨κ, hκ⟩ := (h.coeff_term_ne_zero hq x.2).2
  refine hr (μ + κ) ?_
  rw [brokenLinePairs, Set.mem_ofPred_eq, hμ, hκ] at hx
  rw [← hx, wallExponent_add]
  abel

/-- Near `r = p + q + p*(ν)` the pairs of broken lines at a general point are finitely many, their
products add up to the coefficient of the product, and there is none when this is zero. -/
theorem IsClusterDiagram.eventually_brokenLinePairs (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {p q r : ι → ℤ} (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) {ν : ex →₀ ℕ} (hr : r = p + q + wallExponent B ν) :
    ∀ᶠ z in 𝓝 (fun i => (r i : ℝ)), IsGenericOn 0 z →
      ((𝔇.brokenLinePairs d z p q r).Finite ∧
        ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff =
          (𝔇.rescale d).productCoeff p q ν) ∧
      ((𝔇.rescale d).productCoeff p q ν = 0 → 𝔇.brokenLinePairs d z p q r = ∅) := by
  classical
  filter_upwards [eventually_isFarPoint r ν] with z hfar hz
  have hF := h.isConsistentFamily_rescale h.skew
  choose hAf hAs using h.finsum_mem_exponent_eq hinj hz hp
  choose hCf hCs using h.finsum_mem_exponent_eq hinj hz hq
  set pair := fun s : (ex →₀ ℕ) × (ex →₀ ℕ) =>
    {x : ThetaTerm 𝔇 d p z | x.exponent = p + wallExponent B s.1} ×ˢ
      {x : ThetaTerm 𝔇 d q z | x.exponent = q + wallExponent B s.2}
  have hset : 𝔇.brokenLinePairs d z p q r = ⋃ s ∈ (↑(antidiagonal ν) : Set _), pair s := by
    ext x
    simp only [Set.mem_iUnion, pair, Set.mem_prod, Set.mem_ofPred_eq, brokenLinePairs,
      Finset.mem_coe, mem_antidiagonal, exists_prop]
    constructor
    · intro hx
      obtain ⟨μ, hμ⟩ := (h.coeff_term_ne_zero hp x.1).2
      obtain ⟨κ, hκ⟩ := (h.coeff_term_ne_zero hq x.2).2
      refine ⟨(μ, κ), hinj (add_left_cancel (a := p + q) ?_), hμ, hκ⟩
      rw [← hr, ← hx, hμ, hκ, wallExponent_add]
      abel
    · rintro ⟨s, hs, hμ, hκ⟩
      rw [hμ, hκ, hr, ← hs, wallExponent_add]
      abel
  have hfin : ∀ s, (pair s).Finite := fun s => (hAf s.1).prod (hCf s.2)
  have hdisj : (↑(antidiagonal ν) : Set ((ex →₀ ℕ) × (ex →₀ ℕ))).PairwiseDisjoint pair := by
    intro s _ t _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact Prod.ext (hinj (add_left_cancel (hx.1.symm.trans hx'.1)))
      (hinj (add_left_cancel (hx.2.symm.trans hx'.2)))
  have hunion : (𝔇.brokenLinePairs d z p q r).Finite :=
    hset ▸ (antidiagonal ν).finite_toSet.biUnion fun s _ => hfin s
  have hsum : ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff =
      (𝔇.rescale d).productCoeff p q ν := by
    rw [hset, finsum_mem_biUnion hdisj (antidiagonal ν).finite_toSet fun s _ => hfin s,
      finsum_mem_coe_finset, ← productCoeff_eq h.skew hF p q hz (hr ▸ hfar),
      MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_lineSeries, coeff_lineSeries, ← hAs s.1, ← hCs s.2,
      finsum_mem_eq_finite_toFinset_sum _ (hfin s), finsum_mem_eq_finite_toFinset_sum _ (hAf s.1),
      finsum_mem_eq_finite_toFinset_sum _ (hCf s.2), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp [pair]
  refine ⟨⟨hunion, hsum⟩, fun h0 => (finsum_mem_nat_eq_zero_iff hunion fun x _ => ?_).1
    (hsum.trans h0)⟩
  obtain ⟨⟨ha, a, hca⟩, -⟩ := h.coeff_term_ne_zero hp x.1
  obtain ⟨⟨hb, b, hcb⟩, -⟩ := h.coeff_term_ne_zero hq x.2
  exact ⟨mul_ne_zero ha hb, a * b, by rw [hca, hcb, Nat.cast_mul]⟩

end ScatteringDiagram

end Cluster
