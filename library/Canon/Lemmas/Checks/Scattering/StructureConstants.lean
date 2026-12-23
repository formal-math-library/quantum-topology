/-
Products of theta functions and the structure constants of broken lines.
-/
import Canon.Lemmas.Cluster.Scattering.MiddleValues

/-!
# Structure constants and products of theta functions

In a cluster scattering diagram finitely many pairs of broken lines for `p` and `q` that end at a
general point have final exponents with a given sum, and the products of their coefficients add up
to the coefficient of the product of the two theta functions at this point.  The structure constants
are the coefficients of this product in the theta functions themselves.

## Main statements

* `Checks.Scattering.finite_brokenLinePairs`: Definition-Lemma 6.2 of Gross, Hacking, Keel and
  Kontsevich, at every general point.
* `Checks.Scattering.forall_hasStructureConstant_iff`: Proposition 6.4 (3).
-/

open Matrix Finset Filter Topology Cluster Cluster.ScatteringDiagram

namespace Checks.Scattering

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}

omit [CharZero k] in
/-- The exponents `p*(ν)` of a cluster diagram are different. -/
theorem wallExponent_injective (h : 𝔇.IsClusterDiagram d) :
    Function.Injective (wallExponent B) := by
  intro μ ν hμν
  rcases isEmpty_or_nonempty ex with hex | ⟨⟨j⟩⟩
  · exact Subsingleton.elim μ ν
  · obtain ⟨W, -, -⟩ := h.2.2.1 j
    have := W.injective hμν
    exact Finsupp.ext fun i => Nat.cast_injective (R := ℤ) (congrFun this i)

/-- The coefficients of a theta function at the exponents `m + p*(ν)`. -/
theorem multiplierTheta_add (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    {m : ι → ℤ} (hm : IsMultiplierExponent d m) (ν : ex →₀ ℕ) :
    𝔇.multiplierTheta d Q m (m + wallExponent B ν) = (𝔇.rescale d).lineSum 1 m Q ν := by
  have hinj := wallExponent_injective h
  by_cases h0 : m = 0
  · rw [multiplierTheta, if_pos h0, h0, ← coeff_lineSeries,
      lineSeries_zero h.skew (h.isConsistentFamily_rescale h.skew) hQ, MvPowerSeries.coeff_one,
      zero_add]
    exact if_congr ⟨fun e => hinj (e.trans (wallExponent_zero B).symm),
      fun e => by rw [e, wallExponent_zero]⟩ rfl rfl
  · rw [multiplierTheta_eq_quantumTheta_rescale h.1 hm, quantumTheta_eq_lineSum hinj hQ h0]

/-- A theta function has no other exponents. -/
theorem exists_of_multiplierTheta_ne_zero (h : 𝔇.IsClusterDiagram d) {Q : ι → ℝ} {m a : ι → ℤ}
    (hm : IsMultiplierExponent d m) (ha : 𝔇.multiplierTheta d Q m a ≠ 0) :
    ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν := by
  by_contra hno
  refine ha ?_
  rw [multiplierTheta]
  split_ifs with h0 h1
  · exact absurd ⟨0, by rw [h0, h1, wallExponent_zero, add_zero]⟩ hno
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun γ => if_neg fun hγ => hno ?_
    exact hγ ▸ (h.coeff_term_ne_zero hm (Sum.inl γ)).2

omit [CharZero k] in
/-- A sum over exponents that only involves the `s + p*(μ)` with `μ` at most `ν`. -/
theorem finsum_eq_sum_antidiagonal (hinj : Function.Injective (wallExponent B))
    {f : (ι → ℤ) → k} {s : ι → ℤ} {ν : ex →₀ ℕ}
    (hf : ∀ b, f b ≠ 0 → ∃ x ∈ antidiagonal ν, b = s + wallExponent B x.1) :
    (Function.support f).Finite ∧
      ∑ᶠ b, f b = ∑ x ∈ antidiagonal ν, f (s + wallExponent B x.1) := by
  classical
  have hsub : Function.support f ⊆ ↑((antidiagonal ν).image fun x => s + wallExponent B x.1) :=
    fun b hb => by
      obtain ⟨x, hx, rfl⟩ := hf b hb
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_image]
  intro x hx y hy e
  have h1 := hinj (add_left_cancel e)
  refine Prod.ext h1 (add_left_cancel (a := x.1) ?_)
  rw [mem_antidiagonal.1 hx, h1, mem_antidiagonal.1 hy]

omit [DecidableEq ι] in
/-- The exponents in `M°` are closed under addition. -/
theorem isMultiplierExponent_add {p q : ι → ℤ} (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) : IsMultiplierExponent d (p + q) := fun i => by
  rw [Pi.add_apply, mul_add]
  exact dvd_add (hp i) (hq i)

/-- The coefficients of a product of two theta functions. -/
theorem finsum_multiplierTheta_mul (h : 𝔇.IsClusterDiagram d) {p q : ι → ℤ}
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q) {z : ι → ℝ}
    (hz : IsGenericOn 0 z) (ν : ex →₀ ℕ) :
    (Function.support fun b => 𝔇.multiplierTheta d z p b *
        𝔇.multiplierTheta d z q (p + q + wallExponent B ν - b)).Finite ∧
      ∑ᶠ b, 𝔇.multiplierTheta d z p b * 𝔇.multiplierTheta d z q (p + q + wallExponent B ν - b) =
        ∑ x ∈ antidiagonal ν,
          (𝔇.rescale d).lineSum 1 p z x.1 * (𝔇.rescale d).lineSum 1 q z x.2 := by
  have hinj := wallExponent_injective h
  obtain ⟨h1, h2⟩ := finsum_eq_sum_antidiagonal (k := k) (s := p) (ν := ν) hinj
    (f := fun b => 𝔇.multiplierTheta d z p b *
      𝔇.multiplierTheta d z q (p + q + wallExponent B ν - b)) fun b hb => by
    obtain ⟨μ, rfl⟩ := exists_of_multiplierTheta_ne_zero h hp (left_ne_zero_of_mul hb)
    obtain ⟨κ, hκ⟩ := exists_of_multiplierTheta_ne_zero h hq (right_ne_zero_of_mul hb)
    refine ⟨(μ, κ), mem_antidiagonal.2 (hinj ?_), rfl⟩
    rw [wallExponent_add]
    linear_combination (exp := 1) -hκ
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun x hx => ?_)⟩
  rw [multiplierTheta_add h hz hp, ← mem_antidiagonal.1 hx, wallExponent_add,
    show p + q + (wallExponent B x.1 + wallExponent B x.2) - (p + wallExponent B x.1) =
      q + wallExponent B x.2 by abel, multiplierTheta_add h hz hq]

/-- **Definition-Lemma 6.2** of the source: finitely many pairs of broken lines for `p` and `q` end
at a general point `z` with final exponents that add up to `r`.  The products of their final
coefficients add up to a natural number, the coefficient of `z ^ r` in the product of the theta
functions of `p` and `q` at this point. -/
theorem finite_brokenLinePairs (h : 𝔇.IsClusterDiagram d) {p q : ι → ℤ}
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q) (r : ι → ℤ) {z : ι → ℝ}
    (hz : IsGenericOn 0 z) :
    (𝔇.brokenLinePairs d z p q r).Finite ∧
      (∃ a : ℕ, ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff = a) ∧
      (Function.support fun b =>
        𝔇.multiplierTheta d z p b * 𝔇.multiplierTheta d z q (r - b)).Finite ∧
      ∑ᶠ x ∈ 𝔇.brokenLinePairs d z p q r, x.1.coeff * x.2.coeff =
        ∑ᶠ b, 𝔇.multiplierTheta d z p b * 𝔇.multiplierTheta d z q (r - b) := by
  classical
  have hinj := wallExponent_injective h
  by_cases hr : ∃ ν, r = p + q + wallExponent B ν
  · obtain ⟨ν, hr⟩ := hr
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
        ∑ x ∈ antidiagonal ν,
          (𝔇.rescale d).lineSum 1 p z x.1 * (𝔇.rescale d).lineSum 1 q z x.2 := by
      rw [hset, finsum_mem_biUnion hdisj (antidiagonal ν).finite_toSet fun s _ => hfin s,
        finsum_mem_coe_finset]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hAs s.1, ← hCs s.2, finsum_mem_eq_finite_toFinset_sum _ (hfin s),
        finsum_mem_eq_finite_toFinset_sum _ (hAf s.1),
        finsum_mem_eq_finite_toFinset_sum _ (hCf s.2), Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp [pair]
    obtain ⟨h1, h2⟩ := finsum_multiplierTheta_mul h hp hq hz ν
    refine ⟨hunion, ?_, hr ▸ h1, hsum.trans (hr ▸ h2.symm)⟩
    choose f hf using fun μ => h.exists_nat_lineSum h.skew hp μ z (hz.isArrivalPoint _)
    choose g hg using fun μ => h.exists_nat_lineSum h.skew hq μ z (hz.isArrivalPoint _)
    exact ⟨∑ x ∈ antidiagonal ν, f x.1 * g x.2, by rw [hsum]; push_cast; simp only [hf, hg]⟩
  · push Not at hr
    have h0 : ∀ b, 𝔇.multiplierTheta d z p b * 𝔇.multiplierTheta d z q (r - b) = 0 := by
      intro b
      by_contra hb
      obtain ⟨μ, rfl⟩ := exists_of_multiplierTheta_ne_zero h hp (left_ne_zero_of_mul hb)
      obtain ⟨κ, hκ⟩ := exists_of_multiplierTheta_ne_zero h hq (right_ne_zero_of_mul hb)
      refine hr (μ + κ) ?_
      rw [wallExponent_add]
      linear_combination (exp := 1) hκ
    rw [h.brokenLinePairs_eq_empty hp hq hr, finsum_mem_empty]
    simp only [h0, finsum_zero, Function.support_fun_zero, Set.finite_empty, true_and, and_true]
    exact ⟨0, Nat.cast_zero.symm⟩

/-- The coefficients of a combination of theta functions. -/
theorem finsum_mul_multiplierTheta (h : 𝔇.IsClusterDiagram d) {s : ι → ℤ}
    (hs : IsMultiplierExponent d s) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {c : (ι → ℤ) → k}
    (hc : ∀ r, c r ≠ 0 → ∃ ν : ex →₀ ℕ, r = s + wallExponent B ν) (ν : ex →₀ ℕ) :
    (Function.support fun r => c r * 𝔇.multiplierTheta d Q r (s + wallExponent B ν)).Finite ∧
      ∑ᶠ r, c r * 𝔇.multiplierTheta d Q r (s + wallExponent B ν) =
        ∑ x ∈ antidiagonal ν,
          c (s + wallExponent B x.1) * (𝔇.rescale d).lineSum 1 (s + wallExponent B x.1) Q x.2 := by
  have hinj := wallExponent_injective h
  obtain ⟨h1, h2⟩ := finsum_eq_sum_antidiagonal (k := k) (s := s) (ν := ν) hinj
    (f := fun r => c r * 𝔇.multiplierTheta d Q r (s + wallExponent B ν)) fun r hr => by
    obtain ⟨μ, rfl⟩ := hc r (left_ne_zero_of_mul hr)
    obtain ⟨κ, hκ⟩ := exists_of_multiplierTheta_ne_zero h (h.1.add_wallExponent hs μ)
      (right_ne_zero_of_mul hr)
    refine ⟨(μ, κ), mem_antidiagonal.2 (hinj ?_), rfl⟩
    rw [wallExponent_add]
    linear_combination (exp := 1) -hκ
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun x hx => ?_)⟩
  rw [← mem_antidiagonal.1 hx, wallExponent_add, ← add_assoc,
    multiplierTheta_add h hQ (h.1.add_wallExponent hs x.1)]

/-- **Proposition 6.4 (3)** of the source: the structure constants `α(p, q, r)` of a cluster diagram
are the coefficients of the product of the theta functions of `p` and `q` in the theta functions of
the exponents `r`, and they alone: here the product and its factors are compared at one general end
point `Q`, coefficient by coefficient, and only the exponents `p + q + p*(ν)` get a coefficient, as
the infinite sum over `r` makes sense for these. -/
theorem forall_hasStructureConstant_iff (h : 𝔇.IsClusterDiagram d) {p q : ι → ℤ}
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (c : (ι → ℤ) → k) :
    (∀ r, 𝔇.HasStructureConstant d p q r (c r)) ↔
      (∀ r, c r ≠ 0 → ∃ ν : ex →₀ ℕ, r = p + q + wallExponent B ν) ∧
      ∀ a, (Function.support fun r => c r * 𝔇.multiplierTheta d Q r a).Finite ∧
        ∑ᶠ b, 𝔇.multiplierTheta d Q p b * 𝔇.multiplierTheta d Q q (a - b) =
          ∑ᶠ r, c r * 𝔇.multiplierTheta d Q r a := by
  classical
  have hinj := wallExponent_injective h
  have hF := h.isConsistentFamily_rescale h.skew
  have hpq := isMultiplierExponent_add hp hq
  have hmul : ∀ ν, ∑ᶠ b, 𝔇.multiplierTheta d Q p b *
      𝔇.multiplierTheta d Q q (p + q + wallExponent B ν - b) = ∑ x ∈ antidiagonal ν,
        (𝔇.rescale d).productCoeff p q x.1 *
          (𝔇.rescale d).lineSum 1 (p + q + wallExponent B x.1) Q x.2 := fun ν => by
    rw [(finsum_multiplierTheta_mul h hp hq hQ ν).2, ← coeff_lineSeries_mul h.skew hF p q hQ ν,
      MvPowerSeries.coeff_mul]
    rfl
  constructor
  · intro hc
    have hsupp : ∀ r, c r ≠ 0 → ∃ ν : ex →₀ ℕ, r = p + q + wallExponent B ν := by
      intro r hr
      by_contra hno
      push Not at hno
      exact hr ((hc r).unique (h.hasStructureConstant_zero hp hq hno))
    refine ⟨hsupp, fun a => ?_⟩
    by_cases ha : ∃ ν, a = p + q + wallExponent B ν
    · obtain ⟨ν, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := finsum_mul_multiplierTheta h hpq hQ hsupp ν
      refine ⟨h1, ?_⟩
      rw [h2, hmul]
      exact Finset.sum_congr rfl fun x _ => by
        rw [(hc _).unique (h.hasStructureConstant_productCoeff hinj hp hq x.1)]
    · push Not at ha
      have h1 : ∀ r, c r * 𝔇.multiplierTheta d Q r a = 0 := by
        intro r
        by_contra hr
        obtain ⟨μ, rfl⟩ := hsupp r (left_ne_zero_of_mul hr)
        obtain ⟨κ, hκ⟩ := exists_of_multiplierTheta_ne_zero h (h.1.add_wallExponent hpq μ)
          (right_ne_zero_of_mul hr)
        exact ha (μ + κ) (by rw [hκ, wallExponent_add, add_assoc])
      refine ⟨by simp [h1], ?_⟩
      rw [← (finite_brokenLinePairs h hp hq a hQ).2.2.2, h.brokenLinePairs_eq_empty hp hq ha,
        finsum_mem_empty]
      simp [h1]
  · rintro ⟨hsupp, hc⟩ r
    by_cases hr : ∃ ν, r = p + q + wallExponent B ν
    · obtain ⟨ν, rfl⟩ := hr
      suffices key : c (p + q + wallExponent B ν) = (𝔇.rescale d).productCoeff p q ν by
        rw [key]
        exact h.hasStructureConstant_productCoeff hinj hp hq ν
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        have e := (hc (p + q + wallExponent B ν)).2
        rw [(finsum_mul_multiplierTheta h hpq hQ hsupp ν).2, hmul] at e
        have hmem : (ν, (0 : ex →₀ ℕ)) ∈ antidiagonal ν := mem_antidiagonal.2 (add_zero ν)
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
          lineSum_eq_one_of_zero, mul_one, mul_one] at e
        refine (add_right_cancel (e.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_)))).symm
        obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rw [ih x.1 (lt_of_le_of_ne (le_self_add.trans (mem_antidiagonal.1 hx).le)
          fun h1 => hne (Prod.ext h1 (by simpa [h1] using mem_antidiagonal.1 hx)))]
    · push Not at hr
      have h0 : c r = 0 := by
        by_contra hr0
        obtain ⟨ν, hν⟩ := hsupp r hr0
        exact hr ν hν
      rw [h0]
      exact h.hasStructureConstant_zero hp hq hr

end Checks.Scattering
