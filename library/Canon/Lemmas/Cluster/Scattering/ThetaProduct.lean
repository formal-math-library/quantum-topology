/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ThetaFamily

/-!
# Products of sums over broken lines

At the quantum parameter `1` the crossings of a consistent family are multiplicative in the
exponent, so the transports respect products. A family of series that corresponds under the
transports is determined by its coefficients at far points. Hence the product of the sums over
broken lines of two exponents is a combination of such sums, whose coefficients are the products
at points far along their exponent, and these coefficients are those of an associative product.

## Main definitions

* `Cluster.ScatteringDiagram.lineSeries`: the sums over broken lines as a series.
* `Cluster.ScatteringDiagram.productCoeff`: the coefficient of the product at a far point.

## Main statements

* `Cluster.ScatteringDiagram.productCoeff_eq`;
* `Cluster.ScatteringDiagram.coeff_lineSeries_mul`;
* `Cluster.ScatteringDiagram.sum_productCoeff_assoc`;
* `Cluster.ScatteringDiagram.finite_support_of_productCoeff_ne_zero`;
* `Cluster.ScatteringDiagram.finite_setOf_productCoeff_ne_zero`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

omit [CommRing k] in
/-- A point that is far up to a degree is far up to the degrees below it. -/
theorem IsFarPoint.mono {z : ι → ℝ} {r : ι → ℤ} {μ ν : ex →₀ ℕ} (h : IsFarPoint z r ν)
    (hμ : μ ≤ ν) : IsFarPoint z r μ :=
  fun p hp => h p (hp.trans hμ)

/-- A map of monomials that is multiplicative in the exponent. -/
def IsMultiplicative (Θ : (ι → ℤ) → MvPowerSeries ex k) : Prop :=
  Θ 0 = 1 ∧ ∀ m m', Θ (m + m') = Θ m * Θ m'

variable [DecidableEq ι] {B : Matrix ι ex ℤ}

omit [DecidableEq ι] [Fintype ι] in
/-- A multiplicative map is one product of powers along the exponents of degrees. -/
theorem IsMultiplicative.map_add_wallExponent {Θ : (ι → ℤ) → MvPowerSeries ex k}
    (h : IsMultiplicative Θ) (m : ι → ℤ) (p : ex →₀ ℕ) :
    Θ (m + wallExponent B p) =
      Θ m * p.prod fun j n => Θ (wallExponent B (Finsupp.single j 1)) ^ n := by
  classical
  induction p using Finsupp.induction₂ generalizing m with
  | zero => simp [wallExponent_zero]
  | add_single j n f hj _ ih =>
    have hpow : ∀ n : ℕ, Θ (n • wallExponent B (Finsupp.single j 1)) =
        Θ (wallExponent B (Finsupp.single j 1)) ^ n := fun n => by
      induction n with
      | zero => rw [zero_smul, pow_zero, h.1]
      | succ n ihn => rw [succ_nsmul, h.2, ihn, pow_succ]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
      show ((Finsupp.single j n).prod fun i a => Θ (wallExponent B (Finsupp.single i 1)) ^ a) =
        Θ (wallExponent B (Finsupp.single j 1)) ^ n from Finsupp.prod_single_index (pow_zero _),
      ← mul_assoc, ← ih, ← hpow, ← h.2, add_assoc, ← wallExponent_nsmul, ← wallExponent_add,
      Finsupp.smul_single_one]

omit [Fintype ι] in
/-- A multiplicative map respects products of series. -/
theorem IsMultiplicative.crossingComp_mul [Fintype ι] {Θ : (ι → ℤ) → MvPowerSeries ex k}
    (h : IsMultiplicative Θ) (V W : MvPowerSeries ex k) (s s' : ι → ℤ) :
    crossingComp B Θ (fun _ => V * W) (s + s') =
      crossingComp B Θ (fun _ => V) s * crossingComp B Θ (fun _ => W) s' := by
  have ha : MvPowerSeries.HasSubst fun j : ex =>
      MvPowerSeries.X j * Θ (wallExponent B (Finsupp.single j 1)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by simp
  simp only [crossingComp_eq_mul_subst (fun j => Θ (wallExponent B (Finsupp.single j 1)))
    (fun m p => h.map_add_wallExponent m p)]
  rw [h.2, ← MvPowerSeries.coe_substAlgHom ha, map_mul]
  ring

/-- Composites of multiplicative maps are multiplicative. -/
theorem IsMultiplicative.crossingComp {Θ₁ Θ₂ : (ι → ℤ) → MvPowerSeries ex k}
    (h₂ : IsMultiplicative Θ₂) (h₁ : IsMultiplicative Θ₁) :
    IsMultiplicative (crossingComp B Θ₂ Θ₁) := by
  have hconst : ∀ m, Cluster.crossingComp B Θ₂ Θ₁ m =
      Cluster.crossingComp B Θ₂ (fun _ => Θ₁ m) m := fun m => rfl
  refine ⟨?_, fun m m' => ?_⟩
  · rw [hconst, h₁.1, show (fun _ : ι → ℤ => (1 : MvPowerSeries ex k)) = fun _ => 1 from rfl,
      crossingComp_one_right, h₂.1]
  · rw [hconst, hconst, hconst, h₁.2, h₂.crossingComp_mul]

/-- At the parameter `1` a crossing is multiplicative. -/
theorem isMultiplicative_wallAutomorphism (hB : ∀ i j : ex, B i j = -B j i) {n : ex →₀ ℕ}
    (hn : n ≠ 0) {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1) {σ : SignType}
    (hσ : σ ≠ 0) : IsMultiplicative (wallAutomorphism (1 : kˣ) n f σ : (ι → ℤ) → _) := by
  have hunit : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hf]; exact isUnit_one)
  have hone : ∀ m : ι → ℤ, wallHeight n m = 0 →
      wallAutomorphism (1 : kˣ) n f σ m = 1 := fun m hm => by
    classical
    ext ν
    rw [coeff_wallAutomorphism_of_wallHeight_eq_zero _ hn f σ hm, MvPowerSeries.coeff_one]
  refine ⟨hone 0 (by simp [wallHeight]), fun m m' => ?_⟩
  set g : ℤ → PowerSeries k := fun s => crossingSeries (1 : kˣ) f s σ with hg
  have hcomp := congrFun (crossingComp_monomialAutomorphism hB (1 : kˣ) hn g
    fun _ => g (wallHeight n m')) m
  have hsum : wallHeight n (m + m') = wallHeight n m + wallHeight n m' := add_dotProduct m m' _
  have hprod : g (wallHeight n (m + m')) = g (wallHeight n m) * g (wallHeight n m') := by
    simp only [hg, crossingSeries_one_eq_zpow hunit.unit hunit.unit_spec hf _ hσ]
    rw [hsum, mul_add, zpow_add, Units.val_mul]
  have hcoeff : ∀ (G : ℤ → PowerSeries k) (x : ι → ℤ) (ν : ex →₀ ℕ),
      MvPowerSeries.coeff ν (monomialAutomorphism (1 : kˣ) n G x) =
        MvPowerSeries.coeff ν (monomialAutomorphism (1 : kˣ) n
          (fun _ => G (wallHeight n x)) m) := by
    intro G x ν
    by_cases hν : ∃ j : ℕ, ν = j • n
    · obtain ⟨j, rfl⟩ := hν
      rw [coeff_monomialAutomorphism_nsmul _ hn, coeff_monomialAutomorphism_nsmul _ hn]
      simp
    · push Not at hν
      rw [coeff_monomialAutomorphism_eq_zero _ n _ _ hν,
        coeff_monomialAutomorphism_eq_zero _ n _ _ hν]
  ext ν
  rw [wallAutomorphism, ← hg, hcoeff g (m + m'), hprod,
    ← hcoeff (fun s => g s * g (wallHeight n m')) m, ← hcomp, coeff_crossingComp,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcoeff g m', hcoeff (fun _ => g (wallHeight n m')) (m + wallExponent B p.1)]

/-- At the parameter `1` a composite of crossings is multiplicative. -/
theorem isMultiplicative_eventProduct (hB : ∀ i j : ex, B i j = -B j i)
    {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l)
    (hσ : ∀ e ∈ l, e.2.2 ≠ 0) : IsMultiplicative (eventProduct B (1 : kˣ) l) := by
  induction l with
  | nil => exact ⟨rfl, fun _ _ => (one_mul 1).symm⟩
  | cons e l ih =>
    exact (ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
      fun x hx => hσ x (List.mem_cons_of_mem e hx)).crossingComp
        (isMultiplicative_wallAutomorphism hB (hl e List.mem_cons_self).1
          (hl e List.mem_cons_self).2 (hσ e List.mem_cons_self))

namespace IsConsistentFamily

/-- At the parameter `1` the transport is multiplicative. -/
theorem isMultiplicative_pathTransport (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B (1 : kˣ) F) {a b : ι → ℝ} (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) : IsMultiplicative (pathTransport B (1 : kˣ) F a b) := by
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self]
    exact ⟨rfl, fun _ _ => (one_mul 1).symm⟩
  obtain ⟨γ, hγ, rfl, rfl, -⟩ :=
    exists_isGenericPath_segment hne ha hb isOpen_univ fun _ _ => trivial
  have key : ∀ ν : ex →₀ ℕ, ∃ Θ : (ι → ℤ) → MvPowerSeries ex k, IsMultiplicative Θ ∧
      ∀ m, ∀ μ ≤ ν, MvPowerSeries.coeff μ (pathTransport B (1 : kˣ) F (γ 0) (γ 1) m) =
        MvPowerSeries.coeff μ (Θ m) := by
    intro ν
    obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
    refine ⟨_, isMultiplicative_eventProduct hB (isEventSeq_crossingEvent hF.1 hts) fun e he => ?_,
      fun m μ hμ => hF.coeff_pathTransport_eq hγ hne hts (Finsupp.degree_mono hμ) m⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact hts.sign_ne_zero hγ ht
  classical
  refine ⟨?_, fun m m' => ?_⟩ <;> ext ν <;> obtain ⟨Θ, hΘ, h⟩ := key ν
  · rw [h 0 ν le_rfl, hΘ.1]
  · rw [h _ ν le_rfl, hΘ.2, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [h m p.1 (le_self_add.trans (mem_antidiagonal.1 hp).le),
      h m' p.2 (le_add_self.trans (mem_antidiagonal.1 hp).le)]

end IsConsistentFamily

namespace ScatteringDiagram

variable (𝔇 : ScatteringDiagram B k)

/-- The sums over broken lines for `m` that end at `Q`, as a series. -/
noncomputable def lineSeries (q : kˣ) (m : ι → ℤ) (Q : ι → ℝ) : MvPowerSeries ex k :=
  fun ν => 𝔇.lineSum q m Q ν

/-- The coefficients of `lineSeries`. -/
theorem coeff_lineSeries (q : kˣ) (m : ι → ℤ) (Q : ι → ℝ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (𝔇.lineSeries q m Q) = 𝔇.lineSum q m Q ν :=
  rfl

open Classical in
/-- The coefficient at a far point of the product of the sums over broken lines for two
exponents. -/
noncomputable def productCoeff (m m' : ι → ℤ) (ν : ex →₀ ℕ) : k :=
  MvPowerSeries.coeff ν
    (𝔇.lineSeries 1 m (Classical.choose (exists_isFarPoint (m + m' + wallExponent B ν) ν)) *
      𝔇.lineSeries 1 m' (Classical.choose (exists_isFarPoint (m + m' + wallExponent B ν) ν)))

/-- The combination of sums over broken lines with the coefficients `α`. -/
noncomputable def lineCombination (r : ι → ℤ) (α : (ex →₀ ℕ) → k) (Q : ι → ℝ) :
    MvPowerSeries ex k :=
  fun ν => ∑ p ∈ antidiagonal ν, α p.1 * 𝔇.lineSum 1 (r + wallExponent B p.1) Q p.2

variable {𝔇}

/-- A series at each point that corresponds under the transports vanishes if it vanishes at the
far points. -/
theorem coeff_eq_zero_of_isFarPoint {q : kˣ} {r : ι → ℤ} (V : (ι → ℝ) → MvPowerSeries ex k)
    (hV : ∀ Q Q', IsGenericOn 0 Q → IsGenericOn 0 Q' →
      V Q' = crossingComp B (pathTransport B q F Q Q') (fun _ => V Q) r)
    (hfar : ∀ ν, ∃ z, IsGenericOn 0 z ∧ IsFarPoint z (r + wallExponent B ν) ν ∧
      MvPowerSeries.coeff ν (V z) = 0)
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (ν : ex →₀ ℕ) : MvPowerSeries.coeff ν (V Q) = 0 := by
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν Q with
  | _ N ih =>
    subst hN
    obtain ⟨z, hz, hzfar, hz0⟩ := hfar ν
    rw [hV z Q hz hQ, coeff_crossingComp]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases eq_or_ne p.2 0 with h2 | h2
    · rw [show p.1 = ν by simpa [h2] using mem_antidiagonal.1 hp, hz0, zero_mul]
    · have hd : p.1.degree + p.2.degree = ν.degree := by
        rw [← map_add, mem_antidiagonal.1 hp]
      have : p.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).1 h)
      rw [ih _ (by omega) hz p.1 rfl, zero_mul]

/-- Only the straight line arrives with the initial exponent. -/
theorem lineSum_eq_one_of_zero (q : kˣ) (m : ι → ℤ) (Q : ι → ℝ) : 𝔇.lineSum q m Q 0 = 1 := by
  have he : bendDegrees (ex := ex) 0 = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
    have h := degree_sub_lt_of_mem_bendDegrees hp
    simp at h
  rw [lineSum, if_pos rfl, he, Finset.attach_empty, Finset.sum_empty, add_zero]

variable (hB : ∀ i j : ex, B i j = -B j i)
  (hF : IsConsistentFamily B (1 : kˣ) 𝔇.wallFunctionAt)

include hB hF

/-- The sums over broken lines correspond under the transports, as series. -/
theorem lineSeries_pathTransport (m : ι → ℤ) {Q Q' : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQ' : IsGenericOn 0 Q') : 𝔇.lineSeries 1 m Q' =
      crossingComp B (pathTransport B (1 : kˣ) 𝔇.wallFunctionAt Q Q')
        (fun _ => 𝔇.lineSeries 1 m Q) m := by
  ext ν
  rw [coeff_lineSeries, lineSum_pathTransport hB hF m hQ hQ', coeff_crossingComp]
  rfl

/-- Their products correspond under the transports. -/
theorem lineSeries_mul_pathTransport (m m' : ι → ℤ) {Q Q' : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQ' : IsGenericOn 0 Q') : 𝔇.lineSeries 1 m Q' * 𝔇.lineSeries 1 m' Q' =
      crossingComp B (pathTransport B (1 : kˣ) 𝔇.wallFunctionAt Q Q')
        (fun _ => 𝔇.lineSeries 1 m Q * 𝔇.lineSeries 1 m' Q) (m + m') := by
  rw [(hF.isMultiplicative_pathTransport hB hQ hQ').crossingComp_mul,
    ← lineSeries_pathTransport hB hF m hQ hQ', ← lineSeries_pathTransport hB hF m' hQ hQ']

/-- Combinations of sums over broken lines correspond under the transports. -/
theorem lineCombination_pathTransport (r : ι → ℤ) (α : (ex →₀ ℕ) → k) {Q Q' : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQ' : IsGenericOn 0 Q') : 𝔇.lineCombination r α Q' =
      crossingComp B (pathTransport B (1 : kˣ) 𝔇.wallFunctionAt Q Q')
        (fun _ => 𝔇.lineCombination r α Q) r := by
  ext ν
  have hc : ∀ x μ, MvPowerSeries.coeff μ (𝔇.lineCombination r α x) =
      ∑ p ∈ antidiagonal μ, α p.1 * 𝔇.lineSum 1 (r + wallExponent B p.1) x p.2 := fun _ _ => rfl
  simp only [coeff_crossingComp, hc, lineSum_pathTransport hB hF _ hQ hQ', Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩)
    (fun t => ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [← add_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [wallExponent_add, ← add_assoc, mul_assoc]

/-- At a far point a combination has the coefficient `α`. -/
theorem coeff_lineCombination_of_isFarPoint (r : ι → ℤ) (α : (ex →₀ ℕ) → k) {z : ι → ℝ}
    (hz : IsGenericOn 0 z) {ν : ex →₀ ℕ} (hfar : IsFarPoint z (r + wallExponent B ν) ν) :
    MvPowerSeries.coeff ν (𝔇.lineCombination r α z) = α ν := by
  classical
  change ∑ p ∈ antidiagonal ν, α p.1 * 𝔇.lineSum 1 (r + wallExponent B p.1) z p.2 = α ν
  have h : ∀ p ∈ antidiagonal ν,
      𝔇.lineSum 1 (r + wallExponent B p.1) z p.2 = if p.2 = 0 then 1 else 0 := fun p hp => by
    refine lineSum_of_isFarPoint hB hF hz ?_
    rw [add_assoc, ← wallExponent_add, mem_antidiagonal.1 hp]
    exact hfar.mono (le_add_self.trans (mem_antidiagonal.1 hp).le)
  rw [Finset.sum_eq_single (ν, 0)]
  · rw [h (ν, 0) (mem_antidiagonal.2 (add_zero ν)), if_pos rfl, mul_one]
  · intro p hp hne
    rw [h p hp, if_neg fun h2 => hne (Prod.ext (by simpa [h2] using mem_antidiagonal.1 hp) h2),
      mul_zero]
  · simp

/-- The coefficient of the product is the same at all far points. -/
theorem productCoeff_eq (m m' : ι → ℤ) {z : ι → ℝ} (hz : IsGenericOn 0 z) {ν : ex →₀ ℕ}
    (hfar : IsFarPoint z (m + m' + wallExponent B ν) ν) :
    MvPowerSeries.coeff ν (𝔇.lineSeries 1 m z * 𝔇.lineSeries 1 m' z) = 𝔇.productCoeff m m' ν := by
  obtain ⟨hf, hff⟩ := Classical.choose_spec (exists_isFarPoint (m + m' + wallExponent B ν) ν)
  rw [lineSeries_mul_pathTransport hB hF m m' hf hz,
    hF.coeff_crossingComp_pathTransport_of_isFarPoint hB hf hz hff hfar]
  rfl

/-- The product of two sums over broken lines is the combination with the coefficients of the
product. -/
theorem coeff_lineSeries_mul (m m' : ι → ℤ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (𝔇.lineSeries 1 m Q * 𝔇.lineSeries 1 m' Q) =
      ∑ p ∈ antidiagonal ν, 𝔇.productCoeff m m' p.1 *
        𝔇.lineSum 1 (m + m' + wallExponent B p.1) Q p.2 := by
  refine sub_eq_zero.1 ((map_sub (MvPowerSeries.coeff ν) _
    (𝔇.lineCombination (m + m') (𝔇.productCoeff m m') Q)).symm.trans ?_)
  refine coeff_eq_zero_of_isFarPoint (B := B) (r := m + m') (q := (1 : kˣ)) (F := 𝔇.wallFunctionAt) (fun x =>
    𝔇.lineSeries 1 m x * 𝔇.lineSeries 1 m' x -
      𝔇.lineCombination (m + m') (𝔇.productCoeff m m') x) (fun a b ha hb => ?_) (fun μ => ?_) hQ ν
  · rw [lineSeries_mul_pathTransport hB hF m m' ha hb,
      lineCombination_pathTransport hB hF _ _ ha hb]
    ext μ
    simp only [coeff_crossingComp, map_sub, sub_mul, Finset.sum_sub_distrib]
  · obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + m' + wallExponent B μ) μ
    exact ⟨z, hz, hfar, by rw [map_sub, productCoeff_eq hB hF m m' hz hfar,
      coeff_lineCombination_of_isFarPoint hB hF _ _ hz hfar, sub_self]⟩

/-- The sums over broken lines for the exponent `0` are those of the constant `1`. -/
theorem lineSeries_zero {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) : 𝔇.lineSeries 1 0 Q = 1 := by
  classical
  ext ν
  refine sub_eq_zero.1 ((map_sub (MvPowerSeries.coeff ν) _ _).symm.trans ?_)
  refine coeff_eq_zero_of_isFarPoint (B := B) (r := (0 : ι → ℤ)) (q := (1 : kˣ)) (F := 𝔇.wallFunctionAt)
    (fun x => 𝔇.lineSeries 1 0 x - 1) (fun a b ha hb => ?_) (fun μ => ?_) hQ ν
  · rw [lineSeries_pathTransport hB hF 0 ha hb]
    ext μ
    simp only [coeff_crossingComp, map_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [← coeff_crossingComp (B := B) (pathTransport B (1 : kˣ) 𝔇.wallFunctionAt a b)
      (fun _ => 1) 0 μ, crossingComp_one_right, (hF.isMultiplicative_pathTransport hB ha hb).1]
  · obtain ⟨z, hz, hfar⟩ := exists_isFarPoint ((0 : ι → ℤ) + wallExponent B μ) μ
    refine ⟨z, hz, hfar, ?_⟩
    rw [map_sub, coeff_lineSeries, lineSum_of_isFarPoint hB hF hz hfar, MvPowerSeries.coeff_one,
      sub_self]

/-- The coefficients of the product are symmetric. -/
theorem productCoeff_comm (m m' : ι → ℤ) (ν : ex →₀ ℕ) :
    𝔇.productCoeff m m' ν = 𝔇.productCoeff m' m ν := by
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + m' + wallExponent B ν) ν
  rw [← productCoeff_eq hB hF m m' hz hfar,
    ← productCoeff_eq hB hF m' m hz (add_comm m m' ▸ hfar), mul_comm]

/-- The exponent `0` is the unit of the product. -/
theorem productCoeff_zero_left (m : ι → ℤ) (ν : ex →₀ ℕ) :
    𝔇.productCoeff 0 m ν = if ν = 0 then 1 else 0 := by
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint ((0 : ι → ℤ) + m + wallExponent B ν) ν
  rw [← productCoeff_eq hB hF 0 m hz hfar, lineSeries_zero hB hF hz, one_mul, coeff_lineSeries,
    lineSum_of_isFarPoint hB hF hz (by rwa [zero_add] at hfar)]

/-- At a far point a triple product is the composite of two products. -/
theorem coeff_lineSeries_mul_mul_of_isFarPoint (m₁ m₂ m₃ : ι → ℤ) {z : ι → ℝ}
    (hz : IsGenericOn 0 z) {ν : ex →₀ ℕ}
    (hfar : IsFarPoint z (m₁ + m₂ + m₃ + wallExponent B ν) ν) :
    MvPowerSeries.coeff ν
        (𝔇.lineSeries 1 m₁ z * 𝔇.lineSeries 1 m₂ z * 𝔇.lineSeries 1 m₃ z) =
      ∑ p ∈ antidiagonal ν, 𝔇.productCoeff m₁ m₂ p.1 *
        𝔇.productCoeff (m₁ + m₂ + wallExponent B p.1) m₃ p.2 := by
  classical
  have hinner : ∀ p ∈ antidiagonal ν,
      𝔇.productCoeff (m₁ + m₂ + wallExponent B p.1) m₃ p.2 =
        ∑ r ∈ antidiagonal p.2, 𝔇.lineSum 1 (m₁ + m₂ + wallExponent B p.1) z r.1 *
          𝔇.lineSum 1 m₃ z r.2 := fun p hp => by
    rw [← productCoeff_eq hB hF _ _ hz (?_ : IsFarPoint z
      (m₁ + m₂ + wallExponent B p.1 + m₃ + wallExponent B p.2) p.2), MvPowerSeries.coeff_mul]
    · rfl
    · rw [show m₁ + m₂ + wallExponent B p.1 + m₃ + wallExponent B p.2 =
        m₁ + m₂ + m₃ + wallExponent B (p.1 + p.2) by rw [wallExponent_add]; abel,
        mem_antidiagonal.1 hp]
      exact hfar.mono (le_add_self.trans (mem_antidiagonal.1 hp).le)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p hp => congrArg _ (hinner p hp)).symm
  rw [MvPowerSeries.coeff_mul]
  simp only [coeff_lineSeries_mul hB hF m₁ m₂ hz, coeff_lineSeries, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t => ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [← add_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    exact ⟨by rw [add_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ h
    exact mul_assoc _ _ _

/-- The product is associative. -/
theorem sum_productCoeff_assoc (m₁ m₂ m₃ : ι → ℤ) (ν : ex →₀ ℕ) :
    ∑ p ∈ antidiagonal ν, 𝔇.productCoeff m₁ m₂ p.1 *
        𝔇.productCoeff (m₁ + m₂ + wallExponent B p.1) m₃ p.2 =
      ∑ p ∈ antidiagonal ν, 𝔇.productCoeff m₂ m₃ p.1 *
        𝔇.productCoeff m₁ (m₂ + m₃ + wallExponent B p.1) p.2 := by
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m₁ + m₂ + m₃ + wallExponent B ν) ν
  rw [← coeff_lineSeries_mul_mul_of_isFarPoint hB hF m₁ m₂ m₃ hz hfar,
    show 𝔇.lineSeries 1 m₁ z * 𝔇.lineSeries 1 m₂ z * 𝔇.lineSeries 1 m₃ z =
      𝔇.lineSeries 1 m₂ z * 𝔇.lineSeries 1 m₃ z * 𝔇.lineSeries 1 m₁ z by ring,
    coeff_lineSeries_mul_mul_of_isFarPoint hB hF m₂ m₃ m₁ hz (by
      rwa [show m₂ + m₃ + m₁ = m₁ + m₂ + m₃ by abel])]
  exact Finset.sum_congr rfl fun p _ => by rw [productCoeff_comm hB hF _ m₁]

/-- Where the sums over broken lines of two exponents are natural numbers, so are the coefficients
of their product. -/
theorem exists_productCoeff_eq_natCast {m m' : ι → ℤ}
    (hm : ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, 𝔇.lineSum 1 m x μ = a)
    (hm' : ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, 𝔇.lineSum 1 m' x μ = a)
    (ν : ex →₀ ℕ) : ∃ a : ℕ, 𝔇.productCoeff m m' ν = a := by
  classical
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + m' + wallExponent B ν) ν
  choose f hf using hm z hz
  choose f' hf' using hm' z hz
  refine ⟨∑ p ∈ antidiagonal ν, f p.1 * f' p.2, ?_⟩
  rw [← productCoeff_eq hB hF m m' hz hfar, MvPowerSeries.coeff_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [coeff_lineSeries, coeff_lineSeries, hf, hf', Nat.cast_mul]

/-- In a monoid of exponents with the exponents of degrees whose sums over broken lines are natural
numbers, the degree of an exponent that occurs in a product plus that of a term of its sum is the
sum of the degrees of two terms of the factors. -/
theorem exists_add_eq_of_productCoeff_ne_zero [CharZero k] {L : AddSubmonoid (ι → ℤ)}
    (hL : ∀ p, wallExponent B p ∈ L)
    (hnat : ∀ m ∈ L, ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, 𝔇.lineSum 1 m x μ = a)
    {m m' : ι → ℤ} (hmL : m ∈ L) (hm'L : m' ∈ L) {κ μ : ex →₀ ℕ}
    (hκ : 𝔇.productCoeff m m' κ ≠ 0) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hμ : 𝔇.lineSum 1 (m + m' + wallExponent B κ) Q μ ≠ 0) :
    ∃ a b, 𝔇.lineSum 1 m Q a ≠ 0 ∧ 𝔇.lineSum 1 m' Q b ≠ 0 ∧ a + b = κ + μ := by
  classical
  have hne : MvPowerSeries.coeff (κ + μ) (𝔇.lineSeries 1 m Q * 𝔇.lineSeries 1 m' Q) ≠ 0 := by
    rw [coeff_lineSeries_mul hB hF m m' hQ]
    choose f hf using fun d =>
      exists_productCoeff_eq_natCast hB hF (hnat m hmL) (hnat m' hm'L) d
    choose g hg using fun p μ => hnat _ (add_mem (add_mem hmL hm'L) (hL p)) Q hQ μ
    simp only [hf, hg, ← Nat.cast_mul, ← Nat.cast_sum, Ne, Nat.cast_eq_zero,
      Finset.sum_eq_zero_iff, not_forall]
    refine ⟨(κ, μ), mem_antidiagonal.2 rfl, Nat.mul_ne_zero (fun h => hκ ?_) fun h => hμ ?_⟩
    · rw [hf, h, Nat.cast_zero]
    · rw [hg, h, Nat.cast_zero]
  rw [MvPowerSeries.coeff_mul] at hne
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨p.1, p.2, left_ne_zero_of_mul hp0, right_ne_zero_of_mul hp0, mem_antidiagonal.1 hp⟩

/-- An exponent that occurs in the product of two finite sums has a finite sum. -/
theorem finite_support_of_productCoeff_ne_zero [CharZero k] {L : AddSubmonoid (ι → ℤ)}
    (hL : ∀ p, wallExponent B p ∈ L)
    (hnat : ∀ m ∈ L, ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, 𝔇.lineSum 1 m x μ = a)
    {m m' : ι → ℤ} (hmL : m ∈ L) (hm'L : m' ∈ L) {κ : ex →₀ ℕ}
    (hκ : 𝔇.productCoeff m m' κ ≠ 0) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hm : (Function.support (𝔇.lineSum 1 m Q)).Finite)
    (hm' : (Function.support (𝔇.lineSum 1 m' Q)).Finite) :
    (Function.support (𝔇.lineSum 1 (m + m' + wallExponent B κ) Q)).Finite := by
  classical
  refine Set.Finite.subset ((hm.toFinset.biUnion fun a =>
    hm'.toFinset.image fun b => a + b - κ).finite_toSet) fun μ hμ => ?_
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_add_eq_of_productCoeff_ne_zero hB hF hL hnat hmL hm'L hκ hQ hμ
  refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, hm.mem_toFinset.2 ha, Finset.mem_image.2
    ⟨b, hm'.mem_toFinset.2 hb, ?_⟩⟩)
  rw [hab, add_tsub_cancel_left]

/-- Two finite sums have finitely many exponents in their product. -/
theorem finite_setOf_productCoeff_ne_zero [CharZero k] {L : AddSubmonoid (ι → ℤ)}
    (hL : ∀ p, wallExponent B p ∈ L)
    (hnat : ∀ m ∈ L, ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, 𝔇.lineSum 1 m x μ = a)
    {m m' : ι → ℤ} (hmL : m ∈ L) (hm'L : m' ∈ L) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hm : (Function.support (𝔇.lineSum 1 m Q)).Finite)
    (hm' : (Function.support (𝔇.lineSum 1 m' Q)).Finite) :
    {κ | 𝔇.productCoeff m m' κ ≠ 0}.Finite := by
  classical
  refine Set.Finite.subset ((hm.toFinset.biUnion fun a =>
    hm'.toFinset.image fun b => a + b).finite_toSet) fun κ hκ => ?_
  have h1 : 𝔇.lineSum 1 (m + m' + wallExponent B κ) Q 0 ≠ 0 := by
    rw [lineSum_eq_one_of_zero]
    exact one_ne_zero
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_add_eq_of_productCoeff_ne_zero hB hF hL hnat hmL hm'L hκ hQ h1
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, hm.mem_toFinset.2 ha, Finset.mem_image.2
    ⟨b, hm'.mem_toFinset.2 hb, by rw [hab, add_zero]⟩⟩)

end ScatteringDiagram

end Cluster
