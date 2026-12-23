import Canon.Braid.BandOrder
import Canon.Garside.Basic
import Canon.Lemmas.Braid.BandInfSup
import Canon.Lemmas.Braid.BandSummit
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# Tests for the order of Birman, Ko and Lee, infimum, supremum and intervals

The relation is a partial order on the braid group, reversed by inversion, and a braid is above
`1` exactly when it is a product of band generators. Against a power of `δ` it is the
comparison in the prefix order, though not in general. On at least two strands every braid
lies between two powers of `δ`, the infimum and the supremum are attained, and they are the
infimum and the supremum of `Canon.Garside.Basic` for the band generators and `δ`. Values:
powers of `δ`, band generators, inverses, `σ 0 * σ 1` on three strands. The interval `[u, v]`
is finite, empty for `v < u`, the single braid `δ ^ u` for `u = v`, and `[0, 1]` is the set of
canonical factors, five braids on three strands; intervals are carried to intervals by
inversion, by multiplication with powers of `δ` and by products.
-/

namespace Braid.BandOrderSanity

open Garside Garside.Summit Braid.BraidGroup Braid.DualThree Submonoid

variable {n : ℕ}

/-! ### The order -/

/-- The relation is reflexive. -/
theorem bandLE_refl (V : BraidGroup n) : BandLE V V :=
  ⟨1, one_mem _, 1, one_mem _, by group⟩

/-- The relation is transitive. -/
theorem bandLE_trans {U V W : BraidGroup n} (h₁ : BandLE U V) (h₂ : BandLE V W) :
    BandLE U W := by
  obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := h₁
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := h₂
  exact ⟨Q₁ * P₁, mul_mem hQ₁ hP₁, P₂ * Q₂, mul_mem hP₂ hQ₂, by group⟩

/-- The relation is antisymmetric, so it is a partial order on the braid group. -/
theorem bandLE_antisymm {V W : BraidGroup n} (h₁ : BandLE V W) (h₂ : BandLE W V) : V = W := by
  obtain ⟨P₁, hP₁, P₂, hP₂, hW⟩ := h₁
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hV⟩ := h₂
  exact eq_of_eq_mul_mul_of_eq_mul_mul hP₁ hP₂ hQ₁ hQ₂ hW hV

/-- A braid is above `1` exactly when it is a product of band generators. -/
theorem one_bandLE_iff (W : BraidGroup n) : BandLE 1 W ↔ W ∈ bandSubmonoid n := by
  constructor
  · rintro ⟨P₁, hP₁, P₂, hP₂, rfl⟩
    simpa using mul_mem hP₁ hP₂
  · intro h
    exact ⟨W, h, 1, one_mem _, by group⟩

/-- The products of band generators are the positive braid monoid of Birman, Ko and Lee
inside the braid group: the monoid presented by the band generators and their relations maps
injectively to the braid group, and `V ≤ W` exactly when `W = P₁ * V * P₂` for the images
`P₁`, `P₂` of two of its elements. -/
theorem bandLE_iff_exists_bandMonoid (V W : BraidGroup n) :
    Function.Injective (BandMonoid.toBraidGroup n) ∧
      (BandLE V W ↔ ∃ p₁ p₂ : BandMonoid n,
        W = BandMonoid.toBraidGroup n p₁ * V * BandMonoid.toBraidGroup n p₂) := by
  refine ⟨BandMonoid.toBraidGroup_injective n, ?_, ?_⟩
  · rintro ⟨P₁, h₁, P₂, h₂, rfl⟩
    rw [← BandMonoid.mrange_toBraidGroup] at h₁ h₂
    obtain ⟨p₁, rfl⟩ := h₁
    obtain ⟨p₂, rfl⟩ := h₂
    exact ⟨p₁, p₂, rfl⟩
  · rintro ⟨p₁, p₂, rfl⟩
    refine ⟨_, ?_, _, ?_, rfl⟩
    · rw [← BandMonoid.mrange_toBraidGroup]
      exact ⟨p₁, rfl⟩
    · rw [← BandMonoid.mrange_toBraidGroup]
      exact ⟨p₂, rfl⟩

/-- Inversion reverses the order. -/
theorem bandLE_inv_iff (V W : BraidGroup n) : BandLE W⁻¹ V⁻¹ ↔ BandLE V W :=
  exists_inv_eq_mul_inv_mul_iff

/-- A power of `δ` is below `W` exactly when it divides `W` on the left with a quotient that is
a product of band generators: against a power of `δ` the order is the prefix order. -/
theorem dualGarside_zpow_bandLE_iff (u : ℤ) (W : BraidGroup n) :
    BandLE (dualGarside n ^ u) W ↔ (dualGarside n ^ u)⁻¹ * W ∈ bandSubmonoid n :=
  exists_eq_mul_dualGarside_zpow_mul_iff

/-- A braid `W` is below a power of `δ` exactly when `W⁻¹` times that power is a product of
band generators. -/
theorem bandLE_dualGarside_zpow_iff (W : BraidGroup n) (v : ℤ) :
    BandLE W (dualGarside n ^ v) ↔ W⁻¹ * dualGarside n ^ v ∈ bandSubmonoid n :=
  exists_dualGarside_zpow_eq_mul_mul_iff

/-- On at least two strands the powers of `δ` are ordered like their exponents. -/
theorem dualGarside_zpow_bandLE_zpow_iff (hn : 2 ≤ n) (u v : ℤ) :
    BandLE (dualGarside n ^ u) (dualGarside n ^ v) ↔ u ≤ v :=
  (dualGarside_zpow_bandLE_iff u _).trans (dualGarside_zpow_inv_mul_zpow_mem_iff hn)

/-- Every band generator lies between `1` and `δ`. -/
theorem band_bandLE_dualGarside {t s : Fin n} (h : s < t) :
    BandLE 1 (band t s) ∧ BandLE (band t s) (dualGarside n) := by
  refine ⟨(one_bandLE_iff _).2 (Submonoid.subset_closure ⟨t, s, h, rfl⟩), ?_⟩
  have := (bandLE_dualGarside_zpow_iff (band t s) 1).2
    (by simpa using DualGarside.band_inv_mul_dualGarside_mem h)
  simpa using this

/-- The order is not the prefix order: on three strands `σ 1` is below `σ 0 * σ 1`, but
`σ 0 * σ 1` is not `σ 1` times a product of band generators. -/
theorem bandLE_of_not_prefix :
    BandLE (σ 1 : BraidGroup 3) (σ 0 * σ 1) ∧
      ((σ 1 : BraidGroup 3))⁻¹ * (σ 0 * σ 1) ∉ bandSubmonoid 3 :=
  ⟨⟨σ 0, Submonoid.subset_closure (σ_mem_bandGenerators _), 1, one_mem _, by group⟩,
    σ_one_inv_mul_σ_zero_mul_σ_one_notMem⟩

/-- On at least two strands `δ` is not below `1`. -/
theorem not_dualGarside_bandLE_one (hn : 2 ≤ n) : ¬BandLE (dualGarside n) (1 : BraidGroup n) := by
  intro h
  have h1 := (dualGarside_zpow_bandLE_zpow_iff hn 1 0).1 (by simpa using h)
  norm_num at h1

/-! ### Infimum and supremum -/

/-- The infimum is the infimum of the general theory of `Canon.Garside.Basic`, taken for the
band generators and the element `δ`. -/
theorem garsideInf_eq_inf (W : BraidGroup n) :
    garsideInf W = inf (bandGenerators n) (dualGarside n) W :=
  sSup_two_sided_eq_inf W

/-- The supremum is the supremum of the general theory of `Canon.Garside.Basic`, taken for the
band generators and the element `δ`. -/
theorem garsideSup_eq_sup (W : BraidGroup n) :
    garsideSup W = sup (bandGenerators n) (dualGarside n) W :=
  sInf_two_sided_eq_sup W

/-- On at least two strands every braid lies between two powers of `δ`. -/
theorem exists_bandLE (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ u v : ℤ, BandLE (dualGarside n ^ u) W ∧ BandLE W (dualGarside n ^ v) := by
  have h := dualSummitHyp n hn
  obtain ⟨u, hu⟩ := h.exists_zpow_le W
  obtain ⟨v, hv⟩ := h.exists_le_zpow W
  exact ⟨u, v, (dualGarside_zpow_bandLE_iff u W).2 hu, (bandLE_dualGarside_zpow_iff W v).2 hv⟩

/-- On at least two strands the infimum is attained: it is the greatest `u` with
`δ ^ u ≤ W`. -/
theorem isGreatest_garsideInf (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {u : ℤ | BandLE (dualGarside n ^ u) W} (garsideInf W) := by
  rw [garsideInf_eq_inf]
  exact dual_isGreatest_inf_two_sided hn W

/-- On at least two strands the supremum is attained: it is the least `v` with
`W ≤ δ ^ v`. -/
theorem isLeast_garsideSup (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {v : ℤ | BandLE W (dualGarside n ^ v)} (garsideSup W) := by
  rw [garsideSup_eq_sup]
  exact dual_isLeast_sup_two_sided hn W

/-- On at least two strands `δ ^ u ≤ W` exactly when `u` is at most the infimum of `W`. -/
theorem le_garsideInf_iff (hn : 2 ≤ n) (u : ℤ) (W : BraidGroup n) :
    u ≤ garsideInf W ↔ BandLE (dualGarside n ^ u) W := by
  rw [garsideInf_eq_inf, dualGarside_zpow_bandLE_iff]
  exact (dualSummitHyp n hn).le_inf_iff

/-- On at least two strands `W ≤ δ ^ v` exactly when the supremum of `W` is at most `v`. -/
theorem garsideSup_le_iff (hn : 2 ≤ n) (W : BraidGroup n) (v : ℤ) :
    garsideSup W ≤ v ↔ BandLE W (dualGarside n ^ v) := by
  rw [garsideSup_eq_sup, bandLE_dualGarside_zpow_iff]
  exact (dualSummitHyp n hn).sup_le_iff

/-- On at least two strands the infimum of a braid is at most its supremum. -/
theorem garsideInf_le_garsideSup (hn : 2 ≤ n) (W : BraidGroup n) :
    garsideInf W ≤ garsideSup W :=
  (dualGarside_zpow_bandLE_zpow_iff hn _ _).1
    (bandLE_trans ((le_garsideInf_iff hn _ W).1 le_rfl) ((garsideSup_le_iff hn W _).1 le_rfl))

/-- On at most one strand the braid group is trivial, and infimum and supremum are `0`. -/
theorem garsideInf_of_le_one (hn : n ≤ 1) (W : BraidGroup n) :
    garsideInf W = 0 ∧ garsideSup W = 0 := by
  have := subsingleton_of_le_one hn
  have hu : ∀ V W' : BraidGroup n, BandLE V W' := fun V W' =>
    ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  constructor
  · refine Int.csSup_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    have := hb (hu (dualGarside n ^ (b + 1)) W)
    omega
  · refine Int.csInf_of_not_bddBelow fun ⟨b, hb⟩ => ?_
    have := hb (hu W (dualGarside n ^ (b - 1)))
    omega

/-- The infimum and the supremum of `δ ^ k` are `k`. -/
theorem garsideInf_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    garsideInf (dualGarside n ^ k) = k ∧ garsideSup (dualGarside n ^ k) = k := by
  rw [garsideInf_eq_inf, garsideSup_eq_sup]
  exact ⟨dual_inf_dualGarside_zpow hn k, dual_sup_dualGarside_zpow hn k⟩

/-- The unit braid has infimum `0` and supremum `0`. -/
theorem garsideInf_one (hn : 2 ≤ n) :
    garsideInf (1 : BraidGroup n) = 0 ∧ garsideSup (1 : BraidGroup n) = 0 := by
  simpa using garsideInf_dualGarside_zpow hn 0

/-- On at least three strands a band generator has infimum `0` and supremum `1`. -/
theorem garsideInf_band (hn : 3 ≤ n) {t s : Fin n} (h : s < t) :
    garsideInf (band t s) = 0 ∧ garsideSup (band t s) = 1 := by
  rw [garsideInf_eq_inf, garsideSup_eq_sup]
  exact ⟨dual_inf_band hn h, dual_sup_band (by omega) h⟩

/-- On two strands the only band generator is `δ` itself, of infimum `1`. -/
theorem garsideInf_σ_two : garsideInf (σ 0 : BraidGroup 2) = 1 := by
  have e : dualGarside 2 = (σ 0 : BraidGroup 2) := by
    rw [dualGarside_eq_prod]
    simp [List.finRange]
  have := (garsideInf_dualGarside_zpow (n := 2) le_rfl 1).1
  rwa [zpow_one, e] at this

/-- On at least three strands the inverse of a band generator has infimum `-1` and supremum
`0`. -/
theorem garsideInf_band_inv (hn : 3 ≤ n) {t s : Fin n} (h : s < t) :
    garsideInf (band t s)⁻¹ = -1 ∧ garsideSup (band t s)⁻¹ = 0 := by
  have hyp := dualSummitHyp n (by omega)
  have h1 := hyp.sup_eq_neg_inf_inv (band t s)
  have h2 := hyp.sup_eq_neg_inf_inv (band t s)⁻¹
  rw [inv_inv] at h2
  rw [garsideInf_eq_inf, garsideSup_eq_sup]
  rw [dual_sup_band (by omega) h] at h1
  rw [dual_inf_band hn h] at h2
  constructor <;> omega

/-- On at least two strands a braid has nonnegative infimum exactly when it is a product of
band generators. -/
theorem zero_le_garsideInf_iff (hn : 2 ≤ n) (W : BraidGroup n) :
    0 ≤ garsideInf W ↔ W ∈ bandSubmonoid n := by
  rw [garsideInf_eq_inf]
  exact dual_zero_le_inf_iff hn

/-- The supremum of a braid is minus the infimum of its inverse. -/
theorem garsideSup_eq_neg_garsideInf_inv (hn : 2 ≤ n) (W : BraidGroup n) :
    garsideSup W = -garsideInf W⁻¹ := by
  rw [garsideInf_eq_inf, garsideSup_eq_sup]
  exact (dualSummitHyp n hn).sup_eq_neg_inf_inv W

/-- Multiplying a braid by `δ ^ k` raises its infimum and its supremum by `k`. -/
theorem garsideInf_dualGarside_zpow_mul (hn : 2 ≤ n) (k : ℤ) (W : BraidGroup n) :
    garsideInf (dualGarside n ^ k * W) = k + garsideInf W ∧
      garsideSup (dualGarside n ^ k * W) = k + garsideSup W := by
  have h := dualSummitHyp n hn
  simp only [garsideInf_eq_inf, garsideSup_eq_sup]
  exact ⟨h.inf_zpow_mul k W, h.sup_zpow_mul k W⟩

/-- The supremum is the infimum plus the canonical length. -/
theorem garsideSup_eq_garsideInf_add_canonicalLength (hn : 2 ≤ n) (W : BraidGroup n) :
    garsideSup W = garsideInf W + canonicalLength (bandGenerators n) (dualGarside n) W := by
  rw [garsideInf_eq_inf, garsideSup_eq_sup]
  exact dual_sup_eq_inf_add_canonicalLength hn W

/-- On three strands `δ` has infimum `1`. -/
theorem garsideInf_dualGarside_three : garsideInf (dualGarside 3) = 1 := by
  simpa using (garsideInf_dualGarside_zpow (n := 3) (by norm_num) 1).1

/-- On three strands `δ` has supremum `1`. -/
theorem garsideSup_dualGarside_three : garsideSup (dualGarside 3) = 1 := by
  simpa using (garsideInf_dualGarside_zpow (n := 3) (by norm_num) 1).2

/-- On three strands `σ 0 * σ 1` has infimum `0`. -/
theorem garsideInf_σ_zero_mul_σ_one : garsideInf ((σ 0 : BraidGroup 3) * σ 1) = 0 := by
  rw [garsideInf_eq_inf]
  exact (dualSummitHyp 3 (by norm_num)).inf_eq_of_isLeftCanonicalForm
    dual_isLeftCanonicalForm_σ_zero_mul_σ_one

/-- On three strands `σ 0 * σ 1` has supremum `2`. -/
theorem garsideSup_σ_zero_mul_σ_one : garsideSup ((σ 0 : BraidGroup 3) * σ 1) = 2 := by
  rw [garsideSup_eq_sup]
  exact (dualSummitHyp 3 (by norm_num)).sup_eq_of_isLeftCanonicalForm
    dual_isLeftCanonicalForm_σ_zero_mul_σ_one

/-- Infimum and supremum are not invariants of the conjugacy class: on three strands
`σ 0 * σ 1` is conjugate to `δ`, of other infimum and other supremum. -/
theorem garsideInf_ne_of_isConj :
    IsConj ((σ 0 : BraidGroup 3) * σ 1) (dualGarside 3) ∧
      garsideInf ((σ 0 : BraidGroup 3) * σ 1) ≠ garsideInf (dualGarside 3) ∧
      garsideSup ((σ 0 : BraidGroup 3) * σ 1) ≠ garsideSup (dualGarside 3) := by
  refine ⟨isConj_σ_zero_mul_σ_one_dualGarside, ?_, ?_⟩
  · rw [garsideInf_σ_zero_mul_σ_one, garsideInf_dualGarside_three]
    norm_num
  · rw [garsideSup_σ_zero_mul_σ_one, garsideSup_dualGarside_three]
    norm_num

/-! ### Intervals -/

/-- A braid lies in `[u, v]` exactly when `δ ^ u` divides it on the left and it divides
`δ ^ v` on the left, the quotients being products of band generators. -/
theorem mem_garsideInterval_iff (u v : ℤ) (W : BraidGroup n) :
    W ∈ garsideInterval n u v ↔ (dualGarside n ^ u)⁻¹ * W ∈ bandSubmonoid n ∧
      W⁻¹ * dualGarside n ^ v ∈ bandSubmonoid n :=
  and_congr (dualGarside_zpow_bandLE_iff u W) (bandLE_dualGarside_zpow_iff W v)

/-- On at least two strands a braid lies in `[u, v]` exactly when its infimum is at least `u`
and its supremum at most `v`. -/
theorem mem_garsideInterval_iff_le (hn : 2 ≤ n) (u v : ℤ) (W : BraidGroup n) :
    W ∈ garsideInterval n u v ↔ u ≤ garsideInf W ∧ garsideSup W ≤ v :=
  and_congr (le_garsideInf_iff hn u W).symm (garsideSup_le_iff hn W v).symm

/-- The interval `[0, 1]` is the set of canonical factors: the simple elements for the band
generators and `δ`. -/
theorem garsideInterval_zero_one (n : ℕ) :
    garsideInterval n 0 1 = simples (bandGenerators n) (dualGarside n) := by
  ext W
  rw [mem_garsideInterval_iff]
  simp only [zpow_zero, inv_one, one_mul, zpow_one]
  rfl

/-- On three strands the interval `[0, 1]` consists of `1`, the three band generators and
`δ`. -/
theorem garsideInterval_three_zero_one :
    garsideInterval 3 0 1 = {1, (σ 0 : BraidGroup 3), σ 1, band (2 : Fin 3) 0, dualGarside 3} := by
  rw [garsideInterval_zero_one, dual_simples_three]

/-- On three strands the interval `[0, 1]` has five elements. -/
theorem ncard_garsideInterval_three_zero_one : (garsideInterval 3 0 1).ncard = 5 := by
  rw [garsideInterval_zero_one, dual_ncard_simples_three]

/-- Every band generator lies in `[0, 1]`. -/
theorem band_mem_garsideInterval {t s : Fin n} (h : s < t) : band t s ∈ garsideInterval n 0 1 := by
  rw [garsideInterval_zero_one]
  exact dual_band_mem_simples h

/-- On three strands `σ 0 * σ 1` lies in `[0, 2]` and not in `[0, 1]`. -/
theorem σ_zero_mul_σ_one_mem_garsideInterval :
    (σ 0 : BraidGroup 3) * σ 1 ∈ garsideInterval 3 0 2 ∧
      (σ 0 : BraidGroup 3) * σ 1 ∉ garsideInterval 3 0 1 := by
  simp only [mem_garsideInterval_iff_le (n := 3) (by norm_num), garsideInf_σ_zero_mul_σ_one,
    garsideSup_σ_zero_mul_σ_one]
  norm_num

/-- On at least two strands the interval `[u, v]` is empty when `v < u`. -/
theorem garsideInterval_eq_empty (hn : 2 ≤ n) {u v : ℤ} (h : v < u) :
    garsideInterval n u v = ∅ := by
  ext W
  simp only [mem_garsideInterval_iff_le hn, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hu
  have := garsideInf_le_garsideSup hn W
  omega

/-- The interval `[u, u]` is the single braid `δ ^ u`. -/
theorem garsideInterval_self (n : ℕ) (u : ℤ) :
    garsideInterval n u u = {dualGarside n ^ u} := by
  ext W
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (bandLE_antisymm h₁ h₂).symm
  · rintro rfl
    exact ⟨bandLE_refl _, bandLE_refl _⟩

/-- On at least two strands a power `δ ^ k` lies in `[u, v]` exactly when `u ≤ k ≤ v`. -/
theorem dualGarside_zpow_mem_garsideInterval_iff (hn : 2 ≤ n) (u v k : ℤ) :
    dualGarside n ^ k ∈ garsideInterval n u v ↔ u ≤ k ∧ k ≤ v :=
  and_congr (dualGarside_zpow_bandLE_zpow_iff hn u k) (dualGarside_zpow_bandLE_zpow_iff hn k v)

/-- On at least two strands every interval is finite. -/
theorem garsideInterval_finite (hn : 2 ≤ n) (u v : ℤ) : (garsideInterval n u v).Finite := by
  refine ((dualSummitHyp n hn).finite_between u v).subset fun W hW => ?_
  exact (mem_garsideInterval_iff u v W).1 hW

/-- On at least two strands every braid lies in some interval. -/
theorem exists_mem_garsideInterval (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ u v : ℤ, W ∈ garsideInterval n u v :=
  exists_bandLE hn W

/-- On at least two strands the interval grows when `u` decreases and `v` increases. -/
theorem garsideInterval_subset (hn : 2 ≤ n) {u u' v v' : ℤ} (hu : u' ≤ u) (hv : v ≤ v') :
    garsideInterval n u v ⊆ garsideInterval n u' v' := fun _ hW =>
  ⟨bandLE_trans ((dualGarside_zpow_bandLE_zpow_iff hn u' u).2 hu) hW.1,
    bandLE_trans hW.2 ((dualGarside_zpow_bandLE_zpow_iff hn v v').2 hv)⟩

/-- Inversion carries `[u, v]` to `[-v, -u]`. -/
theorem inv_mem_garsideInterval_iff (u v : ℤ) (W : BraidGroup n) :
    W⁻¹ ∈ garsideInterval n (-v) (-u) ↔ W ∈ garsideInterval n u v := by
  have h₁ := bandLE_inv_iff W (dualGarside n ^ v)
  have h₂ := bandLE_inv_iff (dualGarside n ^ u) W
  rw [← zpow_neg] at h₁ h₂
  exact ⟨fun h => ⟨h₂.1 h.2, h₁.1 h.1⟩, fun h => ⟨h₁.2 h.2, h₂.2 h.1⟩⟩

/-- Multiplication by `δ ^ k` carries `[u, v]` to `[k + u, k + v]`. -/
theorem dualGarside_zpow_mul_mem_garsideInterval_iff (k u v : ℤ) (W : BraidGroup n) :
    dualGarside n ^ k * W ∈ garsideInterval n (k + u) (k + v) ↔ W ∈ garsideInterval n u v := by
  simp only [mem_garsideInterval_iff]
  have e₁ : (dualGarside n ^ (k + u))⁻¹ * (dualGarside n ^ k * W) =
      (dualGarside n ^ u)⁻¹ * W := by
    rw [zpow_add]
    group
  have e₂ : (dualGarside n ^ k * W)⁻¹ * dualGarside n ^ (k + v) = W⁻¹ * dualGarside n ^ v := by
    rw [zpow_add]
    group
  rw [e₁, e₂]

/-- The product of a braid of `[u, v]` and a braid of `[u', v']` lies in `[u + u', v + v']`. -/
theorem mul_mem_garsideInterval {u v u' v' : ℤ} {W W' : BraidGroup n}
    (hW : W ∈ garsideInterval n u v) (hW' : W' ∈ garsideInterval n u' v') :
    W * W' ∈ garsideInterval n (u + u') (v + v') := by
  rw [mem_garsideInterval_iff] at hW hW' ⊢
  constructor
  · have h := mul_mem (dualGarside_zpow_conj_mem (-u') hW.1) hW'.1
    have e : (dualGarside n ^ (u + u'))⁻¹ * (W * W') =
        dualGarside n ^ (-u') * ((dualGarside n ^ u)⁻¹ * W) * (dualGarside n ^ (-u'))⁻¹ *
          ((dualGarside n ^ u')⁻¹ * W') := by
      rw [zpow_add, zpow_neg]
      group
    rw [e]
    exact h
  · have h := mul_mem hW'.2 (dualGarside_zpow_conj_mem (-v') hW.2)
    have e : (W * W')⁻¹ * dualGarside n ^ (v + v') =
        W'⁻¹ * dualGarside n ^ v' *
          (dualGarside n ^ (-v') * (W⁻¹ * dualGarside n ^ v) * (dualGarside n ^ (-v'))⁻¹) := by
      rw [zpow_add, zpow_neg]
      group
    rw [e]
    exact h

/-- On at least two strands the products of band generators are the braids of the intervals
`[0, v]`. -/
theorem mem_bandSubmonoid_iff_exists (hn : 2 ≤ n) (W : BraidGroup n) :
    W ∈ bandSubmonoid n ↔ ∃ v : ℤ, W ∈ garsideInterval n 0 v := by
  constructor
  · intro h
    exact ⟨garsideSup W, (mem_garsideInterval_iff_le hn 0 _ W).2
      ⟨(zero_le_garsideInf_iff hn W).2 h, le_rfl⟩⟩
  · rintro ⟨v, hv⟩
    exact (zero_le_garsideInf_iff hn W).1 ((mem_garsideInterval_iff_le hn 0 v W).1 hv).1

/-- On at most one strand the braid group is trivial and every interval is the whole group. -/
theorem garsideInterval_of_le_one (hn : n ≤ 1) (u v : ℤ) :
    garsideInterval n u v = Set.univ := by
  have := subsingleton_of_le_one hn
  refine Set.eq_univ_of_forall fun W => ?_
  exact ⟨⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩,
    ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩⟩

end Braid.BandOrderSanity
