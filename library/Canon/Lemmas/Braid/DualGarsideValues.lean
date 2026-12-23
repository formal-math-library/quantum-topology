import Canon.Lemmas.Braid.DualThree
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Garside.Graded

/-!
# The dual Garside structure: values

For the braid group with the band generators of Birman, Ko and Lee and the element `δ`, this
file computes the notions of `Canon.Garside.Basic` on the simplest braids, and sets them against
the values for the Artin generators and the Garside element on three strands.

* Canonical factors: `1`, `δ`, the band generators and in particular the Artin generators are
  canonical factors; on three strands there are exactly five of them
  (`Braid.dual_simples_three`, `Braid.dual_ncard_simples_three`), and the band generator of
  the strands `2` and `0` is one although it is not a positive braid in the Artin generators.
* Word length: the positive word length of a positive band braid is its exponent sum.
* Infimum, supremum and canonical length of `δ ^ k` and of a band generator; the infimum and
  the supremum in the form of the sources.
* Super summit sets: that of `δ ^ k` is `{δ ^ k}`; that of an Artin generator is the set of all
  band generators (`Braid.dual_superSummitSet_σ`).
* Left-weighted pairs and left-canonical forms; on three strands the braid `σ 0 * σ 1` has two
  factors for the band generators, one factor and supremum `1` for the Artin generators.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-! ### Exponent sums -/

/-- The exponent sum of an integral power of `δ`. -/
theorem toAdd_exponentSum_dualGarside_zpow (n : ℕ) (k : ℤ) :
    Multiplicative.toAdd (exponentSum n (dualGarside n ^ k)) = k * ((n - 1 : ℕ) : ℤ) := by
  rw [map_zpow, toAdd_zpow, smul_eq_mul, DualGarside.toAdd_exponentSum_dualGarside]

/-- A braid of negative exponent sum is not a positive band braid. -/
theorem notMem_bandSubmonoid_of_exponentSum_neg {x : BraidGroup n}
    (hx : Multiplicative.toAdd (exponentSum n x) < 0) : x ∉ bandSubmonoid n :=
  fun h => absurd (DualGarside.toAdd_exponentSum_nonneg h) (not_le.2 hx)

/-- A positive band braid of exponent sum one is a band generator. -/
theorem mem_bandGenerators_of_exponentSum_eq_one {x : BraidGroup n} (hx : x ∈ bandSubmonoid n)
    (h : Multiplicative.toAdd (exponentSum n x) = 1) : x ∈ bandGenerators n := by
  refine Garside.Graded.mem_of_toAdd_map_eq_one (d := exponentSum n) ?_ hx h
  rintro _ ⟨t, s, hst, rfl⟩
  exact DualGarside.exponentSum_band hst

/-! ### Simple elements -/

/-- The identity braid is a canonical factor. -/
theorem dual_one_mem_simples (n : ℕ) :
    (1 : BraidGroup n) ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  ⟨Submonoid.one_mem _, by rw [inv_one, one_mul]; exact dualGarside_mem_bandSubmonoid n⟩

/-- The element `δ` is a canonical factor. -/
theorem dual_dualGarside_mem_simples (n : ℕ) :
    dualGarside n ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  ⟨dualGarside_mem_bandSubmonoid n, by rw [inv_mul_cancel]; exact Submonoid.one_mem _⟩

/-- Every band generator is a canonical factor. -/
theorem dual_band_mem_simples {t s : Fin n} (h : s < t) :
    band t s ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  ⟨Submonoid.subset_closure ⟨t, s, h, rfl⟩, DualGarside.band_inv_mul_dualGarside_mem h⟩

/-- Every Artin generator is a canonical factor. -/
theorem dual_σ_mem_simples (i : Fin (n - 1)) :
    σ i ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  obtain ⟨t, s, h, e⟩ := σ_mem_bandGenerators i
  rw [e]
  exact dual_band_mem_simples h

/-- The band generators on three strands are `σ 0`, `σ 1` and the band generator of the strands
`2` and `0`. -/
theorem bandGenerators_three_eq :
    bandGenerators 3 = {(σ 0 : BraidGroup 3), σ 1, band (2 : Fin 3) 0} := by
  have h0 : band (1 : Fin 3) 0 = (σ 0 : BraidGroup 3) := band_succ (n := 3) (0 : Fin (3 - 1))
  have h1 : band (2 : Fin 3) 1 = (σ 1 : BraidGroup 3) := band_succ (n := 3) (1 : Fin (3 - 1))
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, s, hst, rfl⟩
    fin_cases t <;> fin_cases s <;> first | exact absurd hst (by decide) | skip
    · exact Or.inl h0
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h1)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by decide, h0.symm⟩
    · exact ⟨2, 1, by decide, h1.symm⟩
    · exact ⟨2, 0, by decide, rfl⟩

/-- **The canonical factors on three strands** are the five braids `1`, `σ 0`, `σ 1`, the band
generator of the strands `2` and `0`, and `δ`. -/
theorem dual_simples_three :
    Garside.simples (bandGenerators 3) (dualGarside 3) =
      {1, (σ 0 : BraidGroup 3), σ 1, band (2 : Fin 3) 0, dualGarside 3} := by
  ext A
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA, hA'⟩
    have h0 := DualGarside.toAdd_exponentSum_nonneg hA
    have h1 := DualGarside.toAdd_exponentSum_nonneg hA'
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv,
      DualThree.toAdd_exponentSum_dualGarside_three] at h1
    have hcases : Multiplicative.toAdd (exponentSum 3 A) = 0 ∨
        Multiplicative.toAdd (exponentSum 3 A) = 1 ∨
        Multiplicative.toAdd (exponentSum 3 A) = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (DualGarside.eq_one_of_exponentSum_eq_zero hA h)
    · have h2 := mem_bandGenerators_of_exponentSum_eq_one hA h
      rw [bandGenerators_three_eq] at h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      tauto
    · have h2 : A⁻¹ * dualGarside 3 = 1 := by
        apply DualGarside.eq_one_of_exponentSum_eq_zero hA'
        rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv,
          DualThree.toAdd_exponentSum_dualGarside_three, h]
        norm_num
      exact Or.inr (Or.inr (Or.inr (Or.inr (inv_mul_eq_one.1 h2))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact dual_one_mem_simples 3
    · exact dual_σ_mem_simples (n := 3) 0
    · exact dual_σ_mem_simples (n := 3) 1
    · exact dual_band_mem_simples (by decide)
    · exact dual_dualGarside_mem_simples 3

/-- On three strands the band generator of the strands `2` and `0` is neither `σ 0` nor
`σ 1`. -/
theorem band_two_zero_ne_σ :
    band (2 : Fin 3) 0 ≠ (σ 0 : BraidGroup 3) ∧ band (2 : Fin 3) 0 ≠ (σ 1 : BraidGroup 3) := by
  rw [DualThree.band_two_zero]
  constructor
  · intro h
    apply DualThree.σ_zero_mul_σ_one_ne
    calc (σ 0 : BraidGroup 3) * σ 1 = σ 1 * σ 0 * (σ 1)⁻¹ * σ 1 := by rw [h]
      _ = σ 1 * σ 0 := by group
  · intro h
    apply DualThree.σ_zero_ne_σ_one
    calc (σ 0 : BraidGroup 3) = (σ 1)⁻¹ * (σ 1 * σ 0 * (σ 1)⁻¹) * σ 1 := by group
      _ = σ 1 := by rw [h]; group

/-- There are five canonical factors on three strands, against six simple elements for the
Artin generators and the Garside element. -/
theorem dual_ncard_simples_three :
    (Garside.simples (bandGenerators 3) (dualGarside 3)).ncard = 5 := by
  have e0 : Multiplicative.toAdd (exponentSum 3 (σ 0 : BraidGroup 3)) = 1 :=
    toAdd_exponentSum_σ (n := 3) 0
  have e1 : Multiplicative.toAdd (exponentSum 3 (σ 1 : BraidGroup 3)) = 1 :=
    toAdd_exponentSum_σ (n := 3) 1
  have e2 : Multiplicative.toAdd (exponentSum 3 (band (2 : Fin 3) 0)) = 1 :=
    DualGarside.toAdd_exponentSum_band (by decide)
  have e3 := DualThree.toAdd_exponentSum_dualGarside_three
  have ez : Multiplicative.toAdd (exponentSum 3 (1 : BraidGroup 3)) = 0 := by simp
  have h4 : band (2 : Fin 3) 0 ∉ ({dualGarside 3} : Set (BraidGroup 3)) := by
    rw [Set.mem_singleton_iff]
    intro h
    rw [h, e3] at e2
    norm_num at e2
  have h3 : (σ 1 : BraidGroup 3) ∉ ({band (2 : Fin 3) 0, dualGarside 3} : Set (BraidGroup 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => band_two_zero_ne_σ.2 h.symm, fun h => ?_⟩
    rw [h, e3] at e1
    norm_num at e1
  have h2 : (σ 0 : BraidGroup 3) ∉
      ({σ 1, band (2 : Fin 3) 0, dualGarside 3} : Set (BraidGroup 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨DualThree.σ_zero_ne_σ_one, fun h => band_two_zero_ne_σ.1 h.symm, fun h => ?_⟩
    rw [h, e3] at e0
    norm_num at e0
  have h1 : (1 : BraidGroup 3) ∉
      ({σ 0, σ 1, band (2 : Fin 3) 0, dualGarside 3} : Set (BraidGroup 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [← h, ez] at e0
      norm_num at e0
    · rw [← h, ez] at e1
      norm_num at e1
    · rw [← h, ez] at e2
      norm_num at e2
    · rw [← h, ez] at e3
      norm_num at e3
  rw [dual_simples_three, Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_insert_of_notMem h4, Set.ncard_singleton]

/-- On three strands the band generator of the strands `2` and `0` is not a positive braid in
the Artin generators. -/
theorem band_two_zero_notMem_positiveSubmonoid :
    band (2 : Fin 3) 0 ∉ positiveSubmonoid 3 := by
  intro h
  have h1 : Multiplicative.toAdd (exponentSum 3 (band (2 : Fin 3) 0)) = 1 :=
    DualGarside.toAdd_exponentSum_band (by decide)
  obtain ⟨j, hj⟩ := mem_range_σ_of_exponentSum_eq_one h h1
  fin_cases j
  · exact band_two_zero_ne_σ.1 hj.symm
  · exact band_two_zero_ne_σ.2 hj.symm

/-- On three strands the band generator of the strands `2` and `0`, a canonical factor for the
band generators and `δ`, is not a simple element for the Artin generators and the Garside
element. -/
theorem band_two_zero_notMem_simples :
    band (2 : Fin 3) 0 ∉ Garside.simples (Set.range (σ (n := 3))) (garside 3) :=
  fun h => band_two_zero_notMem_positiveSubmonoid h.1

/-! ### The word length -/

/-- The positive word length of a positive band braid is its exponent sum. -/
theorem dual_natCast_positiveLength_of_mem {x : BraidGroup n} (hx : x ∈ bandSubmonoid n) :
    (Garside.positiveLength (bandGenerators n) x : ℤ) =
      Multiplicative.toAdd (exponentSum n x) := by
  have hd : ∀ s ∈ bandGenerators n, exponentSum n s = Multiplicative.ofAdd 1 := by
    rintro _ ⟨t, s, hst, rfl⟩
    exact DualGarside.exponentSum_band hst
  unfold Garside.positiveLength
  rw [Garside.Graded.sInf_length_eq hd hx,
    Int.toNat_of_nonneg (DualGarside.toAdd_exponentSum_nonneg hx)]

/-- The positive word length of a band generator is `1`. -/
theorem dual_positiveLength_band {t s : Fin n} (h : s < t) :
    Garside.positiveLength (bandGenerators n) (band t s) = 1 := by
  have h1 := dual_natCast_positiveLength_of_mem (Submonoid.subset_closure ⟨t, s, h, rfl⟩)
  rw [DualGarside.toAdd_exponentSum_band h] at h1
  exact_mod_cast h1

/-- The positive word length of an Artin generator in the band generators is `1`. -/
theorem dual_positiveLength_σ (i : Fin (n - 1)) :
    Garside.positiveLength (bandGenerators n) (σ i) = 1 := by
  obtain ⟨t, s, h, e⟩ := σ_mem_bandGenerators i
  rw [e]
  exact dual_positiveLength_band h

/-- The positive word length of `δ` on `n` strands in the band generators is `n - 1`. -/
theorem dual_positiveLength_dualGarside (n : ℕ) :
    Garside.positiveLength (bandGenerators n) (dualGarside n) = n - 1 := by
  have h := dual_natCast_positiveLength_of_mem (dualGarside_mem_bandSubmonoid n)
  rw [DualGarside.toAdd_exponentSum_dualGarside] at h
  exact_mod_cast h

/-! ### Infimum and supremum -/

/-- The infimum in the form of the source: the greatest `r` with `W = δ ^ r * Z` for a positive
band braid `Z`. -/
theorem dual_isGreatest_inf (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {r : ℤ | ∃ Z ∈ bandSubmonoid n, W = dualGarside n ^ r * Z}
      (Garside.inf (bandGenerators n) (dualGarside n) W) := by
  have h := dualSummitHyp n hn
  refine ⟨⟨_, h.inf_mem W, by rw [mul_inv_cancel_left]⟩, ?_⟩
  rintro r ⟨Z, hZ, rfl⟩
  rw [h.le_inf_iff, inv_mul_cancel_left]
  exact hZ

/-- The supremum in its order form: the least `s` with `δ ^ s = W * Z` for a positive band braid
`Z`. -/
theorem dual_isLeast_sup (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {s : ℤ | ∃ Z ∈ bandSubmonoid n, dualGarside n ^ s = W * Z}
      (Garside.sup (bandGenerators n) (dualGarside n) W) := by
  have h := dualSummitHyp n hn
  refine ⟨⟨_, h.sup_mem W, by rw [mul_inv_cancel_left]⟩, ?_⟩
  rintro s ⟨Z, hZ, hs⟩
  rw [h.sup_le_iff, hs, inv_mul_cancel_left]
  exact hZ

/-- The infimum of a braid is `r` when `δ ^ r` is a prefix of it and `δ ^ (r + 1)` is not. -/
theorem dual_inf_eq_of_mem_of_notMem (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    (h1 : (dualGarside n ^ r)⁻¹ * W ∈ bandSubmonoid n)
    (h2 : (dualGarside n ^ (r + 1))⁻¹ * W ∉ bandSubmonoid n) :
    Garside.inf (bandGenerators n) (dualGarside n) W = r := by
  have h := dualSummitHyp n hn
  have h3 : r ≤ Garside.inf (bandGenerators n) (dualGarside n) W := h.le_inf_iff.2 h1
  have h4 : ¬ r + 1 ≤ Garside.inf (bandGenerators n) (dualGarside n) W :=
    fun h5 => h2 (h.le_inf_iff.1 h5)
  omega

/-- The supremum of a braid is `s` when it is a prefix of `δ ^ s` and not of `δ ^ (s - 1)`. -/
theorem dual_sup_eq_of_mem_of_notMem (hn : 2 ≤ n) {W : BraidGroup n} {s : ℤ}
    (h1 : W⁻¹ * dualGarside n ^ s ∈ bandSubmonoid n)
    (h2 : W⁻¹ * dualGarside n ^ (s - 1) ∉ bandSubmonoid n) :
    Garside.sup (bandGenerators n) (dualGarside n) W = s := by
  have h := dualSummitHyp n hn
  have h3 : Garside.sup (bandGenerators n) (dualGarside n) W ≤ s := h.sup_le_iff.2 h1
  have h4 : ¬ Garside.sup (bandGenerators n) (dualGarside n) W ≤ s - 1 :=
    fun h5 => h2 (h.sup_le_iff.1 h5)
  omega

/-- A braid is a positive band braid exactly when its infimum is not negative. -/
theorem dual_zero_le_inf_iff (hn : 2 ≤ n) {W : BraidGroup n} :
    0 ≤ Garside.inf (bandGenerators n) (dualGarside n) W ↔ W ∈ bandSubmonoid n := by
  rw [(dualSummitHyp n hn).le_inf_iff, zpow_zero, inv_one, one_mul]
  rfl

/-- The infimum of `δ ^ k` is `k`. -/
theorem dual_inf_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.inf (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = k := by
  refine dual_inf_eq_of_mem_of_notMem hn (by rw [inv_mul_cancel]; exact Submonoid.one_mem _) ?_
  apply notMem_bandSubmonoid_of_exponentSum_neg
  rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_dualGarside_zpow,
    toAdd_exponentSum_dualGarside_zpow]
  have h1 : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  linarith

/-- The supremum of `δ ^ k` is `k`. -/
theorem dual_sup_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.sup (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = k := by
  refine dual_sup_eq_of_mem_of_notMem hn (by rw [inv_mul_cancel]; exact Submonoid.one_mem _) ?_
  apply notMem_bandSubmonoid_of_exponentSum_neg
  rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_dualGarside_zpow,
    toAdd_exponentSum_dualGarside_zpow]
  have h1 : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  linarith

/-- On at least three strands the infimum of a band generator is `0`. -/
theorem dual_inf_band (hn : 3 ≤ n) {t s : Fin n} (h : s < t) :
    Garside.inf (bandGenerators n) (dualGarside n) (band t s) = 0 := by
  refine dual_inf_eq_of_mem_of_notMem (by omega) ?_ ?_
  · rw [zpow_zero, inv_one, one_mul]
    exact Submonoid.subset_closure ⟨t, s, h, rfl⟩
  · apply notMem_bandSubmonoid_of_exponentSum_neg
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_dualGarside_zpow,
      DualGarside.toAdd_exponentSum_band h]
    have h1 : (2 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    linarith

/-- The supremum of a band generator is `1`. -/
theorem dual_sup_band (hn : 2 ≤ n) {t s : Fin n} (h : s < t) :
    Garside.sup (bandGenerators n) (dualGarside n) (band t s) = 1 := by
  refine dual_sup_eq_of_mem_of_notMem hn ?_ ?_
  · rw [zpow_one]
    exact DualGarside.band_inv_mul_dualGarside_mem h
  · rw [sub_self, zpow_zero, mul_one]
    apply notMem_bandSubmonoid_of_exponentSum_neg
    rw [toAdd_exponentSum_inv, DualGarside.toAdd_exponentSum_band h]
    norm_num

/-- On at least three strands the infimum of an Artin generator for the band generators and `δ`
is `0`. -/
theorem dual_inf_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.inf (bandGenerators n) (dualGarside n) (σ i) = 0 := by
  obtain ⟨t, s, h, e⟩ := σ_mem_bandGenerators i
  rw [e]
  exact dual_inf_band hn h

/-- The supremum is the infimum plus the canonical length. -/
theorem dual_sup_eq_inf_add_canonicalLength (hn : 2 ≤ n) (W : BraidGroup n) :
    Garside.sup (bandGenerators n) (dualGarside n) W =
      Garside.inf (bandGenerators n) (dualGarside n) W +
        Garside.canonicalLength (bandGenerators n) (dualGarside n) W := by
  have h := (dualSummitHyp n hn).canonicalLength_eq W
  omega

/-! ### Canonical length -/

/-- The canonical length of `δ ^ k` is `0`. -/
theorem dual_canonicalLength_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.canonicalLength (bandGenerators n) (dualGarside n) (dualGarside n ^ k) = 0 := by
  have h := (dualSummitHyp n hn).canonicalLength_eq (dualGarside n ^ k)
  rw [dual_inf_dualGarside_zpow hn, dual_sup_dualGarside_zpow hn, sub_self] at h
  exact_mod_cast h

/-- On at least three strands the canonical length of a band generator is `1`. -/
theorem dual_canonicalLength_band (hn : 3 ≤ n) {t s : Fin n} (h : s < t) :
    Garside.canonicalLength (bandGenerators n) (dualGarside n) (band t s) = 1 := by
  have h' := (dualSummitHyp n (by omega)).canonicalLength_eq (band t s)
  rw [dual_inf_band hn h, dual_sup_band (by omega) h, sub_zero] at h'
  exact_mod_cast h'

/-! ### Super summit sets -/

/-- The super summit set of `δ ^ k` consists of `δ ^ k` alone. -/
theorem dual_superSummitSet_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    Garside.superSummitSet (bandGenerators n) (dualGarside n) (dualGarside n ^ k) =
      {dualGarside n ^ k} := by
  have h := dualSummitHyp n hn
  have hδ : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hconj : ∀ V : BraidGroup n, IsConj (dualGarside n ^ k) V →
      Multiplicative.toAdd (exponentSum n V) = k * ((n - 1 : ℕ) : ℤ) := by
    intro V hV
    rw [← toAdd_exponentSum_dualGarside_zpow]
    exact h.len_eq_of_isConj hV
  ext V
  constructor
  · rintro ⟨hV, hinf, -⟩
    have h1 := hinf (dualGarside n ^ k) (IsConj.refl _)
    rw [dual_inf_dualGarside_zpow hn, h.le_inf_iff] at h1
    have h2 : Multiplicative.toAdd (exponentSum n ((dualGarside n ^ k)⁻¹ * V)) = 0 := by
      rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, hconj V hV,
        toAdd_exponentSum_dualGarside_zpow]
      ring
    have h3 := DualGarside.eq_one_of_exponentSum_eq_zero h1 h2
    exact Set.mem_singleton_iff.2 (inv_mul_eq_one.1 h3).symm
  · intro hV
    rw [Set.mem_singleton_iff.1 hV]
    refine ⟨IsConj.refl _, fun V' hV' => ?_, fun V' hV' => ?_⟩
    · rw [dual_inf_dualGarside_zpow hn]
      have h1 := DualGarside.toAdd_exponentSum_nonneg (h.inf_mem V')
      rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, hconj V' hV',
        toAdd_exponentSum_dualGarside_zpow] at h1
      by_contra hlt
      nlinarith
    · rw [dual_sup_dualGarside_zpow hn]
      have h1 := DualGarside.toAdd_exponentSum_nonneg (h.sup_mem V')
      rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, hconj V' hV',
        toAdd_exponentSum_dualGarside_zpow] at h1
      by_contra hlt
      nlinarith

/-- On at least three strands a band generator lies in its own super summit set. -/
theorem dual_band_mem_superSummitSet (hn : 3 ≤ n) {t s : Fin n} (hst : s < t) :
    band t s ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) (band t s) := by
  have h := dualSummitHyp n (by omega)
  have hδ : (2 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have hconj : ∀ V : BraidGroup n, IsConj (band t s) V →
      Multiplicative.toAdd (exponentSum n V) = 1 := by
    intro V hV
    rw [← DualGarside.toAdd_exponentSum_band hst]
    exact h.len_eq_of_isConj hV
  refine ⟨IsConj.refl _, fun V' hV' => ?_, fun V' hV' => ?_⟩
  · rw [dual_inf_band hn hst]
    have h1 := DualGarside.toAdd_exponentSum_nonneg (h.inf_mem V')
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, hconj V' hV',
      toAdd_exponentSum_dualGarside_zpow] at h1
    by_contra hlt
    nlinarith
  · rw [dual_sup_band (by omega) hst]
    have h1 := DualGarside.toAdd_exponentSum_nonneg (h.sup_mem V')
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, hconj V' hV',
      toAdd_exponentSum_dualGarside_zpow] at h1
    by_contra hlt
    nlinarith

/-- **The super summit set of an Artin generator** for the band generators and `δ`, on at least
three strands, is the set of all band generators. -/
theorem dual_superSummitSet_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    Garside.superSummitSet (bandGenerators n) (dualGarside n) (σ i) = bandGenerators n := by
  have h := dualSummitHyp n (by omega)
  ext V
  constructor
  · rintro ⟨hV, hinf, -⟩
    have h1 := hinf (σ i) (IsConj.refl _)
    rw [dual_inf_σ hn, dual_zero_le_inf_iff (by omega)] at h1
    refine mem_bandGenerators_of_exponentSum_eq_one h1 ?_
    rw [← toAdd_exponentSum_σ i]
    exact h.len_eq_of_isConj hV
  · rintro ⟨t, s, hst, rfl⟩
    rw [← Garside.superSummitSet_eq_of_isConj _ _ (isConj_σ_band i hst.ne')]
    exact dual_band_mem_superSummitSet hn hst

/-! ### Left-weighted pairs and left-canonical forms -/

/-- On three strands the pair `(σ 0, σ 1)` is left-weighted for the band generators and `δ`;
for the Artin generators and the Garside element it is not. -/
theorem dual_isLeftWeighted_σ_zero_σ_one :
    Garside.IsLeftWeighted (bandGenerators 3) (dualGarside 3) (σ 0 : BraidGroup 3) (σ 1) := by
  refine DualThree.isLeftWeighted_of_ne (σ_mem_bandGenerators (n := 3) 0)
    (σ_mem_bandGenerators (n := 3) 1) ?_
  rw [DualThree.dualGarside_three]
  exact DualThree.σ_zero_mul_σ_one_ne

/-- On three strands the pair `(σ 1, σ 0)` is not left-weighted for the band generators and
`δ`: its product is `δ`, a longer first factor. -/
theorem dual_not_isLeftWeighted_σ_one_σ_zero :
    ¬ Garside.IsLeftWeighted (bandGenerators 3) (dualGarside 3) (σ 1 : BraidGroup 3) (σ 0) := by
  intro h
  have h1 := ((dualSummitHyp 3 (by norm_num)).isLeftWeighted_iff_forall_positiveLength_le
    h.1 h.2.1).1 h (dualGarside 3) 1 (dual_dualGarside_mem_simples 3) (dual_one_mem_simples 3)
    (by rw [mul_one, DualThree.dualGarside_three])
  rw [dual_positiveLength_dualGarside, dual_positiveLength_σ (n := 3) 1] at h1
  omega

/-- On three strands the braid `σ 0 * σ 1` has the left-canonical form with the two factors
`σ 0` and `σ 1` for the band generators and `δ`. -/
theorem dual_isLeftCanonicalForm_σ_zero_mul_σ_one :
    Garside.IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3)
      ((σ 0 : BraidGroup 3) * σ 1) 0 [σ 0, σ 1] := by
  have h := DualThree.isLeftCanonicalForm_of_chain 0 (l := [(σ 0 : BraidGroup 3), σ 1])
    (by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact σ_mem_bandGenerators (n := 3) 0
      · rw [List.mem_singleton.1 hx]
        exact σ_mem_bandGenerators (n := 3) 1)
    (List.isChain_cons_cons.2 ⟨by
      rw [DualThree.dualGarside_three]
      exact DualThree.σ_zero_mul_σ_one_ne, List.isChain_singleton _⟩)
  simpa using h

/-- On three strands the canonical length of `σ 0 * σ 1` for the band generators and `δ` is
`2`. -/
theorem dual_canonicalLength_σ_zero_mul_σ_one :
    Garside.canonicalLength (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) =
      2 :=
  (dualSummitHyp 3 (by norm_num)).canonicalLength_eq_of_isLeftCanonicalForm
    dual_isLeftCanonicalForm_σ_zero_mul_σ_one

/-- On three strands the supremum of `σ 0 * σ 1` for the Artin generators and the Garside
element is `1`: the braid is a simple element. -/
theorem sup_σ_zero_mul_σ_one :
    Garside.sup (Set.range (σ (n := 3))) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) = 1 := by
  have hs : (σ 0 : BraidGroup 3) * σ 1 ∈
      Garside.simples (Set.range (σ (n := 3))) (garside 3) :=
    σ_mul_σ_mem_simples (n := 3) (i := 0) (j := 1) (by decide)
  refine sup_eq_of_mem_of_notMem (n := 3) (by norm_num) ?_ ?_
  · rw [zpow_one]
    exact hs.2
  · rw [sub_self, zpow_zero, mul_one]
    apply notMem_positiveSubmonoid_of_exponentSum_neg
    rw [toAdd_exponentSum_inv, toAdd_exponentSum_mul, toAdd_exponentSum_σ (n := 3),
      toAdd_exponentSum_σ (n := 3)]
    norm_num

/-- On three strands the canonical length of `σ 0 * σ 1` for the Artin generators and the
Garside element is `1`. -/
theorem canonicalLength_σ_zero_mul_σ_one :
    Garside.canonicalLength (Set.range (σ (n := 3))) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) =
      1 := by
  have hinf : Garside.inf (Set.range (σ (n := 3))) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) =
      0 := by
    refine inf_eq_of_mem_of_notMem (n := 3) (by norm_num) ?_ ?_
    · rw [zpow_zero, inv_one, one_mul]
      exact Submonoid.mul_mem _ (σ_mem_positiveSubmonoid (n := 3) 0)
        (σ_mem_positiveSubmonoid (n := 3) 1)
    · apply notMem_positiveSubmonoid_of_exponentSum_neg
      have h1 := three_le_toAdd_exponentSum_garside (n := 3) le_rfl
      rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_garside_zpow,
        toAdd_exponentSum_mul, toAdd_exponentSum_σ (n := 3), toAdd_exponentSum_σ (n := 3)]
      have h2 := toAdd_exponentSum_garside 3
      rw [h2]
      norm_num
  have h := (summitHyp 3 (by norm_num)).canonicalLength_eq ((σ 0 : BraidGroup 3) * σ 1)
  rw [hinf, sup_σ_zero_mul_σ_one, sub_zero] at h
  exact_mod_cast h

end Braid
