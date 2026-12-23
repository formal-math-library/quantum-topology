import Canon.Braid.SuperSummitParts
import Canon.Lemmas.Braid.LeftGreedy
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Garside.SuperSummit
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# Tests for the super summit set as a set of positive parts

On at least two strands the set is the image of the super summit set of conjugates,
`Garside.superSummitSet` for the Artin generators and `Δ`, under the map that strips the power
of `Δ` off a braid, and this map is a bijection between the two sets; so the set is finite, not
empty and an invariant of the conjugacy class. Values: powers of `Δ`, generators, a conjugate
of a generator that is not positive, and two classes on three strands: that of
`σ 0 * σ 0 * σ 1`, whose summit is `Δ`, and that of `σ 0 * σ 0 * σ 1 * σ 1`, in which the
greatest exponent is reached with three factors and with two. The members need not be
conjugate to the braid, and the set does not determine the conjugacy class.
-/

namespace Braid.SuperSummitPartsSanity

open Garside Garside.Summit _root_.Braid.BraidGroup

variable {n : ℕ}

/-! ### First consequences of the definition -/

/-- With at most one strand the set is empty: no braid has a normal form. -/
theorem superSummitParts_of_le_one (hn : n ≤ 1) (W : BraidGroup n) : superSummitParts W = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨V, r, l, -, h, -⟩
  exact IsLeftGreedyNormalForm.not_of_le_one hn h

/-- The set is an invariant of the conjugacy class. -/
theorem superSummitParts_eq_of_isConj {W W' : BraidGroup n} (h : IsConj W W') :
    superSummitParts W = superSummitParts W' := by
  have key : ∀ V : BraidGroup n, IsConj W' V ↔ IsConj W V :=
    fun V => ⟨fun hV => h.trans hV, fun hV => h.symm.trans hV⟩
  ext P
  simp only [superSummitParts, Set.mem_ofPred_eq, key]

/-- The members of the set are positive braids. -/
theorem mem_positiveSubmonoid {W P : BraidGroup n} (h : P ∈ superSummitParts W) :
    P ∈ positiveSubmonoid n := by
  obtain ⟨V, r, l, -, hnf, rfl, -⟩ := h
  exact hnf.prod_mem

/-! ### The link with the super summit set of conjugates -/

/-- **The link.** On at least two strands a braid lies in the set exactly when it is a member
of the super summit set of conjugates, for the Artin generators and `Δ`, with the power of `Δ`
given by its infimum taken off. -/
theorem mem_superSummitParts_iff (hn : 2 ≤ n) (W P : BraidGroup n) :
    P ∈ superSummitParts W ↔ ∃ V ∈ superSummitSet (Set.range σ) (garside n) W,
      P = (garside n ^ inf (Set.range σ) (garside n) V)⁻¹ * V := by
  have hs := summitHyp n hn
  constructor
  · rintro ⟨V, r, l, hc, hnf, rfl, hext⟩
    have hr := hnf.exponent_eq_inf hn
    have hsup := (hnf.inf_sup_canonicalLength hn).2.1
    refine ⟨V, ⟨hc, fun V' hV' => ?_, fun V' hV' => ?_⟩, ?_⟩
    · obtain ⟨⟨r', l'⟩, hnf', -⟩ := existsUnique_isLeftGreedyNormalForm hn V'
      rw [← hr, ← hnf'.exponent_eq_inf hn]
      exact (hext V' r' l' hV' hnf').1
    · obtain ⟨V₀, hV₀⟩ := hs.superSummitSet_nonempty W
      obtain ⟨⟨r₀, l₀⟩, hnf₀, -⟩ := existsUnique_isLeftGreedyNormalForm hn V₀
      have h1 := hext V₀ r₀ l₀ hV₀.1 hnf₀
      have h2 := hV₀.2.1 V hc
      rw [← hr, ← hnf₀.exponent_eq_inf hn] at h2
      have h3 := hV₀.2.2 V' hV'
      rw [(hnf₀.inf_sup_canonicalLength hn).2.1] at h3
      rw [hsup]
      have h4 : (l.length : ℤ) ≤ l₀.length := by exact_mod_cast h1.2
      have h5 := h1.1
      simp only at h2 h3 h4 h5
      linarith
    · rw [← hr]
      conv_rhs => rw [hnf.1]
      rw [inv_mul_cancel_left]
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨⟨r, l⟩, hnf, -⟩ := existsUnique_isLeftGreedyNormalForm hn V
    have hr := hnf.exponent_eq_inf hn
    simp only at hnf hr
    refine ⟨V, r, l, hV.1, hnf, ?_, fun V' r' l' hV' hnf' => ?_⟩
    · rw [← hr]
      conv_lhs => rw [hnf.1]
      rw [inv_mul_cancel_left]
    · have h1 := hV.2.1 V' hV'
      rw [← hr, ← hnf'.exponent_eq_inf hn] at h1
      have h2 := hV.2.2 V' hV'
      rw [(hnf.inf_sup_canonicalLength hn).2.1, (hnf'.inf_sup_canonicalLength hn).2.1] at h2
      refine ⟨h1, ?_⟩
      have : (l.length : ℤ) ≤ l'.length := by linarith
      exact_mod_cast this

/-- On at least two strands taking off the power of `Δ` is a bijection from the super summit
set of conjugates onto the set of positive parts. -/
theorem bijOn_superSummitSet (hn : 2 ≤ n) (W : BraidGroup n) :
    Set.BijOn (fun V => (garside n ^ inf (Set.range σ) (garside n) V)⁻¹ * V)
      (superSummitSet (Set.range σ) (garside n) W) (superSummitParts W) := by
  refine ⟨fun V hV => (mem_superSummitParts_iff hn W _).2 ⟨V, hV, rfl⟩, ?_, fun P hP => ?_⟩
  · intro V₁ h₁ V₂ h₂ h
    simp only at h
    rw [le_antisymm (h₂.2.1 V₁ h₁.1) (h₁.2.1 V₂ h₂.1)] at h
    exact mul_left_cancel h
  · obtain ⟨V, hV, rfl⟩ := (mem_superSummitParts_iff hn W P).1 hP
    exact ⟨V, hV, rfl⟩

/-- On at least two strands the set is not empty. -/
theorem superSummitParts_nonempty (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitParts W).Nonempty := by
  rw [← (bijOn_superSummitSet hn W).image_eq]
  exact ((summitHyp n hn).superSummitSet_nonempty W).image _

/-- On at least two strands the set is finite. -/
theorem superSummitParts_finite (hn : 2 ≤ n) (W : BraidGroup n) :
    (superSummitParts W).Finite := by
  rw [← (bijOn_superSummitSet hn W).image_eq]
  exact ((summitHyp n hn).superSummitSet_finite W).image _

/-- Putting one power of `Δ` back recovers conjugates of the braid: there is an exponent `r`
such that `Δ ^ r * P` is conjugate to `W` for every member `P` of the set. -/
theorem exists_forall_isConj_zpow_mul (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ r : ℤ, ∀ P ∈ superSummitParts W, IsConj W (garside n ^ r * P) := by
  obtain ⟨V₀, hV₀⟩ := (summitHyp n hn).superSummitSet_nonempty W
  refine ⟨inf (Set.range σ) (garside n) V₀, fun P hP => ?_⟩
  obtain ⟨V, hV, rfl⟩ := (mem_superSummitParts_iff hn W P).1 hP
  rw [le_antisymm (hV.2.1 V₀ hV₀.1) (hV₀.2.1 V hV.1), mul_inv_cancel_left]
  exact hV.1

/-! ### Values -/

/-- The set of a power of `Δ` consists of the trivial braid alone. -/
theorem superSummitParts_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    superSummitParts (garside n ^ k) = {1} := by
  ext P
  rw [mem_superSummitParts_iff hn, superSummitSet_garside_zpow hn k]
  simp only [Set.mem_singleton_iff, exists_eq_left, inf_garside_zpow hn k, inv_mul_cancel]

/-- The members need not be conjugate to the braid, and the set does not determine the
conjugacy class: on at least two strands `Δ` and the trivial braid have the same set, which
consists of the trivial braid, and they are not conjugate. -/
theorem superSummitParts_garside_eq_one (hn : 2 ≤ n) :
    superSummitParts (garside n) = superSummitParts (1 : BraidGroup n) ∧
      (1 : BraidGroup n) ∈ superSummitParts (garside n) ∧ ¬ IsConj (garside n) 1 := by
  have h1 := superSummitParts_garside_zpow hn 1
  have h0 := superSummitParts_garside_zpow hn 0
  rw [zpow_one] at h1
  rw [zpow_zero] at h0
  refine ⟨h1.trans h0.symm, by rw [h1]; rfl, fun h => ?_⟩
  have h2 := toAdd_exponentSum_eq_of_isConj h
  rw [map_one, toAdd_one] at h2
  have h3 := one_le_toAdd_exponentSum_garside hn
  omega

/-- On at least three strands the set of a generator is the set of all generators. -/
theorem superSummitParts_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    superSummitParts (σ i) = Set.range (σ : Fin (n - 1) → BraidGroup n) := by
  ext P
  rw [mem_superSummitParts_iff (by omega), (summitHyp n (by omega)).superSummitSet_gen
    (le_trans (by norm_num) (three_le_toAdd_exponentSum_garside hn)) ⟨i, rfl⟩]
  constructor
  · rintro ⟨V, ⟨⟨j, rfl⟩, -⟩, rfl⟩
    exact ⟨j, by rw [inf_σ hn j, zpow_zero, inv_one, one_mul]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, ⟨⟨j, rfl⟩, isConj_σ i j⟩, by rw [inf_σ hn j, zpow_zero, inv_one, one_mul]⟩

/-- The summit is taken over the whole conjugacy class: on three strands the braid
`σ 1 * σ 0 * (σ 1)⁻¹` is not positive, and its set is that of its conjugate `σ 0`, the two
generators. -/
theorem three_superSummitParts_conj :
    superSummitParts ((σ 1 : BraidGroup 3) * σ 0 * (σ 1)⁻¹) = {σ 0, σ 1} := by
  have hc : IsConj (σ 0 : BraidGroup 3) (σ 1 * σ 0 * (σ 1)⁻¹) := isConj_iff.2 ⟨σ 1, rfl⟩
  rw [← superSummitParts_eq_of_isConj hc, superSummitParts_σ le_rfl]
  ext P
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- On three strands the braid `σ 0 * σ 0 * σ 1` has the exponent `0` and two factors, but it
is conjugate to `Δ`: its set consists of the trivial braid. -/
theorem three_superSummitParts_σ_σ_σ :
    superSummitParts ((σ 0 : BraidGroup 3) * σ 0 * σ 1) = {1} := by
  rw [← superSummitParts_eq_of_isConj three_isConj_garside]
  have h := superSummitParts_garside_zpow (n := 3) (by norm_num) 1
  rwa [zpow_one] at h

/-- The number of factors has to be least too. On three strands the braid
`σ 0 * σ 0 * σ 1 * σ 1` has the greatest exponent of its conjugacy class, `0`, and three
factors, while its conjugate `σ 0 * σ 1 * σ 1 * σ 0` has two: the second braid is in the set
and the first is not. -/
theorem three_mem_and_notMem_superSummitParts :
    (σ 0 : BraidGroup 3) * σ 1 * σ 1 * σ 0 ∈
        superSummitParts ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) ∧
      (σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1 ∉
        superSummitParts ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) := by
  constructor
  · refine ⟨_, 0, _, three_isConj_σ_σ_σ_σ, three_isLeftGreedyNormalForm_σ_σ_σ_σ', ?_,
      fun V' r' l' hV' hnf' => three_le_of_isConj_σ_σ_σ_σ hV' hnf'⟩
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  · rintro ⟨V, r, l, hV, hnf, hP, hext⟩
    have hlen := (hext _ 0 _ three_isConj_σ_σ_σ_σ three_isLeftGreedyNormalForm_σ_σ_σ_σ').2
    have heV := toAdd_exponentSum_eq_of_isConj hV
    have he := hnf.toAdd_exponentSum
    rw [heV, ← hP, toAdd_exponentSum_garside] at he
    have hr : r = 0 := by
      have h3 : ((3 * (3 - 1) / 2 : ℕ) : ℤ) = 3 := by norm_num
      rw [h3] at he
      linarith
    subst hr
    have hVW : V = (σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1 := by
      rw [hnf.1, zpow_zero, one_mul, hP]
    rw [hVW] at hnf
    have hl := (hnf.unique three_isLeftGreedyNormalForm_σ_σ_σ_σ).2
    rw [hl] at hlen
    simp at hlen

/-! ### The set of the conjugates -/

/-- The set is the super summit set of the Garside structure given by the Artin generators. -/
theorem superSummitSetArtin_eq (W : BraidGroup n) :
    _root_.BraidGroup.superSummitSetArtin W = superSummitSet (Set.range σ) (garside n) W :=
  rfl

/-- The set is an invariant of the conjugacy class. -/
theorem superSummitSetArtin_eq_of_isConj {W W' : BraidGroup n} (h : IsConj W W') :
    _root_.BraidGroup.superSummitSetArtin W' = _root_.BraidGroup.superSummitSetArtin W :=
  superSummitSet_eq_of_isConj _ _ h

/-- On at least two strands the set is finite and not empty. -/
theorem superSummitSetArtin_finite_nonempty (hn : 2 ≤ n) (W : BraidGroup n) :
    (_root_.BraidGroup.superSummitSetArtin W).Finite ∧
      (_root_.BraidGroup.superSummitSetArtin W).Nonempty :=
  ⟨(summitHyp n hn).superSummitSet_finite W, (summitHyp n hn).superSummitSet_nonempty W⟩

/-- A power of `Δ` is alone in its set. -/
theorem superSummitSetArtin_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    _root_.BraidGroup.superSummitSetArtin (garside n ^ k) = {garside n ^ k} :=
  superSummitSet_garside_zpow hn k

/-- On at least three strands the set of a generator holds it and not the trivial braid, whose
infimum is as great and whose supremum is less, but which is no conjugate of it. -/
theorem mem_and_notMem_superSummitSetArtin_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    σ i ∈ _root_.BraidGroup.superSummitSetArtin (σ i) ∧
      (1 : BraidGroup n) ∉ _root_.BraidGroup.superSummitSetArtin (σ i) := by
  constructor
  · rw [superSummitSetArtin_eq, (summitHyp n (by omega)).superSummitSet_gen
      (le_trans (by norm_num) (three_le_toAdd_exponentSum_garside hn)) ⟨i, rfl⟩]
    exact ⟨⟨i, rfl⟩, IsConj.refl _⟩
  · intro h
    have h2 := toAdd_exponentSum_eq_of_isConj h.1
    simp at h2

/-- The supremum has to be least too: of the conjugate braids `σ 0 * σ 0 * σ 1 * σ 1` and
`σ 0 * σ 1 * σ 1 * σ 0` on three strands, both of the greatest infimum `0`, the first is not in
the set. -/
theorem three_notMem_superSummitSetArtin :
    (σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1 ∉
      _root_.BraidGroup.superSummitSetArtin ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) := by
  intro h
  have hn : (2 : ℕ) ≤ 3 := by norm_num
  refine three_mem_and_notMem_superSummitParts.2 ((mem_superSummitParts_iff hn _ _).2 ⟨_, h, ?_⟩)
  rw [← three_isLeftGreedyNormalForm_σ_σ_σ_σ.exponent_eq_inf hn, zpow_zero, inv_one, one_mul]

end Braid.SuperSummitPartsSanity
