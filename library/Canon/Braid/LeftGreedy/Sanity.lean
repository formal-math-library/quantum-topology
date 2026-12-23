import Canon.Braid.LeftGreedy
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.LeftCanonicalForm
import Canon.Lemmas.Garside.SummitValues

/-!
# Tests for the left-greedy normal form of a braid

On at least two strands every braid has exactly one left-greedy normal form, and it is the
left-canonical form of Birman, Ko and Lee for the Artin generators and `Δ`: the exponent is the
infimum, the number of factors is the canonical length, no factor is `1` or `Δ`, and
neighbouring factors are left-weighted. So two braids are equal exactly when their normal forms
agree. Worked cases: powers of `Δ`, generators and their inverses, squares of generators, a
braid on four strands where the order of two commuting letters decides, and the example of
Birman and Brendle on four strands. Pairs that fail: a smaller exponent with a factor `Δ`, a
list with a trivial factor, a list that can be shortened, a list whose first factor is not a
longest one, and every pair when there is at most one strand.
-/

namespace Braid.LeftGreedySanity

open Garside Garside.Summit Braid.BraidGroup

variable {n : ℕ}

/-! ### First consequences of the definition -/

/-- The product of the factors of a normal form is a positive braid. -/
theorem prod_mem_positiveSubmonoid {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) : l.prod ∈ positiveSubmonoid n :=
  Submonoid.list_prod_mem _ fun A hA => (h.2.2.1 A hA).1

/-- The exponent of a normal form is attained: the braid is `Δ ^ r` times a positive braid. -/
theorem zpow_inv_mul_mem_positiveSubmonoid {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) : (garside n ^ r)⁻¹ * W ∈ positiveSubmonoid n := by
  have hW := h.1
  rw [hW, inv_mul_cancel_left]
  exact prod_mem_positiveSubmonoid h

/-- The element `Δ` of the definition is also the product of the ascending runs
`(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`, the run number `k` being the product of the
first `n - 1 - k` generators: a braid with a normal form is the power `r` of this product times
the product of the factors. -/
theorem eq_prod_ascending_zpow_mul {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) :
    W = ((List.range (n - 1)).map fun k =>
      (((List.finRange (n - 1)).take (n - 1 - k)).map σ).prod).prod ^ r * l.prod := by
  rw [← garside_eq_prod_ascending]
  exact h.1

/-- The normal form determines the braid. -/
theorem eq_of_isLeftGreedyNormalForm {W W' : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) (h' : IsLeftGreedyNormalForm W' r l) : W = W' :=
  h.1.trans h'.1.symm

/-- The positive part of a normal form is not `Δ` times a positive braid: the power of `Δ` has
been taken out completely. -/
theorem prod_ne_garside_mul {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) (Q : BraidGroup n) (hQ : Q ∈ positiveSubmonoid n) :
    l.prod ≠ garside n * Q := by
  intro hP
  have hmem : (garside n ^ (r + 1))⁻¹ * W ∈ positiveSubmonoid n := by
    rw [h.1, hP, zpow_add_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]
    exact hQ
  have := h.2.1 (r + 1) hmem
  omega

/-- No factor of a normal form is trivial: the list could be shortened. -/
theorem ne_one_of_mem {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) {A : BraidGroup n} (hA : A ∈ l) : A ≠ 1 := by
  rintro rfl
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hA
  have hle := h.2.2.2.1 (l₁ ++ l₂)
    (fun B hB => h.2.2.1 B (by
      rcases List.mem_append.1 hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)))
    (by simp)
  simp only [List.length_append, List.length_cons] at hle
  omega

/-- With at most one strand no pair is a normal form: every exponent can be raised. -/
theorem not_isLeftGreedyNormalForm_of_le_one (hn : n ≤ 1) (W : BraidGroup n) (r : ℤ)
    (l : List (BraidGroup n)) : ¬ IsLeftGreedyNormalForm W r l := by
  intro h
  have hsub := BraidGroup.subsingleton_of_le_one hn
  have := h.2.1 (r + 1)
    (by rw [Subsingleton.elim ((garside n ^ (r + 1))⁻¹ * W) 1]; exact one_mem _)
  omega

/-! ### Existence, uniqueness and the link with the left-canonical form -/

/-- A normal form has the infimum of the braid as its exponent. -/
theorem exponent_eq_inf (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) : r = inf (Set.range σ) (garside n) W := by
  have hs := summitHyp n hn
  exact le_antisymm (hs.le_inf_iff.2 (zpow_inv_mul_mem_positiveSubmonoid h))
    (h.2.1 _ (hs.inf_mem W))

/-- A left-canonical form for the Artin generators and `Δ` is a left-greedy normal form. -/
theorem isLeftGreedyNormalForm_of_isLeftCanonicalForm (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    {l : List (BraidGroup n)} (h : IsLeftCanonicalForm (Set.range σ) (garside n) W r l) :
    IsLeftGreedyNormalForm W r l := by
  have hs := summitHyp n hn
  have hr := hs.inf_eq_of_isLeftCanonicalForm h
  refine ⟨h.2.2, fun j hj => ?_, fun A hA => (h.1 A hA).1, fun l' hl' hprod => ?_, ?_⟩
  · rw [← hr]
    exact hs.le_inf_iff.2 hj
  · rw [← hs.canonicalLength_eq_of_isLeftCanonicalForm h]
    refine Nat.sInf_le ⟨l', rfl, hl', ?_⟩
    rw [hr, hprod]
    exact h.2.2
  · rintro l₁ l₂ A Q l' rfl - hQ hprod
    refine (hs.positiveLength_le_of_isLeftCanonicalForm h (hQ Q (List.mem_cons_self ..)) ?_).2
    rw [← hprod, List.prod_cons, inv_mul_cancel_left]
    exact Submonoid.list_prod_mem _ fun B hB => (hQ B (List.mem_cons_of_mem _ hB)).1

/-- A braid has at most one left-greedy normal form. -/
theorem unique {W : BraidGroup n} {r r' : ℤ} {l l' : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) (h' : IsLeftGreedyNormalForm W r' l') :
    r = r' ∧ l = l' := by
  have hr : r = r' :=
    le_antisymm (h'.2.1 r (zpow_inv_mul_mem_positiveSubmonoid h))
      (h.2.1 r' (zpow_inv_mul_mem_positiveSubmonoid h'))
  subst hr
  refine ⟨rfl, ?_⟩
  have hprod : l'.prod = l.prod := mul_left_cancel (h'.1.symm.trans h.1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd h (not_isLeftGreedyNormalForm_of_le_one (by norm_num) W r l)
    · exact ⟨m, rfl⟩
  obtain ⟨L, -, hL⟩ := existsUnique_greedy_of_mem m (prod_mem_positiveSubmonoid h)
  rw [hL l ⟨h.2.2.1, rfl, fun l'' hl'' hp => h.2.2.2.1 l'' hl'' hp, h.2.2.2.2⟩,
    hL l' ⟨h'.2.2.1, hprod, fun l'' hl'' hp => h'.2.2.2.1 l'' hl'' (hp.trans hprod.symm),
      h'.2.2.2.2⟩]

/-- **Existence and uniqueness.** On at least two strands every braid has exactly one
left-greedy normal form. -/
theorem existsUnique_isLeftGreedyNormalForm (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! p : ℤ × List (BraidGroup n), IsLeftGreedyNormalForm W p.1 p.2 := by
  obtain ⟨⟨u, l⟩, hul, -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm W
  refine ⟨(u, l), isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul, ?_⟩
  rintro ⟨u', l'⟩ h'
  obtain ⟨rfl, rfl⟩ := unique h' (isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul)
  rfl

/-- On at least two strands the left-greedy normal form is the left-canonical form of Birman,
Ko and Lee for the Artin generators and `Δ`: comparing each factor with all first factors of
its tail, together with the least number of factors, says the same as asking that no factor be
`1` or `Δ` and that neighbouring factors be left-weighted. -/
theorem isLeftGreedyNormalForm_iff_isLeftCanonicalForm (hn : 2 ≤ n) (W : BraidGroup n) (r : ℤ)
    (l : List (BraidGroup n)) :
    IsLeftGreedyNormalForm W r l ↔ IsLeftCanonicalForm (Set.range σ) (garside n) W r l := by
  refine ⟨fun h => ?_, isLeftGreedyNormalForm_of_isLeftCanonicalForm hn⟩
  obtain ⟨⟨u, l'⟩, hul, -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm W
  obtain ⟨rfl, rfl⟩ := unique h (isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul)
  exact hul

/-- The normal form shows the infimum, the supremum and the canonical length of the braid: the
exponent is the infimum, and the number of factors is the canonical length, the difference of
supremum and infimum. -/
theorem inf_sup_canonicalLength (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    {l : List (BraidGroup n)} (h : IsLeftGreedyNormalForm W r l) :
    inf (Set.range σ) (garside n) W = r ∧ sup (Set.range σ) (garside n) W = r + l.length ∧
      canonicalLength (Set.range σ) (garside n) W = l.length := by
  have hs := summitHyp n hn
  have hc := (isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn W r l).1 h
  exact ⟨hs.inf_eq_of_isLeftCanonicalForm hc, hs.sup_eq_of_isLeftCanonicalForm hc,
    hs.canonicalLength_eq_of_isLeftCanonicalForm hc⟩

/-- No factor of a normal form is `Δ`, and neighbouring factors are left-weighted. -/
theorem ne_garside_and_isChain_isLeftWeighted (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    {l : List (BraidGroup n)} (h : IsLeftGreedyNormalForm W r l) :
    (∀ A ∈ l, A ≠ garside n) ∧ l.IsChain (IsLeftWeighted (Set.range σ) (garside n)) := by
  have hc := (isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn W r l).1 h
  exact ⟨fun A hA => (hc.1 A hA).2.2, hc.2.1⟩

/-- Every factor of a normal form, the last one too, is a greatest first factor of its tail:
a permutation braid that divides the tail on the left divides the factor on the left. -/
theorem inv_mul_mem_of_inv_mul_tail_mem (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    {l₁ l₂ : List (BraidGroup n)} {A : BraidGroup n}
    (h : IsLeftGreedyNormalForm W r (l₁ ++ A :: l₂)) {B : BraidGroup n}
    (hB : B ∈ simples (Set.range σ) (garside n))
    (hBA : B⁻¹ * (A :: l₂).prod ∈ positiveSubmonoid n) : B⁻¹ * A ∈ positiveSubmonoid n :=
  ((summitHyp n hn).positiveLength_le_of_isLeftCanonicalForm
    ((isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn W r _).1 h) hB hBA).1

/-- The normal form solves the word problem: two braids on at least two strands are equal
exactly when every normal form of the one is a normal form of the other. -/
theorem eq_iff_forall_isLeftGreedyNormalForm (hn : 2 ≤ n) (W W' : BraidGroup n) :
    W = W' ↔ ∀ (r : ℤ) (l : List (BraidGroup n)),
      IsLeftGreedyNormalForm W r l → IsLeftGreedyNormalForm W' r l := by
  refine ⟨fun h r l hW => h ▸ hW, fun h => ?_⟩
  obtain ⟨⟨r, l⟩, hW, -⟩ := existsUnique_isLeftGreedyNormalForm hn W
  exact eq_of_isLeftGreedyNormalForm hW (h r l hW)

/-- The trivial braid is the only braid whose normal form has exponent `0` and no factor. -/
theorem isLeftGreedyNormalForm_zero_nil_iff (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeftGreedyNormalForm W 0 [] ↔ W = 1 := by
  rw [isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn]
  constructor
  · intro h
    simpa using h.2.2
  · rintro rfl
    simpa using isLeftCanonicalForm_garside_zpow n 0

/-- Multiplying a braid by `Δ ^ k` on the left adds `k` to the exponent of its normal form and
keeps the factors. -/
theorem garside_zpow_mul (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) (k : ℤ) :
    IsLeftGreedyNormalForm (garside n ^ k * W) (k + r) l := by
  rw [isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn] at h ⊢
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, zpow_add, mul_assoc]

/-- The factors of a normal form are determined by their permutations: two normal forms with
the same exponent, the same number of factors and the same permutations of the factors, place
by place, are normal forms of the same braid. -/
theorem eq_of_forall_toPerm_eq {W W' : BraidGroup n} {r : ℤ} {l l' : List (BraidGroup n)}
    (h : IsLeftGreedyNormalForm W r l) (h' : IsLeftGreedyNormalForm W' r l')
    (hperm : l.map (toPerm n) = l'.map (toPerm n)) : W = W' := by
  have hl : l = l' := by
    refine List.ext_getElem (by simpa using congrArg List.length hperm) fun i h₁ h₂ => ?_
    refine toPerm_injOn_simples n (h.2.2.1 _ (List.getElem_mem h₁))
      (h'.2.2.1 _ (List.getElem_mem h₂)) ?_
    have := congrArg (fun L => L[i]?) hperm
    simpa [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using this
  subst hl
  exact eq_of_isLeftGreedyNormalForm h h'

/-! ### Worked cases -/

/-- The normal form of a power of `Δ` is that power, with no factor. -/
theorem isLeftGreedyNormalForm_garside_zpow (hn : 2 ≤ n) (k : ℤ) :
    IsLeftGreedyNormalForm (garside n ^ k) k [] :=
  isLeftGreedyNormalForm_of_isLeftCanonicalForm hn (isLeftCanonicalForm_garside_zpow n k)

/-- On two strands `Δ` is the generator, and the normal form of its power `σ 0 ^ k` has the
exponent `k` and no factor. -/
theorem two_isLeftGreedyNormalForm_σ_zpow (k : ℤ) :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 2) ^ k) k [] :=
  isLeftGreedyNormalForm_garside_zpow (n := 2) le_rfl k

/-- On at least three strands a generator is its own normal form: exponent `0` and the one
factor `σ i`. -/
theorem isLeftGreedyNormalForm_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    IsLeftGreedyNormalForm (σ i) 0 [σ i] :=
  isLeftGreedyNormalForm_of_isLeftCanonicalForm (by omega) (isLeftCanonicalForm_σ hn i)

/-- On at least three strands the square of a generator has the two factors `σ i`, `σ i`: two
strands cross twice, so it is not a permutation braid. -/
theorem isLeftGreedyNormalForm_σ_mul_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    IsLeftGreedyNormalForm (σ i * σ i) 0 [σ i, σ i] :=
  isLeftGreedyNormalForm_of_isLeftCanonicalForm (by omega) (isLeftCanonicalForm_σ_mul_σ hn i)

/-- The square of a generator is not its own normal form with one factor. -/
theorem not_isLeftGreedyNormalForm_σ_mul_σ_singleton (hn : 3 ≤ n) (i : Fin (n - 1)) :
    ¬ IsLeftGreedyNormalForm (σ i * σ i) 0 [σ i * σ i] := fun h =>
  absurd (unique h (isLeftGreedyNormalForm_σ_mul_σ hn i)).2 (by simp)

/-- On three strands the inverse of the first generator has the exponent `-1` and the one
factor `σ 0 * σ 1`: a negative letter costs a power of `Δ`. -/
theorem three_isLeftGreedyNormalForm_σ_inv :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3))⁻¹ (-1) [σ 0 * σ 1] := by
  refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num)
    ⟨?_, List.isChain_singleton _, ?_⟩
  · intro A hA
    rw [List.mem_singleton] at hA
    subst hA
    have he : Multiplicative.toAdd (exponentSum 3 ((σ 0 : BraidGroup 3) * σ 1)) = 2 := by
      simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
      norm_num
    refine ⟨σ_mul_σ_mem_simples (by decide), ?_, ?_⟩
    · intro h
      rw [h, map_one, toAdd_one] at he
      norm_num at he
    · intro h
      rw [h, toAdd_exponentSum_garside] at he
      norm_num at he
  · have hΔ : garside 3 = (σ 0 : BraidGroup 3) * σ 1 * σ 0 := by
      have h : garside 3 = (σ 1 : BraidGroup 3) * σ 0 * σ 1 := rfl
      rw [h, ← σ_braid (n := 3) (i := 0) (j := 1) rfl]
    rw [zpow_neg_one, List.prod_singleton, hΔ, mul_inv_rev, inv_mul_cancel_right]

/-- On three strands `Δ * σ 1` has the exponent `1` and the one factor `σ 1`. The power of `Δ`
stands on the left: the same braid is `σ 0 * Δ`, and the pair of the exponent `1` and the
factor `σ 0` is not its normal form. -/
theorem three_isLeftGreedyNormalForm_garside_mul_σ :
    IsLeftGreedyNormalForm (garside 3 * (σ 1 : BraidGroup 3)) 1 [σ 1] ∧
      garside 3 * (σ 1 : BraidGroup 3) = σ 0 * garside 3 ∧
      ¬ IsLeftGreedyNormalForm (garside 3 * (σ 1 : BraidGroup 3)) 1 [σ 0] := by
  have h1 : IsLeftGreedyNormalForm (garside 3 * (σ 1 : BraidGroup 3)) 1 [σ 1] := by
    have h := garside_zpow_mul (n := 3) (by norm_num)
      (isLeftGreedyNormalForm_σ (n := 3) le_rfl 1) 1
    simpa using h
  refine ⟨h1, ?_, fun h => ?_⟩
  · have := garside_mul_σ (n := 3) 1
    simpa using this
  · have := (unique h h1).2
    rw [List.cons.injEq] at this
    exact absurd (σ_injective 3 this.1) (by decide)

/-- On four strands the braid `σ 0 * σ 0 * σ 2` has the factors `σ 0 * σ 2`, `σ 0`: the first
factor takes the commuting letter `σ 2` with it. The list `σ 0`, `σ 0 * σ 2` has the same
product and the same number of entries, but its first entry is not a longest first factor, and
it is not the normal form. -/
theorem four_isLeftGreedyNormalForm_σ_σ_σ :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 4) * σ 0 * σ 2) 0 [σ 0 * σ 2, σ 0] ∧
      ([(σ 0 : BraidGroup 4), σ 0 * σ 2]).prod = ([(σ 0 : BraidGroup 4) * σ 2, σ 0]).prod ∧
      ¬ IsLeftGreedyNormalForm ((σ 0 : BraidGroup 4) * σ 0 * σ 2) 0 [σ 0, σ 0 * σ 2] := by
  have hcomm : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 := σ_comm (n := 4) (i := 0) (j := 2) (by decide)
  have hs : (σ 0 : BraidGroup 4) * σ 2 ∈ simples (Set.range σ) (garside 4) :=
    σ_mul_σ_mem_simples (n := 4) (i := 0) (j := 2) (by decide)
  have hw : IsLeftWeighted (Set.range σ) (garside 4) ((σ 0 : BraidGroup 4) * σ 2) (σ 0) := by
    refine isLeftWeighted_of_perm 3 hs (σ_mem_simples _) ?_
    have h0 := toPerm_four_σ.1
    have h2 := toPerm_four_σ.2.2
    intro j
    rw [map_mul, h0, h2]
    revert j
    decide
  have he : Multiplicative.toAdd (exponentSum 4 ((σ 0 : BraidGroup 4) * σ 2)) = 2 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  have h1 : IsLeftGreedyNormalForm ((σ 0 : BraidGroup 4) * σ 0 * σ 2) 0 [σ 0 * σ 2, σ 0] := by
    refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
    · intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl
      · refine ⟨hs, ?_, ?_⟩
        · intro h
          rw [h, map_one, toAdd_one] at he
          norm_num at he
        · intro h
          rw [h, toAdd_exponentSum_garside] at he
          norm_num at he
      · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside (by norm_num) _⟩
    · exact List.isChain_cons_cons.2 ⟨hw, List.isChain_singleton _⟩
    · simp only [zpow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      rw [hcomm]
  refine ⟨h1, ?_, fun h => ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [hcomm]
  · have := (unique h h1).2
    rw [List.cons.injEq] at this
    have h2 := congrArg (fun x => Multiplicative.toAdd (exponentSum 4 x)) this.1
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ] at h2
    norm_num at h2

/-- On four strands the braid `σ 0 * σ 0 * σ 0 * σ 2` has the three factors `σ 0 * σ 2`, `σ 0`,
`σ 0`. The middle factor `σ 0` is a longest first factor of its own tail `σ 0 * σ 0`, although
the whole positive part has the longer first factor `σ 0 * σ 2`: a factor is compared with the
first factors of its tail only. -/
theorem four_isLeftGreedyNormalForm_three_factors :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 4) * σ 0 * σ 0 * σ 2) 0
      [σ 0 * σ 2, σ 0, σ 0] := by
  have hcomm : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 := σ_comm (n := 4) (i := 0) (j := 2) (by decide)
  have hs : (σ 0 : BraidGroup 4) * σ 2 ∈ simples (Set.range σ) (garside 4) :=
    σ_mul_σ_mem_simples (n := 4) (i := 0) (j := 2) (by decide)
  have hw : IsLeftWeighted (Set.range σ) (garside 4) ((σ 0 : BraidGroup 4) * σ 2) (σ 0) := by
    refine isLeftWeighted_of_perm 3 hs (σ_mem_simples _) ?_
    have h0 := toPerm_four_σ.1
    have h2 := toPerm_four_σ.2.2
    intro j
    rw [map_mul, h0, h2]
    revert j
    decide
  have he : Multiplicative.toAdd (exponentSum 4 ((σ 0 : BraidGroup 4) * σ 2)) = 2 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hA
    rcases hA with rfl | rfl
    · refine ⟨hs, ?_, ?_⟩
      · intro h
        rw [h, map_one, toAdd_one] at he
        norm_num at he
      · intro h
        rw [h, toAdd_exponentSum_garside] at he
        norm_num at he
    · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside (by norm_num) _⟩
  · exact List.isChain_cons_cons.2
      ⟨hw, List.isChain_cons_cons.2 ⟨isLeftWeighted_σ_σ _, List.isChain_singleton _⟩⟩
  · simp only [zpow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [hcomm, ← mul_assoc (σ 0) (σ 2) (σ 0), hcomm, mul_assoc]

/-- The example of Birman and Brendle on four strands: the braid `σ₁σ₃σ₂²σ₁σ₃²σ₂σ₃σ₂`
(generators numbered from `1`) has the exponent `0` and the four factors `σ₁σ₃σ₂σ₁`,
`σ₂σ₁σ₃σ₂`, `σ₂`, `σ₂`. -/
theorem four_isLeftGreedyNormalForm_example :
    IsLeftGreedyNormalForm
      ((σ 0 : BraidGroup 4) * σ 2 * σ 1 * σ 1 * σ 0 * σ 2 * σ 2 * σ 1 * σ 2 * σ 1) 0
      [σ 0 * σ 2 * σ 1 * σ 0, σ 1 * σ 0 * σ 2 * σ 1, σ 1, σ 1] :=
  isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) isLeftCanonicalForm_four_example

/-! ### Pairs that are not normal forms -/

/-- The exponent must be the greatest one: the trivial braid is `Δ⁻¹ * Δ`, but the exponent
`-1` with the factor `Δ` is not its normal form. -/
theorem not_isLeftGreedyNormalForm_one_neg_one (n : ℕ) :
    ¬ IsLeftGreedyNormalForm (1 : BraidGroup n) (-1) [garside n] := by
  intro h
  have := h.2.1 0 (by simp)
  omega

/-- The number of factors must be least: a generator followed by the trivial braid is not a
normal form of the generator. -/
theorem not_isLeftGreedyNormalForm_σ_one (i : Fin (n - 1)) :
    ¬ IsLeftGreedyNormalForm (σ i) 0 [σ i, 1] := fun h =>
  ne_one_of_mem h (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl

/-- The number of factors must be least: on three strands `σ 0 * σ 1` is a permutation braid,
so the two letters are not its normal form, while the braid itself is. -/
theorem three_not_isLeftGreedyNormalForm_σ_σ :
    ¬ IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 1) 0 [σ 0, σ 1] ∧
      IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 1) 0 [σ 0 * σ 1] := by
  have hs : (σ 0 : BraidGroup 3) * σ 1 ∈ simples (Set.range σ) (garside 3) :=
    σ_mul_σ_mem_simples (n := 3) (i := 0) (j := 1) (by decide)
  have he : Multiplicative.toAdd (exponentSum 3 ((σ 0 : BraidGroup 3) * σ 1)) = 2 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  have h1 : IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 1) 0 [σ 0 * σ 1] := by
    refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num)
      ⟨?_, List.isChain_singleton _, by simp⟩
    intro A hA
    rw [List.mem_singleton] at hA
    subst hA
    refine ⟨hs, ?_, ?_⟩
    · intro h
      rw [h, map_one, toAdd_one] at he
      norm_num at he
    · intro h
      rw [h, toAdd_exponentSum_garside] at he
      norm_num at he
  exact ⟨fun h => absurd (congrArg List.length (unique h h1).2) (by simp), h1⟩

/-- Every factor but the last must be a longest one, not only the first: on four strands the
lists `σ 0 * σ 2`, `σ 0 * σ 2`, `σ 0` and `σ 0 * σ 2`, `σ 0`, `σ 0 * σ 2` have the same product
and the same number of entries and start alike, and only the former is a normal form. -/
theorem four_greedy_at_the_middle_factor :
    IsLeftGreedyNormalForm
        (([(σ 0 : BraidGroup 4) * σ 2, σ 0 * σ 2, σ 0]).prod) 0 [σ 0 * σ 2, σ 0 * σ 2, σ 0] ∧
      ([(σ 0 : BraidGroup 4) * σ 2, σ 0, σ 0 * σ 2]).prod =
        ([(σ 0 : BraidGroup 4) * σ 2, σ 0 * σ 2, σ 0]).prod ∧
      ¬ IsLeftGreedyNormalForm
        (([(σ 0 : BraidGroup 4) * σ 2, σ 0 * σ 2, σ 0]).prod) 0
          [σ 0 * σ 2, σ 0, σ 0 * σ 2] := by
  have hcomm : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 :=
    σ_comm (n := 4) (i := 0) (j := 2) (by decide)
  have hs : (σ 0 : BraidGroup 4) * σ 2 ∈ simples (Set.range σ) (garside 4) :=
    σ_mul_σ_mem_simples (n := 4) (i := 0) (j := 2) (by decide)
  have h0 := toPerm_four_σ.1
  have h2 := toPerm_four_σ.2.2
  have hw : IsLeftWeighted (Set.range σ) (garside 4) ((σ 0 : BraidGroup 4) * σ 2) (σ 0) := by
    refine isLeftWeighted_of_perm 3 hs (σ_mem_simples _) ?_
    intro j
    rw [map_mul, h0, h2]
    revert j
    decide
  have hw' : IsLeftWeighted (Set.range σ) (garside 4) ((σ 0 : BraidGroup 4) * σ 2)
      (σ 0 * σ 2) := by
    refine isLeftWeighted_of_perm 3 hs hs ?_
    intro j
    rw [map_mul, h0, h2]
    revert j
    decide
  have he : Multiplicative.toAdd (exponentSum 4 ((σ 0 : BraidGroup 4) * σ 2)) = 2 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  have h1 : IsLeftGreedyNormalForm
      (([(σ 0 : BraidGroup 4) * σ 2, σ 0 * σ 2, σ 0]).prod) 0 [σ 0 * σ 2, σ 0 * σ 2, σ 0] := by
    refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
    · intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      have hA2 : A = (σ 0 : BraidGroup 4) * σ 2 ∨ A = σ 0 := by tauto
      rcases hA2 with rfl | rfl
      · refine ⟨hs, ?_, ?_⟩
        · intro h
          rw [h, map_one, toAdd_one] at he
          norm_num at he
        · intro h
          rw [h, toAdd_exponentSum_garside] at he
          norm_num at he
      · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside (by norm_num) _⟩
    · exact List.isChain_cons_cons.2
        ⟨hw', List.isChain_cons_cons.2 ⟨hw, List.isChain_singleton _⟩⟩
    · simp
  refine ⟨h1, ?_, fun h => ?_⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    congr 1
    rw [mul_assoc (σ 0) (σ 2) (σ 0), hcomm]
  · have := (unique h h1).2
    simp only [List.cons.injEq, and_true] at this
    have h3 := congrArg (fun x => Multiplicative.toAdd (exponentSum 4 x)) this.2.1
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ] at h3
    norm_num at h3

end Braid.LeftGreedySanity
