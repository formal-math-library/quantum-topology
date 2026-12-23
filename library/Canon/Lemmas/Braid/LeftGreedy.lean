import Canon.Braid.LeftGreedy
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.LeftCanonicalForm
import Canon.Lemmas.Garside.SummitValues

/-!
# The left-greedy normal form of a braid: first lemmas

On at least two strands the left-greedy normal form `Braid.IsLeftGreedyNormalForm` is the
left-canonical form `Garside.IsLeftCanonicalForm` for the Artin generators and `Δ`; so it
exists, it is unique, its exponent is the infimum and its number of factors is the canonical
length. The exponent sum of a braid bounds the exponent and the number of factors of its normal
form.

The file ends with the normal forms of four braids on three strands: `σ 0 * σ 0 * σ 1`, which is
conjugate to `Δ`, and `σ 0 * σ 0 * σ 1 * σ 1` with its conjugate `σ 0 * σ 1 * σ 1 * σ 0`, a class
in which the greatest exponent `0` is reached with three factors and with two.
-/

namespace Braid

open Garside Garside.Summit BraidGroup

variable {n : ℕ}

namespace IsLeftGreedyNormalForm

variable {W : BraidGroup n} {r : ℤ} {l : List (BraidGroup n)}

/-- The product of the factors of a normal form is a positive braid. -/
theorem prod_mem (h : IsLeftGreedyNormalForm W r l) : l.prod ∈ positiveSubmonoid n :=
  Submonoid.list_prod_mem _ fun A hA => (h.2.2.1 A hA).1

/-- The exponent of a normal form is attained: the braid is `Δ ^ r` times a positive braid. -/
theorem zpow_inv_mul_mem (h : IsLeftGreedyNormalForm W r l) :
    (garside n ^ r)⁻¹ * W ∈ positiveSubmonoid n := by
  have hW := h.1
  rw [hW, inv_mul_cancel_left]
  exact h.prod_mem

/-- With at most one strand no pair is a normal form: every exponent can be raised. -/
theorem not_of_le_one (hn : n ≤ 1) : ¬ IsLeftGreedyNormalForm W r l := by
  intro h
  have hsub := BraidGroup.subsingleton_of_le_one hn
  have := h.2.1 (r + 1)
    (by rw [Subsingleton.elim ((garside n ^ (r + 1))⁻¹ * W) 1]; exact one_mem _)
  omega

/-- A normal form has the infimum of the braid as its exponent. -/
theorem exponent_eq_inf (hn : 2 ≤ n) (h : IsLeftGreedyNormalForm W r l) :
    r = inf (Set.range σ) (garside n) W := by
  have hs := summitHyp n hn
  exact le_antisymm (hs.le_inf_iff.2 h.zpow_inv_mul_mem) (h.2.1 _ (hs.inf_mem W))

/-- A braid has at most one left-greedy normal form. -/
theorem unique {r' : ℤ} {l' : List (BraidGroup n)} (h : IsLeftGreedyNormalForm W r l)
    (h' : IsLeftGreedyNormalForm W r' l') : r = r' ∧ l = l' := by
  have hr : r = r' :=
    le_antisymm (h'.2.1 r h.zpow_inv_mul_mem) (h.2.1 r' h'.zpow_inv_mul_mem)
  subst hr
  refine ⟨rfl, ?_⟩
  have hprod : l'.prod = l.prod := mul_left_cancel (h'.1.symm.trans h.1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd h (not_of_le_one (by norm_num))
    · exact ⟨m, rfl⟩
  obtain ⟨L, -, hL⟩ := existsUnique_greedy_of_mem m h.prod_mem
  rw [hL l ⟨h.2.2.1, rfl, fun l'' hl'' hp => h.2.2.2.1 l'' hl'' hp, h.2.2.2.2⟩,
    hL l' ⟨h'.2.2.1, hprod, fun l'' hl'' hp => h'.2.2.2.1 l'' hl'' (hp.trans hprod.symm),
      h'.2.2.2.2⟩]

/-- The exponent sum of a braid is the exponent of its normal form times the exponent sum of
`Δ`, plus the exponent sum of the positive part. -/
theorem toAdd_exponentSum (h : IsLeftGreedyNormalForm W r l) :
    Multiplicative.toAdd (exponentSum n W) =
      r * Multiplicative.toAdd (exponentSum n (garside n)) +
        Multiplicative.toAdd (exponentSum n l.prod) := by
  conv_lhs => rw [h.1]
  rw [toAdd_exponentSum_mul, toAdd_exponentSum_garside_zpow]

end IsLeftGreedyNormalForm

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

/-- On at least two strands every braid has exactly one left-greedy normal form. -/
theorem existsUnique_isLeftGreedyNormalForm (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃! p : ℤ × List (BraidGroup n), IsLeftGreedyNormalForm W p.1 p.2 := by
  obtain ⟨⟨u, l⟩, hul, -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm W
  refine ⟨(u, l), isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul, ?_⟩
  rintro ⟨u', l'⟩ h'
  obtain ⟨rfl, rfl⟩ := h'.unique (isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul)
  rfl

/-- On at least two strands the left-greedy normal form is the left-canonical form for the
Artin generators and `Δ`. -/
theorem isLeftGreedyNormalForm_iff_isLeftCanonicalForm (hn : 2 ≤ n) (W : BraidGroup n) (r : ℤ)
    (l : List (BraidGroup n)) :
    IsLeftGreedyNormalForm W r l ↔ IsLeftCanonicalForm (Set.range σ) (garside n) W r l := by
  refine ⟨fun h => ?_, isLeftGreedyNormalForm_of_isLeftCanonicalForm hn⟩
  obtain ⟨⟨u, l'⟩, hul, -⟩ := (summitHyp n hn).existsUnique_isLeftCanonicalForm W
  obtain ⟨rfl, rfl⟩ := h.unique (isLeftGreedyNormalForm_of_isLeftCanonicalForm hn hul)
  exact hul

/-- The normal form shows the infimum, the supremum and the canonical length of the braid. -/
theorem IsLeftGreedyNormalForm.inf_sup_canonicalLength (hn : 2 ≤ n) {W : BraidGroup n} {r : ℤ}
    {l : List (BraidGroup n)} (h : IsLeftGreedyNormalForm W r l) :
    inf (Set.range σ) (garside n) W = r ∧ sup (Set.range σ) (garside n) W = r + l.length ∧
      canonicalLength (Set.range σ) (garside n) W = l.length := by
  have hs := summitHyp n hn
  have hc := (isLeftGreedyNormalForm_iff_isLeftCanonicalForm hn W r l).1 h
  exact ⟨hs.inf_eq_of_isLeftCanonicalForm hc, hs.sup_eq_of_isLeftCanonicalForm hc,
    hs.canonicalLength_eq_of_isLeftCanonicalForm hc⟩

/-! ### Exponent sums -/

/-- Conjugate braids have the same exponent sum. -/
theorem toAdd_exponentSum_eq_of_isConj {W V : BraidGroup n} (h : IsConj W V) :
    Multiplicative.toAdd (exponentSum n V) = Multiplicative.toAdd (exponentSum n W) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [toAdd_exponentSum_mul, toAdd_exponentSum_mul, toAdd_exponentSum_inv]
  ring

/-- The exponent sum of a product of `k` permutation braids is at most `k` times the exponent
sum of `Δ`. -/
theorem toAdd_exponentSum_prod_le {l : List (BraidGroup n)}
    (hl : ∀ A ∈ l, A ∈ simples (Set.range σ) (garside n)) :
    Multiplicative.toAdd (exponentSum n l.prod) ≤
      l.length * Multiplicative.toAdd (exponentSum n (garside n)) := by
  induction l with
  | nil => simp
  | cons A l ih =>
    have hA := toAdd_exponentSum_nonneg (hl A (List.mem_cons_self ..)).2
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv] at hA
    have := ih fun B hB => hl B (List.mem_cons_of_mem _ hB)
    rw [List.prod_cons, toAdd_exponentSum_mul, List.length_cons]
    push_cast
    linarith

/-! ### Normal forms on three strands -/

/-- The permutations of the two Artin generators on three strands. -/
theorem toPerm_three_σ :
    toPerm 3 (σ 0) = Equiv.swap 0 1 ∧ toPerm 3 (σ 1) = Equiv.swap 1 2 :=
  ⟨toPerm_σ_eq_swap _, toPerm_σ_eq_swap _⟩

/-- On three strands `Δ` is `σ 0 * σ 1 * σ 0`. -/
theorem garside_three_eq : garside 3 = (σ 0 : BraidGroup 3) * σ 1 * σ 0 := by
  have h : garside 3 = (σ 1 : BraidGroup 3) * σ 0 * σ 1 := rfl
  rw [h, ← σ_braid (n := 3) (i := 0) (j := 1) rfl]

/-- On three strands a product of two distinct generators is a permutation braid other than
`1` and `Δ`. -/
theorem three_σ_mul_σ_mem {i j : Fin (3 - 1)} (hij : i ≠ j) :
    (σ i : BraidGroup 3) * σ j ∈ simples (Set.range σ) (garside 3) ∧
      (σ i : BraidGroup 3) * σ j ≠ 1 ∧ (σ i : BraidGroup 3) * σ j ≠ garside 3 := by
  have he : Multiplicative.toAdd (exponentSum 3 ((σ i : BraidGroup 3) * σ j)) = 2 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  refine ⟨σ_mul_σ_mem_simples hij, ?_, ?_⟩
  · intro h
    rw [h, map_one, toAdd_one] at he
    norm_num at he
  · intro h
    rw [h, toAdd_exponentSum_garside] at he
    norm_num at he

/-- On three strands the pair `σ 0`, `σ 0 * σ 1` is left-weighted. -/
theorem three_isLeftWeighted_σ_σ_mul_σ :
    IsLeftWeighted (Set.range σ) (garside 3) (σ 0 : BraidGroup 3) (σ 0 * σ 1) := by
  refine isLeftWeighted_of_perm 2 (σ_mem_simples _) (three_σ_mul_σ_mem (by decide)).1 ?_
  intro j
  rw [map_mul, toPerm_three_σ.1, toPerm_three_σ.2]
  revert j
  decide

/-- On three strands the pair `σ 0 * σ 1`, `σ 1` is left-weighted. -/
theorem three_isLeftWeighted_σ_mul_σ_σ :
    IsLeftWeighted (Set.range σ) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) (σ 1) := by
  refine isLeftWeighted_of_perm 2 (three_σ_mul_σ_mem (by decide)).1 (σ_mem_simples _) ?_
  intro j
  rw [map_mul, toPerm_three_σ.1, toPerm_three_σ.2]
  revert j
  decide

/-- On three strands the pair `σ 0 * σ 1`, `σ 1 * σ 0` is left-weighted. -/
theorem three_isLeftWeighted_σ_mul_σ_σ_mul_σ :
    IsLeftWeighted (Set.range σ) (garside 3) ((σ 0 : BraidGroup 3) * σ 1) (σ 1 * σ 0) := by
  refine isLeftWeighted_of_perm 2 (three_σ_mul_σ_mem (by decide)).1
    (three_σ_mul_σ_mem (by decide)).1 ?_
  intro j
  rw [map_mul, map_mul, toPerm_three_σ.1, toPerm_three_σ.2]
  revert j
  decide

/-- On three strands the braid `σ 0 * σ 0 * σ 1` has the exponent `0` and the two factors
`σ 0`, `σ 0 * σ 1`. -/
theorem three_isLeftGreedyNormalForm_σ_σ_σ :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 0 * σ 1) 0 [σ 0, σ 0 * σ 1] := by
  refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside le_rfl _⟩
    · exact three_σ_mul_σ_mem (by decide)
  · exact List.isChain_cons_cons.2 ⟨three_isLeftWeighted_σ_σ_mul_σ, List.isChain_singleton _⟩
  · simp only [zpow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- On three strands `Δ` is conjugate to `σ 0 * σ 0 * σ 1`. -/
theorem three_isConj_garside : IsConj (garside 3) ((σ 0 : BraidGroup 3) * σ 0 * σ 1) := by
  refine isConj_iff.2 ⟨σ 0, ?_⟩
  rw [garside_three_eq]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- On three strands the braid `σ 0 * σ 0 * σ 1 * σ 1` has the exponent `0` and the three
factors `σ 0`, `σ 0 * σ 1`, `σ 1`. -/
theorem three_isLeftGreedyNormalForm_σ_σ_σ_σ :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) 0
      [σ 0, σ 0 * σ 1, σ 1] := by
  refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside le_rfl _⟩
    · exact three_σ_mul_σ_mem (by decide)
    · exact ⟨σ_mem_simples _, σ_ne_one _, σ_ne_garside le_rfl _⟩
  · exact List.isChain_cons_cons.2 ⟨three_isLeftWeighted_σ_σ_mul_σ,
      List.isChain_cons_cons.2 ⟨three_isLeftWeighted_σ_mul_σ_σ, List.isChain_singleton _⟩⟩
  · simp only [zpow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- On three strands the braid `σ 0 * σ 1 * σ 1 * σ 0` has the exponent `0` and the two factors
`σ 0 * σ 1`, `σ 1 * σ 0`. -/
theorem three_isLeftGreedyNormalForm_σ_σ_σ_σ' :
    IsLeftGreedyNormalForm ((σ 0 : BraidGroup 3) * σ 1 * σ 1 * σ 0) 0
      [σ 0 * σ 1, σ 1 * σ 0] := by
  refine isLeftGreedyNormalForm_of_isLeftCanonicalForm (by norm_num) ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact three_σ_mul_σ_mem (by decide)
    · exact three_σ_mul_σ_mem (by decide)
  · exact List.isChain_cons_cons.2
      ⟨three_isLeftWeighted_σ_mul_σ_σ_mul_σ, List.isChain_singleton _⟩
  · simp only [zpow_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- On three strands the braids `σ 0 * σ 0 * σ 1 * σ 1` and `σ 0 * σ 1 * σ 1 * σ 0` are
conjugate. -/
theorem three_isConj_σ_σ_σ_σ :
    IsConj ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) (σ 0 * σ 1 * σ 1 * σ 0) := by
  refine isConj_iff.2 ⟨(σ 0)⁻¹, ?_⟩
  simp only [mul_assoc, inv_inv, inv_mul_cancel_left]

/-- In the conjugacy class of `σ 0 * σ 0 * σ 1 * σ 1` on three strands every normal form has an
exponent at most `0` and at least two factors. -/
theorem three_le_of_isConj_σ_σ_σ_σ {V : BraidGroup 3} {r : ℤ} {l : List (BraidGroup 3)}
    (hV : IsConj ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) V)
    (h : IsLeftGreedyNormalForm V r l) : r ≤ 0 ∧ 2 ≤ l.length := by
  have heV : Multiplicative.toAdd (exponentSum 3 V) = 4 := by
    rw [toAdd_exponentSum_eq_of_isConj hV]
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ]
    norm_num
  have hΔ : Multiplicative.toAdd (exponentSum 3 (garside 3)) = 3 := by
    rw [toAdd_exponentSum_garside]
    norm_num
  have he := h.toAdd_exponentSum
  rw [heV, hΔ] at he
  have h0 := toAdd_exponentSum_nonneg h.prod_mem
  have hle := toAdd_exponentSum_prod_le h.2.2.1
  rw [hΔ] at hle
  have hr : r ≤ 0 := by
    by_contra hr
    have hr1 : r = 1 := by omega
    subst hr1
    have h1 : Multiplicative.toAdd (exponentSum 3 l.prod) = 1 := by omega
    obtain ⟨j, hj⟩ := mem_range_σ_of_exponentSum_eq_one h.prod_mem h1
    have hW : toPerm 3 ((σ 0 : BraidGroup 3) * σ 0 * σ 1 * σ 1) = 1 := by
      rw [map_mul, map_mul, map_mul, toPerm_three_σ.1, toPerm_three_σ.2]
      decide
    have hperm : toPerm 3 V = 1 := by
      obtain ⟨c, rfl⟩ := isConj_iff.1 hV
      rw [map_mul, map_mul, hW, mul_one, map_inv, mul_inv_cancel]
    have hV' := h.1
    rw [zpow_one, ← hj, garside_three_eq] at hV'
    rw [hV', map_mul, map_mul, map_mul, toPerm_three_σ.1, toPerm_three_σ.2] at hperm
    fin_cases j
    · rw [show (σ (⟨0, by norm_num⟩ : Fin (3 - 1)) : BraidGroup 3) = σ 0 from rfl,
        toPerm_three_σ.1] at hperm
      exact absurd hperm (by decide)
    · rw [show (σ (⟨1, by norm_num⟩ : Fin (3 - 1)) : BraidGroup 3) = σ 1 from rfl,
        toPerm_three_σ.2] at hperm
      exact absurd hperm (by decide)
  refine ⟨hr, ?_⟩
  have : (4 : ℤ) ≤ l.length * 3 := by nlinarith
  omega

end Braid
