import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.ColoredJones.StateSumMultisum

/-!
# The action of a braid on Verma modules

The coefficients of the braiding operators `B₊(n₁, n₂)` and `B₋(n₁, n₂)` of the coloured Jones
function make sense for all labels, and then give the action of a braid word on the tensor
product of the Verma modules of the colours, `ColoredJones.vermaTau`.  This file shows that the
action preserves the sum of the labels, that it descends to the operator `ColoredJones.tau` of
the finite-dimensional modules, and that it depends only on the braid of the word.

The last fact is reduced to the finite-dimensional modules.  Every coefficient depends on a
colour `n` only through powers of `T` whose exponents are linear in `n`.  After reduction of
the exponents modulo `r`, the entries for the colours `n` are therefore the entries for the
colours `n + r j`, and for large `j` the latter are entries of `ColoredJones.tau`, which
depend only on the braid.  A Laurent polynomial is determined by its reductions modulo all `r`.

## Main results

* `ColoredJones.vermaTau_eq_zero_of_sum_ne`: the action preserves the sum of the labels.
* `ColoredJones.vermaTau_eq_tau_of_mem`: towards a label tuple of the target of `τ(w)`, the
  entries of the action on Verma modules are those of `τ(w)`.
* `ColoredJones.vermaTau_congr`: the action on Verma modules depends only on the braid.
* `ColoredJones.quantumTraceB_congr`: the quantum trace depends only on the braid.
* `ColoredJones.quantumTraceB_eq_sum_vermaTau`: the quantum trace is the sum of the
  diagonal entries of the action on Verma modules times those of `K⁻¹`.
-/

open LaurentPolynomial

namespace ColoredJones

variable {m : ℕ}

/-! ### Weights -/

/-- The operator of a letter preserves the sum of the labels, for arbitrary label tuples: its
entry between two tuples with different sums is zero. -/
theorem letterEntry_eq_zero_of_sum_ne (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (h : ∑ i, a i ≠ ∑ i, b i) : letterEntry g n a b = 0 := by
  obtain ⟨i, s⟩ := g
  by_contra hne
  apply h
  have hrest : ∀ j : Fin m, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j := by
    by_contra hrest
    exact hne (if_neg hrest)
  have hlr : rightStrand i ≠ leftStrand i := (leftStrand_ne_rightStrand i).symm
  have hpair : b (leftStrand i) + b (rightStrand i) = a (leftStrand i) + a (rightStrand i) := by
    by_contra hpair
    apply hne
    rw [letterEntry, if_pos hrest]
    cases s
    · exact if_neg fun hc => hpair hc.2
    · exact if_neg fun hc => hpair hc.2
  have hsplit : ∀ f : Fin m → ℕ, ∑ j, f j = f (leftStrand i) + f (rightStrand i) +
      ∑ j ∈ (Finset.univ.erase (leftStrand i)).erase (rightStrand i), f j := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (leftStrand i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlr, Finset.mem_univ _⟩), add_assoc]
  rw [hsplit a, hsplit b, hpair]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hj
  exact (hrest j hj.2.1 hj.1).symm

/-- The action of a braid word on Verma modules preserves the sum of the labels: its entry
between two label tuples with different sums is zero. -/
theorem vermaTau_eq_zero_of_sum_ne (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (h : ∑ i, a i ≠ ∑ i, b i) : vermaTau w n a b = 0 := by
  induction w generalizing b with
  | nil =>
    rw [vermaTau, if_neg]
    rintro rfl
    exact h rfl
  | cons g w ih =>
    rw [vermaTau]
    refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
    by_cases hc : ∑ i, a i = ∑ i, c i
    · rw [letterEntry_eq_zero_of_sum_ne g _ c b (hc ▸ h), mul_zero]
    · rw [ih c hc, zero_mul]

/-- The sum over all label tuples in the action of a word on Verma modules is a finite sum: it
may be taken over any finite set that contains the tuples with the sum of the labels of `a`. -/
theorem vermaTau_cons_eq_sum (g : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) (s : Finset (Fin m → ℕ))
    (hs : ∀ c : Fin m → ℕ, ∑ i, c i = ∑ i, a i → c ∈ s) :
    vermaTau (g :: w) n a b =
      ∑ c ∈ s, vermaTau w n a c * letterEntry g (colourAfter w n) c b := by
  rw [vermaTau]
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  rw [Function.mem_support] at hc
  refine Finset.mem_coe.2 (hs c ?_)
  by_contra hne
  exact hc (by rw [vermaTau_eq_zero_of_sum_ne w n a c (Ne.symm hne), zero_mul])

/-- A label tuple whose labels have the sum `S` has all its labels in `0, …, S`. -/
theorem mem_piFinset_range_of_sum_eq {c : Fin m → ℕ} {S : ℕ} (h : ∑ i, c i = S) :
    c ∈ Fintype.piFinset fun _ : Fin m => Finset.range (S + 1) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff, ← h]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-! ### The finite-dimensional modules are quotients of the Verma modules -/

/-- The product `{M}_k` vanishes for `0 ≤ M < k`: its factor of index `M` is `{0} = 0`. -/
theorem braceProduct_natCast_eq_zero {M k : ℕ} (h : M < k) : braceProduct (M : ℤ) k = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.2 h) ?_
  rw [sub_self, mul_zero, neg_zero, sub_self]

/-- The entry of `B₊(n₁, n₂)` from `e_a ⊗ e_b` with `a ≥ n₁` to `e_c ⊗ e_d` with `d < n₁`
vanishes. -/
theorem crossingPlus_eq_zero_of_colour_le {n₁ n₂ a b c d : ℕ} (ha : n₁ ≤ a) (hd : d < n₁) :
    crossingPlus n₁ n₂ a b c d = 0 := by
  rw [crossingPlus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hk : (n₁ : ℤ) - 1 + ((c - b : ℕ) : ℤ) - (a : ℤ) = ((n₁ - 1 - d : ℕ) : ℤ) := by omega
    rw [coeffPlus, hk, braceProduct_natCast_eq_zero (by omega), mul_zero]
  · rfl

/-- The entry of `B₋(n₁, n₂)` from `e_a ⊗ e_b` with `b ≥ n₂` to `e_c ⊗ e_d` with `c < n₂`
vanishes. -/
theorem crossingMinus_eq_zero_of_colour_le {n₁ n₂ a b c d : ℕ} (hb : n₂ ≤ b) (hc : c < n₂) :
    crossingMinus n₁ n₂ a b c d = 0 := by
  rw [crossingMinus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hk : (n₂ : ℤ) - 1 + ((b - c : ℕ) : ℤ) - (b : ℤ) = ((n₂ - 1 - c : ℕ) : ℤ) := by omega
    rw [coeffMinus, hk, braceProduct_natCast_eq_zero (by omega), mul_zero]
  · rfl

/-- The operator of a letter on Verma modules preserves the span of the basis vectors that
vanish in the finite-dimensional modules: its entry from a label tuple `c` that is not below
the colours `N` to a label tuple `b` below the exchanged colours is zero. -/
theorem letterEntry_eq_zero_of_notMem_states (g : Fin (m - 1) × Bool) (N c b : Fin m → ℕ)
    (hb : b ∈ states (N ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)))
    (hc : c ∉ states N) : letterEntry g N c b = 0 := by
  obtain ⟨i, s⟩ := g
  rw [mem_states_iff] at hb hc
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  have hbl : b (leftStrand i) < N (rightStrand i) := by
    simpa using hb (leftStrand i)
  have hbr : b (rightStrand i) < N (leftStrand i) := by
    simpa using hb (rightStrand i)
  rw [letterEntry]
  dsimp only
  by_cases hrest : ∀ j : Fin m, j ≠ leftStrand i → j ≠ rightStrand i → b j = c j
  · rw [if_pos hrest]
    by_cases hjl : j = leftStrand i
    · rw [hjl] at hj
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [crossingMinus, if_neg]
        omega
      · simp only [↓reduceIte]
        exact crossingPlus_eq_zero_of_colour_le hj hbr
    · by_cases hjr : j = rightStrand i
      · rw [hjr] at hj
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact crossingMinus_eq_zero_of_colour_le hj hbl
        · simp only [↓reduceIte]
          rw [crossingPlus, if_neg]
          omega
      · have h1 := hb j
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjl hjr, hrest j hjl hjr] at h1
        omega
  · rw [if_neg hrest]

/-- **The action on Verma modules descends to the finite-dimensional modules.**  The entry of
the action of a braid word on Verma modules from any label tuple `a` to a label tuple `b` below
the colours at the end of the word is the entry of the operator `τ(w)`. -/
theorem vermaTau_eq_tau_of_mem (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter w n)) : vermaTau w n a b = tau w n a b := by
  induction w generalizing b with
  | nil => rw [vermaTau, tau]
  | cons g w ih =>
    rw [vermaTau, tau]
    rw [finsum_eq_sum_of_support_subset (s := states (colourAfter w n))]
    · exact Finset.sum_congr rfl fun c hc => by rw [ih c hc]
    · intro c hc
      rw [Function.mem_support] at hc
      by_contra hnot
      exact hc (by rw [letterEntry_eq_zero_of_notMem_states g _ c b hb
        (fun h => hnot (Finset.mem_coe.2 h)), mul_zero])

/-- **Large colours.**  When every colour is above the sum of the labels of `a`, the Verma
modules are not seen: the entries of the action of a braid word on Verma modules from `a` are
the entries of the operator `τ(w)`. -/
theorem vermaTau_eq_tau_of_sum_lt (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (h : ∀ i, ∑ j, a j < n i) : vermaTau w n a b = tau w n a b := by
  induction w generalizing b with
  | nil => rw [vermaTau, tau]
  | cons g w ih =>
    rw [vermaTau, tau]
    rw [finsum_eq_sum_of_support_subset (s := states (colourAfter w n))]
    · exact Finset.sum_congr rfl fun c _ => by rw [ih c]
    · intro c hc
      rw [Function.mem_support] at hc
      rw [Finset.mem_coe, mem_states_iff]
      intro i
      obtain ⟨i', hi'⟩ := colourAfter_apply_exists w n i
      have hsum : ∑ j, a j = ∑ j, c j := by
        by_contra hne
        exact hc (by rw [vermaTau_eq_zero_of_sum_ne w n a c hne, zero_mul])
      have hle : c i ≤ ∑ j, c j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hi']
      have := h i'
      omega

/-! ### Reduction of the exponents modulo `r` -/

/-- Reduction of the exponents of a Laurent polynomial modulo `r`: the ring homomorphism from
`ℤ[T;T⁻¹]` to the group ring of `ℤ/r` that sends `T ^ k` to the class of `k`. -/
noncomputable def reduceExponents (r : ℕ) : LaurentPolynomial ℤ →+* AddMonoidAlgebra ℤ (ZMod r) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (Int.castAddHom (ZMod r))

/-- Reduction modulo `r` does not see a multiple of `r` in an exponent. -/
theorem reduceExponents_T_congr {r : ℕ} {k k' : ℤ} (h : (r : ℤ) ∣ k' - k) :
    reduceExponents r (T k') = reduceExponents r (T k) := by
  have hk : ((k' : ℤ) : ZMod r) = ((k : ℤ) : ZMod r) := by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have hT : ∀ j : ℤ, reduceExponents r (T j) =
      AddMonoidAlgebra.single ((j : ℤ) : ZMod r) (1 : ℤ) := fun j =>
    AddMonoidAlgebra.mapDomain_single
  rw [hT, hT, hk]

/-- Two Laurent polynomials that agree after reduction of the exponents modulo every `r ≥ 1` are
equal: a large `r` keeps the exponents of both apart. -/
theorem eq_of_forall_reduceExponents_eq {f g : LaurentPolynomial ℤ}
    (h : ∀ r : ℕ, 0 < r → reduceExponents r f = reduceExponents r g) : f = g := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ k ∈ f.coeff.support ∪ g.coeff.support, k.natAbs ≤ B :=
    ⟨(f.coeff.support ∪ g.coeff.support).sup Int.natAbs,
      fun k hk => Finset.le_sup (f := Int.natAbs) hk⟩
  have hinj : Set.InjOn (Int.castAddHom (ZMod (2 * B + 1)))
      ((f.coeff.support ∪ g.coeff.support : Finset ℤ) : Set ℤ) := by
    intro x hx y hy hxy
    have hx' := hB x hx
    have hy' := hB y hy
    have hd : ((2 * B + 1 : ℕ) : ℤ) ∣ x - y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact hxy
    have hlt : |x - y| < ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      rw [abs_lt]
      omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  have hf : f.coeff ∈ {w : ℤ →₀ ℤ | (w.support : Set ℤ) ⊆
      ((f.coeff.support ∪ g.coeff.support : Finset ℤ) : Set ℤ)} :=
    Finset.coe_subset.2 Finset.subset_union_left
  have hg : g.coeff ∈ {w : ℤ →₀ ℤ | (w.support : Set ℤ) ⊆
      ((f.coeff.support ∪ g.coeff.support : Finset ℤ) : Set ℤ)} :=
    Finset.coe_subset.2 Finset.subset_union_right
  exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn _ hinj hf hg
    (congrArg AddMonoidAlgebra.coeff (h (2 * B + 1) (Nat.succ_pos _))))

/-- The product `{x}_k` after reduction modulo `r` depends only on the class of `x` modulo
`r`. -/
theorem reduceExponents_braceProduct_congr {r : ℕ} {x x' : ℤ} (h : (r : ℤ) ∣ x' - x) (k : ℕ) :
    reduceExponents r (braceProduct x' k) = reduceExponents r (braceProduct x k) := by
  obtain ⟨y, hy⟩ := h
  unfold braceProduct
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_sub,
    reduceExponents_T_congr (k' := 2 * (x' - i)) (k := 2 * (x - i)) ⟨2 * y, by linarith⟩,
    reduceExponents_T_congr (k' := -(2 * (x' - i))) (k := -(2 * (x - i)))
      ⟨-(2 * y), by linarith⟩]

/-- The coefficients `f₊` after reduction modulo `r` depend only on the classes of the two
colours modulo `r`. -/
theorem reduceExponents_coeffPlus_congr {r : ℕ} {n₁ n₂ n₁' n₂' : ℕ}
    (h₁ : (r : ℤ) ∣ (n₁' : ℤ) - n₁) (h₂ : (r : ℤ) ∣ (n₂' : ℤ) - n₂) (a b k : ℕ) :
    reduceExponents r (coeffPlus n₁' n₂' a b k) = reduceExponents r (coeffPlus n₁ n₂ a b k) := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  have e₁ : (n₁' : ℤ) = n₁ + r * y₁ := by linarith
  have e₂ : (n₂' : ℤ) = n₂ + r * y₂ := by linarith
  unfold coeffPlus
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    reduceExponents_braceProduct_congr (x' := (n₁' : ℤ) - 1 + k - a)
      (x := (n₁ : ℤ) - 1 + k - a) ⟨y₁, by linarith⟩,
    reduceExponents_T_congr
      (k' := -(((n₁' : ℤ) - 1 - 2 * a) * ((n₂' : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)))
      (k := -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)))
      ⟨-(y₁ * ((n₂ : ℤ) - 1 - 2 * b) + y₂ * ((n₁ : ℤ) - 1 - 2 * a) + r * y₁ * y₂), by
        rw [e₁, e₂]
        ring⟩]

/-- The coefficients `f₋` after reduction modulo `r` depend only on the classes of the two
colours modulo `r`. -/
theorem reduceExponents_coeffMinus_congr {r : ℕ} {n₁ n₂ n₁' n₂' : ℕ}
    (h₁ : (r : ℤ) ∣ (n₁' : ℤ) - n₁) (h₂ : (r : ℤ) ∣ (n₂' : ℤ) - n₂) (a b k : ℕ) :
    reduceExponents r (coeffMinus n₁' n₂' a b k) =
      reduceExponents r (coeffMinus n₁ n₂ a b k) := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  have e₁ : (n₁' : ℤ) = n₁ + r * y₁ := by linarith
  have e₂ : (n₂' : ℤ) = n₂ + r * y₂ := by linarith
  unfold coeffMinus
  rw [map_mul, map_mul, map_mul, map_mul,
    reduceExponents_braceProduct_congr (x' := (n₂' : ℤ) - 1 + k - b)
      (x := (n₂ : ℤ) - 1 + k - b) ⟨y₂, by linarith⟩,
    reduceExponents_T_congr
      (k' := ((n₁' : ℤ) - 1 - 2 * a - 2 * k) * ((n₂' : ℤ) - 1 - 2 * b + 2 * k) +
        k * ((k : ℤ) - 1))
      (k := ((n₁ : ℤ) - 1 - 2 * a - 2 * k) * ((n₂ : ℤ) - 1 - 2 * b + 2 * k) +
        k * ((k : ℤ) - 1))
      ⟨y₁ * ((n₂ : ℤ) - 1 - 2 * b + 2 * k) + y₂ * ((n₁ : ℤ) - 1 - 2 * a - 2 * k) +
        r * y₁ * y₂, by
        rw [e₁, e₂]
        ring⟩]

/-- The entries of the operator of a letter after reduction modulo `r` depend only on the
classes of the colours modulo `r`. -/
theorem reduceExponents_letterEntry_congr {r : ℕ} {n n' : Fin m → ℕ}
    (h : ∀ i, (r : ℤ) ∣ (n' i : ℤ) - n i) (g : Fin (m - 1) × Bool) (a b : Fin m → ℕ) :
    reduceExponents r (letterEntry g n' a b) = reduceExponents r (letterEntry g n a b) := by
  obtain ⟨i, s⟩ := g
  unfold letterEntry
  dsimp only
  by_cases h1 : ∀ j : Fin m, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j
  · rw [if_pos h1, if_pos h1]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold crossingMinus
      by_cases h2 : b (leftStrand i) ≤ a (rightStrand i) ∧
          b (leftStrand i) + b (rightStrand i) = a (leftStrand i) + a (rightStrand i)
      · rw [if_pos h2, if_pos h2]
        exact reduceExponents_coeffMinus_congr (h _) (h _) _ _ _
      · rw [if_neg h2, if_neg h2]
    · simp only [↓reduceIte]
      unfold crossingPlus
      by_cases h2 : a (rightStrand i) ≤ b (leftStrand i) ∧
          b (leftStrand i) + b (rightStrand i) = a (leftStrand i) + a (rightStrand i)
      · rw [if_pos h2, if_pos h2]
        exact reduceExponents_coeffPlus_congr (h _) (h _) _ _ _
      · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-- The entries of the action of a braid word on Verma modules after reduction modulo `r`
depend only on the classes of the colours modulo `r`. -/
theorem reduceExponents_vermaTau_congr {r : ℕ} {n n' : Fin m → ℕ}
    (h : ∀ i, (r : ℤ) ∣ (n' i : ℤ) - n i) (w : List (Fin (m - 1) × Bool)) (a b : Fin m → ℕ) :
    reduceExponents r (vermaTau w n' a b) = reduceExponents r (vermaTau w n a b) := by
  induction w generalizing b with
  | nil => rw [vermaTau, vermaTau]
  | cons g w ih =>
    have hs : ∀ c : Fin m → ℕ, ∑ i, c i = ∑ i, a i →
        c ∈ Fintype.piFinset fun _ : Fin m => Finset.range (∑ i, a i + 1) :=
      fun c hc => mem_piFinset_range_of_sum_eq hc
    have hcol : ∀ i, (r : ℤ) ∣ ((colourAfter w n' i : ℕ) : ℤ) - (colourAfter w n i : ℕ) := by
      intro i
      rw [colourAfter_eq_comp_toPerm w n', colourAfter_eq_comp_toPerm w n]
      exact h _
    rw [vermaTau_cons_eq_sum g w n' a b _ hs, vermaTau_cons_eq_sum g w n a b _ hs, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, ih c, reduceExponents_letterEntry_congr hcol]

/-! ### The action depends only on the braid -/

/-- **The action of a braid word on Verma modules depends only on the braid**: two words that
represent the same element of the braid group have the same entries, for all colours and all
label tuples. -/
theorem vermaTau_congr {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n a b : Fin m → ℕ) : vermaTau w n a b = vermaTau w' n a b := by
  by_cases hab : ∑ i, a i = ∑ i, b i
  · refine eq_of_forall_reduceExponents_eq fun r hr => ?_
    have hdiv : ∀ i, (r : ℤ) ∣ ((n i + r * (∑ j, a j + 1) : ℕ) : ℤ) - n i := by
      intro i
      exact ⟨((∑ j, a j + 1 : ℕ) : ℤ), by push_cast; ring⟩
    have hlt : ∀ i, ∑ j, a j < n i + r * (∑ j, a j + 1) := by
      intro i
      have : ∑ j, a j + 1 ≤ r * (∑ j, a j + 1) := Nat.le_mul_of_pos_left _ hr
      omega
    rw [← reduceExponents_vermaTau_congr hdiv w, ← reduceExponents_vermaTau_congr hdiv w',
      vermaTau_eq_tau_of_sum_lt w _ a b hlt, vermaTau_eq_tau_of_sum_lt w' _ a b hlt]
    have ha : a ∈ states fun i => n i + r * (∑ j, a j + 1) := by
      rw [mem_states_iff]
      intro i
      have hle : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hlt i
      omega
    have hb : b ∈ states (colourAfter w fun i => n i + r * (∑ j, a j + 1)) := by
      rw [mem_states_iff]
      intro i
      obtain ⟨i', hi'⟩ := colourAfter_apply_exists w (fun i => n i + r * (∑ j, a j + 1)) i
      have hle : b i ≤ ∑ j, b j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hlt i'
      rw [hi']
      omega
    rw [tau_congr h _ a b ha hb]
  · rw [vermaTau_eq_zero_of_sum_ne w n a b hab, vermaTau_eq_zero_of_sum_ne w' n a b hab]

/-! ### The quantum trace -/

/-- **The quantum trace as a sum over the Verma modules**: it is the sum, over the label tuples
`a` below the colours, of the diagonal entries of the action of the braid word on Verma modules
times the entries of `K⁻¹`; the entries of `τ(w)` are entries of that action. -/
theorem quantumTraceB_eq_sum_vermaTau (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    quantumTraceB w n = ∑ a ∈ states n,
      vermaTau w n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  unfold quantumTraceB
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [vermaTau_eq_tau_of_mem w n a a h]
  · rfl

/-- **The quantum trace depends only on the braid**, for arbitrary colours of the strands: two
words that represent the same element of the braid group have the same quantum trace. -/
theorem quantumTraceB_congr {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (n : Fin m → ℕ) : quantumTraceB w n = quantumTraceB w' n := by
  rw [quantumTraceB_eq_sum_vermaTau, quantumTraceB_eq_sum_vermaTau]
  exact Finset.sum_congr rfl fun a _ => by rw [vermaTau_congr h n a a]

end ColoredJones
