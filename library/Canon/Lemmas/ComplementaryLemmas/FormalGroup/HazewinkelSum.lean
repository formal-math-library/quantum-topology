import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelSeq
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.MultiIndex
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Order.Interval.Set.Infinite

/-!
# The decompositions `n = q₁ ⋯ q_t d`

The coefficient `a_n` of Hazewinkel's universal logarithm is a sum over the decompositions
`n = q₁ ⋯ q_t d` of a multi-index, with prime powers `qᵢ` and `d ∈ D`. They are finite in number,
and those whose first prime power is a power of `p` come from the decompositions of the `n / p ^ i`.
-/

noncomputable section

open Finset

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

variable {m : ℕ}

/-- The decompositions `n = q₁ ⋯ q_t d` with prime powers `qᵢ` and `d ∈ D`. -/
def decompositions (n : Fin m →₀ ℕ) : Set (List ℕ × (Fin m →₀ ℕ)) :=
  {x | (∀ q ∈ x.1, IsPrimePow q) ∧ x.2 ∈ Finsupp.nonPrimePowerIndices (Fin m) ∧
    x.1.prod • x.2 = n}

/-- A list of numbers `≥ 2` has product at least `1`. -/
theorem one_le_prod {l : List ℕ} (hl : ∀ q ∈ l, 2 ≤ q) : 1 ≤ l.prod :=
  Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have := hl 0 (List.prod_eq_zero_iff.1 h)
    omega

/-- There are finitely many lists of numbers `≥ 2` with bounded product. -/
theorem finite_lists (N : ℕ) : {l : List ℕ | (∀ q ∈ l, 2 ≤ q) ∧ l.prod ≤ N}.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_empty).subset fun l hl ↦ ?_
    have := one_le_prod hl.1
    have := hl.2
    omega
  | succ N ih =>
    refine ((Set.finite_singleton []).union ((Set.finite_Iic (N + 1)).biUnion fun q _ ↦
      ih.image (List.cons q))).subset fun l hl ↦ ?_
    rcases l with _ | ⟨q, l⟩
    · exact Or.inl rfl
    · have hl1 : ∀ x ∈ l, 2 ≤ x := fun x hx ↦ hl.1 x (List.mem_cons_of_mem q hx)
      have h1 := one_le_prod hl1
      have hq := hl.1 q List.mem_cons_self
      have h2 := hl.2
      rw [List.prod_cons] at h2
      refine Or.inr (Set.mem_biUnion (x := q) ?_ ⟨l, ⟨hl1, ?_⟩, rfl⟩)
      · exact (Nat.le_mul_of_pos_right q h1).trans h2
      · nlinarith

/-- A multi-index has finitely many decompositions. -/
theorem finite_decompositions (n : Fin m →₀ ℕ) : (decompositions n).Finite := by
  refine ((finite_lists n.degree).prod (Set.finite_Iic n)).subset ?_
  rintro ⟨l, d⟩ ⟨hl, hd, rfl⟩
  have hl2 : ∀ q ∈ l, 2 ≤ q := fun q hq ↦ (hl q hq).two_le
  have h1 := one_le_prod hl2
  have hd1 : 1 ≤ d.degree :=
    Nat.one_le_iff_ne_zero.2 fun h ↦ hd.1 ((Finsupp.degree_eq_zero_iff d).1 h)
  refine ⟨⟨hl2, ?_⟩, ?_⟩
  · rw [map_nsmul, smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ hd1
  · intro j
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ h1

/-- The decompositions whose first prime power is not a power of `p`. -/
def rest (p : ℕ) (n : Fin m →₀ ℕ) : Set (List ℕ × (Fin m →₀ ℕ)) :=
  {x ∈ decompositions n | ∀ q l, x.1 = q :: l → q.minFac ≠ p}

/-- The decompositions of `n` whose first prime power is `p ^ (i + 1)` come from those of
`n / p ^ (i + 1)`. -/
theorem decompositions_eq {p : ℕ} (hp : p.Prime) (n : Fin m →₀ ℕ) :
    decompositions n = rest p n ∪
      ⋃ i ∈ (↑((range n.degree).filter fun i ↦ ∀ j, p ^ (i + 1) ∣ n j) : Set ℕ),
        (fun x : List ℕ × (Fin m →₀ ℕ) ↦ (p ^ (i + 1) :: x.1, x.2)) ''
          decompositions (quot (p ^ (i + 1)) n) := by
  ext ⟨l, d⟩
  constructor
  · intro h
    by_cases hr : ∀ q l', l = q :: l' → q.minFac ≠ p
    · exact Or.inl ⟨h, hr⟩
    push Not at hr
    obtain ⟨q, l', rfl, hq⟩ := hr
    obtain ⟨hl, hd, rfl⟩ := h
    have hqp := hl q List.mem_cons_self
    have hl2 : ∀ x ∈ l', 2 ≤ x := fun x hx ↦ (hl x (List.mem_cons_of_mem q hx)).two_le
    obtain ⟨i, hi⟩ : ∃ i, q = p ^ (i + 1) := by
      have h1 := hqp.minFac_pow_factorization_eq
      rw [hq] at h1
      rcases h2 : q.factorization p with _ | i
      · rw [h2, pow_zero] at h1
        exact absurd h1.symm hqp.one_lt.ne'
      · exact ⟨i, by rw [← h2, h1]⟩
    have hdvd : ∀ j, p ^ (i + 1) ∣ ((q :: l').prod • d) j := fun j ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, List.prod_cons, hi, mul_assoc]
      exact dvd_mul_right _ _
    have hd1 : 1 ≤ d.degree :=
      Nat.one_le_iff_ne_zero.2 fun h ↦ hd.1 ((Finsupp.degree_eq_zero_iff d).1 h)
    refine Or.inr (Set.mem_biUnion (x := i) ?_ ⟨(l', d), ⟨fun x hx ↦
      hl x (List.mem_cons_of_mem q hx), hd, ?_⟩, by rw [hi]⟩)
    · rw [coe_filter, Set.mem_ofPred_eq, mem_range]
      refine ⟨?_, hdvd⟩
      dsimp only
      rw [map_nsmul, smul_eq_mul, List.prod_cons, hi]
      have h1 := one_le_prod hl2
      have h2 : i + 1 < p ^ (i + 1) := Nat.lt_pow_self hp.one_lt
      have h3 : p ^ (i + 1) * 1 ≤ p ^ (i + 1) * (l'.prod * d.degree) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
      rw [← mul_assoc] at h3
      omega
    · dsimp only
      rw [List.prod_cons, hi, mul_smul, quot_smul (pow_ne_zero _ hp.ne_zero)]
  · rintro (h | h)
    · exact h.1
    · obtain ⟨i, hi, ⟨l', d'⟩, ⟨hl, hd, he⟩, heq⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mem_coe, mem_filter] at hi
      refine ⟨fun x hx ↦ ?_, hd, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hp.isPrimePow.pow i.succ_ne_zero
        · exact hl x hx
      · dsimp only at he ⊢
        rw [List.prod_cons, mul_smul, he, smul_quot hi.2]

/-- A sum over the decompositions of `n`, split by the exponent of `p` in the first prime power. -/
theorem finsum_decompositions {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime)
    (n : Fin m →₀ ℕ) (F : List ℕ × (Fin m →₀ ℕ) → M) :
    ∑ᶠ x ∈ decompositions n, F x = ∑ᶠ x ∈ rest p n, F x +
      ∑ i ∈ (range n.degree).filter fun i ↦ ∀ j, p ^ (i + 1) ∣ n j,
        ∑ᶠ x ∈ decompositions (quot (p ^ (i + 1)) n), F (p ^ (i + 1) :: x.1, x.2) := by
  have hinj (i : ℕ) : Function.Injective
      fun x : List ℕ × (Fin m →₀ ℕ) ↦ (p ^ (i + 1) :: x.1, x.2) := by
    rintro ⟨l, d⟩ ⟨l', d'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (List.cons.inj h1).2 h2
  have hfin (i : ℕ) : ((fun x : List ℕ × (Fin m →₀ ℕ) ↦ (p ^ (i + 1) :: x.1, x.2)) ''
      decompositions (quot (p ^ (i + 1)) n)).Finite := (finite_decompositions _).image _
  rw [decompositions_eq hp n, finsum_mem_union, finsum_mem_biUnion, finsum_mem_coe_finset]
  · exact congrArg _ (sum_congr rfl fun i _ ↦ finsum_mem_image (hinj i).injOn)
  · intro i _ i' _ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    have h1 := (List.cons.inj (Prod.mk.inj h).1).1
    exact hne (Nat.succ_injective (Nat.pow_right_injective hp.two_le h1)).symm
  · exact finite_toSet _
  · exact fun i _ ↦ hfin i
  · refine Set.disjoint_left.2 ?_
    rintro x hx h
    obtain ⟨i, _, y, _, rfl⟩ := Set.mem_iUnion₂.1 h
    exact hx.2 _ _ rfl (hp.pow_minFac i.succ_ne_zero)
  · exact (finite_decompositions n).subset fun x hx ↦ hx.1
  · exact (finite_toSet _).biUnion fun i _ ↦ hfin i

end ComplementaryLemmas.FunctionalEquation
