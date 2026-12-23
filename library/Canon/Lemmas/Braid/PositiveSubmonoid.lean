import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.ExponentSum

/-!
# The submonoid of positive braids

A braid is positive exactly when it is a product of a list of Artin generators. The exponent
sum of such a product is the number of factors, so the exponent sum of a positive braid is not
negative and vanishes only at the trivial braid. Hence inverses of generators are not positive,
a positive braid with a positive inverse is trivial, and for at least two strands the positive
braids form a proper submonoid, although they generate the braid group.
-/

namespace Braid

variable {n : ℕ}

/-- A braid is positive exactly when it is the product of a list of Artin generators. -/
theorem mem_positiveSubmonoid_iff_exists_list {x : BraidGroup n} :
    x ∈ positiveSubmonoid n ↔ ∃ w : List (Fin (n - 1)), x = (w.map BraidGroup.σ).prod := by
  constructor
  · intro hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨[i], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨u, rfl⟩ := ihy
      obtain ⟨v, rfl⟩ := ihz
      exact ⟨u ++ v, by simp⟩
  · rintro ⟨w, rfl⟩
    exact prod_map_σ_mem_positiveSubmonoid w

/-- The braid of a word all of whose letters are generators, none inverted, is the product of
these generators. -/
theorem mk_map_true_eq_prod (w : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (w.map fun i => (i, true))) = (w.map BraidGroup.σ).prod := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    have h : (FreeGroup.mk ((i :: w).map fun i => (i, true)) : FreeGroup (Fin (n - 1))) =
        FreeGroup.of i * FreeGroup.mk (w.map fun i => (i, true)) := rfl
    rw [h, map_mul, ih, BraidGroup.mk_of, List.map_cons, List.prod_cons]

/-- A braid is positive exactly when it is the braid of a word, given by its list of letters,
that has no inverse letter. -/
theorem mem_positiveSubmonoid_iff_exists_word {x : BraidGroup n} :
    x ∈ positiveSubmonoid n ↔
      ∃ w : List (Fin (n - 1)),
        x = BraidGroup.mk n (FreeGroup.mk (w.map fun i => (i, true))) := by
  rw [mem_positiveSubmonoid_iff_exists_list]
  simp only [mk_map_true_eq_prod]

/-- The exponent sum of a product of Artin generators is the number of factors. -/
theorem toAdd_exponentSum_prod_map_σ (w : List (Fin (n - 1))) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (w.map BraidGroup.σ).prod) = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, BraidGroup.toAdd_exponentSum_mul, ih,
      BraidGroup.toAdd_exponentSum_σ, List.length_cons, Nat.cast_succ, add_comm]

/-- The exponent sum of a positive braid is not negative. -/
theorem toAdd_exponentSum_nonneg {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    0 ≤ Multiplicative.toAdd (BraidGroup.exponentSum n x) := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  rw [toAdd_exponentSum_prod_map_σ]
  exact Int.natCast_nonneg _

/-- The only positive braid of exponent sum zero is the trivial braid. -/
theorem eq_one_of_mem_of_exponentSum_eq_one {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (h : BraidGroup.exponentSum n x = 1) : x = 1 := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff_exists_list.1 hx
  have h1 := toAdd_exponentSum_prod_map_σ w
  rw [h, toAdd_one] at h1
  have h2 : w.length = 0 := by exact_mod_cast h1.symm
  rw [List.length_eq_zero_iff.1 h2]
  rfl

/-- The inverse of an Artin generator is not a positive braid. -/
theorem σ_inv_notMem_positiveSubmonoid (i : Fin (n - 1)) :
    (BraidGroup.σ i)⁻¹ ∉ positiveSubmonoid n := by
  intro h
  have h1 := toAdd_exponentSum_nonneg h
  rw [BraidGroup.toAdd_exponentSum_σ_inv] at h1
  omega

/-- A positive braid whose inverse is also positive is trivial. -/
theorem eq_one_of_mem_of_inv_mem {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (hx' : x⁻¹ ∈ positiveSubmonoid n) : x = 1 := by
  apply eq_one_of_mem_of_exponentSum_eq_one hx
  have h1 := toAdd_exponentSum_nonneg hx
  have h2 := toAdd_exponentSum_nonneg hx'
  rw [BraidGroup.toAdd_exponentSum_inv] at h2
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  omega

/-- The positive braids generate the braid group. -/
theorem closure_positiveSubmonoid (n : ℕ) :
    Subgroup.closure (positiveSubmonoid n : Set (BraidGroup n)) = ⊤ := by
  rw [eq_top_iff, ← BraidGroup.closure_range_σ n]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact σ_mem_positiveSubmonoid i

/-- With at least two strands not every braid is positive. -/
theorem positiveSubmonoid_ne_top (hn : 2 ≤ n) : positiveSubmonoid n ≠ ⊤ := by
  intro h
  have h1 : (BraidGroup.σ (⟨0, by omega⟩ : Fin (n - 1)))⁻¹ ∈ positiveSubmonoid n := by
    rw [h]
    exact Submonoid.mem_top _
  exact σ_inv_notMem_positiveSubmonoid _ h1

end Braid
