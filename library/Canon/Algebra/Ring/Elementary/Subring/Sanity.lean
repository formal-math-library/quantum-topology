import Canon.Algebra.Ring.Elementary.Subring
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Set

section General

variable {R : Type*} [CommRing R]

/-- The carrier of a subring in Mathlib's sense satisfies the condition. -/
theorem isSubring_coe_subring (T : Subring R) : (T : Set R).IsSubring :=
  ⟨⟨T.toAddSubgroup, rfl⟩, fun _ ha _ hb => T.mul_mem ha hb, T.one_mem⟩

/-- The link with Mathlib: a subset is a subring exactly when it is the carrier of a term of
`Subring R`. -/
theorem isSubring_iff_exists_subring (S : Set R) :
    S.IsSubring ↔ ∃ T : Subring R, (T : Set R) = S := by
  constructor
  · rintro ⟨⟨H, rfl⟩, hmul, hone⟩
    exact ⟨{ carrier := H
             mul_mem' := fun {a b} ha hb => hmul a ha b hb
             one_mem' := hone
             add_mem' := H.add_mem
             zero_mem' := H.zero_mem
             neg_mem' := H.neg_mem }, rfl⟩
  · rintro ⟨T, rfl⟩
    exact isSubring_coe_subring T

/-- A subring contains the additive identity of the ring. -/
theorem IsSubring.zero_mem {S : Set R} (h : S.IsSubring) : (0 : R) ∈ S := by
  obtain ⟨⟨H, rfl⟩, -, -⟩ := h
  exact H.zero_mem

/-- A subring is closed under subtraction. -/
theorem IsSubring.sub_mem {S : Set R} (h : S.IsSubring) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    a - b ∈ S := by
  obtain ⟨⟨H, rfl⟩, -, -⟩ := h
  exact H.sub_mem ha hb

/-- A subring contains the image of every integer. -/
theorem IsSubring.intCast_mem {S : Set R} (h : S.IsSubring) (n : ℤ) : (n : R) ∈ S := by
  obtain ⟨T, rfl⟩ := (isSubring_iff_exists_subring S).1 h
  exact _root_.intCast_mem T n

/-- With the operations of the ring restricted to it, a subring is a commutative ring whose zero
and one are those of the ring, and whose sum and product are computed in the ring. -/
theorem IsSubring.exists_commRing {S : Set R} (h : S.IsSubring) :
    ∃ _ : CommRing S, ((0 : S) : R) = 0 ∧ ((1 : S) : R) = 1 ∧
      ∀ a b : S, ((a + b : S) : R) = a + b ∧ ((a * b : S) : R) = a * b := by
  obtain ⟨T, rfl⟩ := (isSubring_iff_exists_subring S).1 h
  exact ⟨T.toCommRing, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The whole ring is a subring of itself. -/
theorem isSubring_univ : (Set.univ : Set R).IsSubring :=
  ⟨⟨⊤, rfl⟩, fun _ _ _ _ => Set.mem_univ _, Set.mem_univ _⟩

/-- The intersection of two subrings is a subring. -/
theorem IsSubring.inter {S S' : Set R} (h : S.IsSubring) (h' : S'.IsSubring) :
    (S ∩ S').IsSubring := by
  obtain ⟨T, rfl⟩ := (isSubring_iff_exists_subring S).1 h
  obtain ⟨T', rfl⟩ := (isSubring_iff_exists_subring S').1 h'
  exact (isSubring_iff_exists_subring _).2 ⟨T ⊓ T', rfl⟩

/-- The empty subset is not a subring. -/
theorem not_isSubring_empty : ¬ (∅ : Set R).IsSubring := fun h => h.2.2

end General

/-- Example: the integers form a subring of the rational numbers. -/
theorem isSubring_range_intCast : (Set.range ((↑) : ℤ → ℚ)).IsSubring :=
  ⟨⟨(Int.castAddHom ℚ).range, rfl⟩,
    by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨m * n, Int.cast_mul m n⟩, ⟨1, Int.cast_one⟩⟩

/-- The ring of integers has no subring other than itself. -/
theorem isSubring_int_iff (S : Set ℤ) : S.IsSubring ↔ S = Set.univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall fun n => by simpa using h.intCast_mem n
  · rintro rfl
    exact isSubring_univ

/-- Non-example: the even integers are an additive subgroup of `ℤ` closed under products, but
they miss `1`. -/
theorem not_isSubring_even : ¬ {n : ℤ | Even n}.IsSubring := fun h => by
  have h1 : Even (1 : ℤ) := h.2.2
  exact absurd h1 (by decide)

/-- Non-example: the non-negative integers contain `1` and are closed under sums and products,
but they are not a subgroup of `ℤ`. -/
theorem not_isSubring_nonneg : ¬ {n : ℤ | 0 ≤ n}.IsSubring := fun h => by
  have h1 : (0 : ℤ) ≤ 0 - 1 := h.sub_mem (show (0 : ℤ) ≤ 0 from le_rfl) (show (0 : ℤ) ≤ 1 by decide)
  exact absurd h1 (by decide)

/-- Non-example: the half-integers `n / 2` are an additive subgroup of `ℚ` containing `1`, but
`1 / 2 * (1 / 2) = 1 / 4` is not a half-integer. -/
theorem not_isSubring_halfIntegers : ¬ (Set.range fun n : ℤ => (n : ℚ) / 2).IsSubring := fun h => by
  obtain ⟨n, hn⟩ := h.2.1 (1 / 2) ⟨1, by norm_num⟩ (1 / 2) ⟨1, by norm_num⟩
  have h2 : (2 * n : ℚ) = 1 := by
    have := hn
    field_simp at this
    linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Non-example: `{0}` is not a subring of `ℤ`, since a subring has the same one as the ring. -/
theorem not_isSubring_singleton_zero : ¬ ({0} : Set ℤ).IsSubring := fun h => by
  have h1 : (1 : ℤ) = 0 := h.2.2
  exact absurd h1 (by decide)

end Set
