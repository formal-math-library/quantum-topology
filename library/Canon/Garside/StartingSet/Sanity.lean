import Canon.Garside.StartingSet
import Canon.Lemmas.Garside.BandCancel
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Group.Nat.TypeTags
import Mathlib.Data.Fintype.Perm

/-!
# Tests for starting and finishing sets

When a set of generators of a monoid all have length one, they are exactly the irreducible
elements. For the monoid of positive band words this makes the band generators the atoms, so the
starting and finishing sets are the classical sets of band generators. On four strands they are
computed for a single generator, for a descending cycle of length three (three generators) and
for two parallel descending cycles (two generators). A free monoid tells the left from the
right, and groups have empty starting sets, whereas relative to a chosen set they return that
set.
-/

noncomputable section

namespace Garside

namespace StartingSetSanity

variable {M : Type*} [Monoid M]

section graded

variable {S : Set M} (hS : Submonoid.closure S = ⊤) (ℓ : M →* Multiplicative ℕ)
  (hℓ : ∀ s ∈ S, ℓ s = Multiplicative.ofAdd 1)

include hS hℓ

/-- An element of length zero of a monoid generated in length one is `1`. -/
theorem eq_one_of_length_eq_one {x : M} : ℓ x = 1 → x = 1 := by
  induction (hS ▸ Submonoid.mem_top x : x ∈ Submonoid.closure S) using
    Submonoid.closure_induction with
  | mem s hs => intro h; rw [hℓ s hs] at h; exact absurd h (by decide)
  | one => exact fun _ => rfl
  | mul a b _ _ iha ihb =>
    intro h
    have h' : Multiplicative.toAdd (ℓ a) + Multiplicative.toAdd (ℓ b) = 0 := by
      rw [← toAdd_mul, ← map_mul, h, toAdd_one]
    rw [iha (Multiplicative.toAdd.injective (show Multiplicative.toAdd (ℓ a) = 0 by omega)),
      ihb (Multiplicative.toAdd.injective (show Multiplicative.toAdd (ℓ b) = 0 by omega)), one_mul]

/-- In a monoid generated in length one the units are trivial. -/
theorem isUnit_iff_eq_one {x : M} : IsUnit x ↔ x = 1 := by
  refine ⟨fun hx => eq_one_of_length_eq_one hS ℓ hℓ ?_, fun h => h ▸ isUnit_one⟩
  obtain ⟨u, rfl⟩ := hx
  refine Multiplicative.toAdd.injective (show Multiplicative.toAdd (ℓ (u : M)) = 0 from ?_)
  have h : Multiplicative.toAdd (ℓ (u : M)) + Multiplicative.toAdd (ℓ (↑u⁻¹ : M)) = 0 := by
    rw [← toAdd_mul, ← map_mul, Units.mul_inv, map_one, toAdd_one]
  omega

/-- In a monoid generated in length one the irreducible elements are the generators. -/
theorem irreducible_iff_mem {x : M} : Irreducible x ↔ x ∈ S := by
  constructor
  · intro hx
    have hmem : x ∈ Submonoid.closure S := hS ▸ Submonoid.mem_top x
    revert hx
    induction hmem using Submonoid.closure_induction with
    | mem s hs => exact fun _ => hs
    | one => exact fun h => absurd isUnit_one h.not_isUnit
    | mul a b _ _ iha ihb =>
      intro h
      rcases h.isUnit_or_isUnit rfl with ha | hb
      · rw [(isUnit_iff_eq_one hS ℓ hℓ).mp ha, one_mul] at h ⊢
        exact ihb h
      · rw [(isUnit_iff_eq_one hS ℓ hℓ).mp hb, mul_one] at h ⊢
        exact iha h
  · intro hx
    refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
    · rw [(isUnit_iff_eq_one hS ℓ hℓ).mp hu] at hx
      exact absurd ((map_one ℓ).symm.trans (hℓ _ hx)) (by decide)
    · have h : Multiplicative.toAdd (ℓ a) + Multiplicative.toAdd (ℓ b) = 1 := by
        rw [← toAdd_mul, ← map_mul, ← hab, hℓ x hx, toAdd_ofAdd]
      rw [isUnit_iff_eq_one hS ℓ hℓ, isUnit_iff_eq_one hS ℓ hℓ]
      rcases Nat.eq_zero_or_pos (Multiplicative.toAdd (ℓ a)) with ha | ha
      · exact Or.inl (eq_one_of_length_eq_one hS ℓ hℓ (Multiplicative.toAdd.injective ha))
      · exact Or.inr (eq_one_of_length_eq_one hS ℓ hℓ
          (Multiplicative.toAdd.injective (show Multiplicative.toAdd (ℓ b) = 0 by omega)))

/-- With the generators as chosen set, the relative sets are the irreducible ones. -/
theorem startingSetAt_eq_startingSet (p : M) :
    startingSetAt p = startingSet S p ∧ finishingSetAt p = finishingSet S p := by
  have h : {a : M | Irreducible a} = S := Set.ext fun _ => irreducible_iff_mem hS ℓ hℓ
  rw [startingSetAt, finishingSetAt, h]
  exact ⟨rfl, rfl⟩

end graded

section general

/-- In a commutative monoid no irreducible element divides `1`, so both sets of `1` are empty. -/
theorem startingSetAt_one_of_commMonoid {N : Type*} [CommMonoid N] :
    startingSetAt (1 : N) = ∅ ∧ finishingSetAt (1 : N) = ∅ :=
  ⟨Set.eq_empty_of_forall_notMem fun _ ⟨ha, q, hq⟩ =>
      ha.not_isUnit (IsUnit.of_mul_eq_one q hq.symm),
    Set.eq_empty_of_forall_notMem fun a ⟨ha, q, hq⟩ =>
      ha.not_isUnit (IsUnit.of_mul_eq_one q ((mul_comm a q).trans hq.symm))⟩

/-- An irreducible element starts and finishes itself. -/
theorem mem_self {a : M} (ha : Irreducible a) : a ∈ startingSetAt a ∧ a ∈ finishingSetAt a :=
  ⟨⟨ha, 1, (mul_one a).symm⟩, ⟨ha, 1, (one_mul a).symm⟩⟩

/-- Multiplying on the right can only enlarge the starting set, on the left the finishing set. -/
theorem subset_mul (p q : M) :
    startingSetAt p ⊆ startingSetAt (p * q) ∧ finishingSetAt q ⊆ finishingSetAt (p * q) :=
  ⟨fun a ⟨ha, r, hr⟩ => ⟨ha, r * q, by rw [hr, mul_assoc]⟩,
    fun a ⟨ha, r, hr⟩ => ⟨ha, p * r, by rw [hr, mul_assoc]⟩⟩

/-- An automorphism of the monoid carries starting sets to starting sets and finishing sets to
finishing sets. -/
theorem map_mulEquiv (e : M ≃* M) (p : M) :
    startingSetAt (e p) = e '' startingSetAt p ∧ finishingSetAt (e p) = e '' finishingSetAt p := by
  constructor <;> ext x <;> constructor
  · rintro ⟨hx, q, hq⟩
    exact ⟨e.symm x, ⟨(MulEquiv.irreducible_iff e.symm).mpr hx, e.symm q,
      e.injective (by simp [hq])⟩, by simp⟩
  · rintro ⟨y, ⟨hy, q, rfl⟩, rfl⟩
    exact ⟨(MulEquiv.irreducible_iff e).mpr hy, e q, map_mul e y q⟩
  · rintro ⟨hx, q, hq⟩
    exact ⟨e.symm x, ⟨(MulEquiv.irreducible_iff e.symm).mpr hx, e.symm q,
      e.injective (by simp [hq])⟩, by simp⟩
  · rintro ⟨y, ⟨hy, q, rfl⟩, rfl⟩
    exact ⟨(MulEquiv.irreducible_iff e).mpr hy, e q, map_mul e q y⟩

/-- A group has no irreducible elements, so both sets are empty; relative to a chosen set both
are the whole of that set. -/
theorem group_sets {G : Type*} [Group G] (A : Set G) (p : G) :
    startingSetAt p = ∅ ∧ finishingSetAt p = ∅ ∧ startingSet A p = A ∧ finishingSet A p = A :=
  ⟨Set.eq_empty_of_forall_notMem fun a h => h.1.not_isUnit (Group.isUnit a),
    Set.eq_empty_of_forall_notMem fun a h => h.1.not_isUnit (Group.isUnit a),
    Set.ext fun a => ⟨And.left, fun h => ⟨h, a⁻¹ * p, (mul_inv_cancel_left a p).symm⟩⟩,
    Set.ext fun a => ⟨And.left, fun h => ⟨h, p * a⁻¹, (inv_mul_cancel_right p a).symm⟩⟩⟩

end general

section freeMonoid

open FreeMonoid

/-- In the free monoid on two letters the atoms are the letters. -/
theorem freeMonoid_atoms (p : FreeMonoid (Fin 2)) :
    startingSetAt p = startingSet (Set.range FreeMonoid.of) p ∧
      finishingSetAt p = finishingSet (Set.range FreeMonoid.of) p :=
  startingSetAt_eq_startingSet FreeMonoid.closure_range_of
    (FreeMonoid.lift fun _ => Multiplicative.ofAdd 1)
    (by rintro _ ⟨i, rfl⟩; exact FreeMonoid.lift_eval_of _ i) p

/-- The word of two different letters starts with its first letter only and finishes with its
second letter only, so the word itself, a composite divisor of itself, is in neither set. -/
theorem freeMonoid_ab :
    startingSetAt (of (0 : Fin 2) * of 1) = {of 0} ∧
      finishingSetAt (of (0 : Fin 2) * of 1) = {of 1} := by
  rw [(freeMonoid_atoms _).1, (freeMonoid_atoms _).2]
  constructor <;> ext x <;> constructor
  · rintro ⟨⟨j, rfl⟩, q, hq⟩
    have h := congrArg FreeMonoid.toList hq
    simp only [toList_mul, toList_of, List.singleton_append, List.cons.injEq] at h
    rw [Set.mem_singleton_iff, h.1]
  · rintro rfl
    exact ⟨⟨0, rfl⟩, of 1, rfl⟩
  · rintro ⟨⟨j, rfl⟩, q, hq⟩
    have h := congrArg (fun m => (FreeMonoid.toList m).getLast?) hq
    simp only [toList_mul, toList_of, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at h
    rw [Set.mem_singleton_iff, h]
  · rintro rfl
    exact ⟨⟨1, rfl⟩, of 0, rfl⟩

end freeMonoid

section bandMonoid

open Braid BandMonoid

variable {n : ℕ}

/-- The band generators of the monoid of positive band words. -/
def bandAtoms (n : ℕ) : Set (BandMonoid n) :=
  {x | ∃ t s : Fin n, s < t ∧ x = a t s}

/-- The band generators have length one. -/
theorem length_bandAtoms : ∀ x ∈ bandAtoms n, length n x = Multiplicative.ofAdd 1 := by
  rintro _ ⟨t, s, h, rfl⟩
  exact length_a h.ne'

/-- The irreducible positive band words are exactly the band generators, so the two notions are
the classical starting and finishing sets of band generators. -/
theorem bandMonoid_sets (p : BandMonoid n) :
    startingSetAt p = {x | (∃ t s : Fin n, s < t ∧ x = a t s) ∧ ∃ q, p = x * q} ∧
      finishingSetAt p = {x | (∃ t s : Fin n, s < t ∧ x = a t s) ∧ ∃ q, p = q * x} :=
  startingSetAt_eq_startingSet (closure_a n) (length n) length_bandAtoms p

/-- The permutation underlying a positive band word on four strands. -/
def perm4 : BandMonoid 4 →* Equiv.Perm (Fin 4) :=
  BandMonoid.lift (fun t s => Equiv.swap t s) (by decide) (by decide) (by decide)

/-- The permutation of a generator is the transposition of its two strands. -/
theorem perm4_a {t s : Fin 4} (h : s < t) : perm4 (a t s) = Equiv.swap t s :=
  lift_a _ _ _ _ h

/-- A positive band word of length one on four strands is a transposition. -/
theorem exists_perm4_of_length {q : BandMonoid 4} (hq : length 4 q = Multiplicative.ofAdd 1) :
    ∃ v u : Fin 4, u < v ∧ perm4 q = Equiv.swap v u := by
  have hirr : Irreducible q := by
    have hne : ¬ IsUnit q := fun hu => by
      rw [(isUnit_iff_eq_one (closure_a 4) (length 4) length_bandAtoms).mp hu, map_one] at hq
      exact absurd hq (by decide)
    refine ⟨hne, fun {x y} hxy => ?_⟩
    have h : Multiplicative.toAdd (length 4 x) + Multiplicative.toAdd (length 4 y) = 1 := by
      rw [← toAdd_mul, ← map_mul, ← hxy, hq, toAdd_ofAdd]
    rw [isUnit_iff_eq_one (closure_a 4) (length 4) length_bandAtoms,
      isUnit_iff_eq_one (closure_a 4) (length 4) length_bandAtoms]
    rcases Nat.eq_zero_or_pos (Multiplicative.toAdd (length 4 x)) with hx | hx
    · exact Or.inl (eq_one_of_length_eq_one (closure_a 4) (length 4) length_bandAtoms
        (Multiplicative.toAdd.injective hx))
    · exact Or.inr (eq_one_of_length_eq_one (closure_a 4) (length 4) length_bandAtoms
        (Multiplicative.toAdd.injective
          (show Multiplicative.toAdd (length 4 y) = 0 by omega)))
  obtain ⟨v, u, huv, rfl⟩ :=
    (irreducible_iff_mem (closure_a 4) (length 4) length_bandAtoms).mp hirr
  exact ⟨v, u, huv, perm4_a huv⟩

/-- When two generators multiply to `p`, a further generator can divide `p` on the left, or on
the right, only if the permutation of `p` is a product of its transposition and another one, in
that order. -/
theorem perm4_factor {t s t' s' v u : Fin 4} (h : s < t) (h' : s' < t') (hvu : u < v)
    {q : BandMonoid 4} :
    (a t s * a t' s' = a v u * q → ∃ y x : Fin 4, x < y ∧
        Equiv.swap t s * Equiv.swap t' s' = Equiv.swap v u * Equiv.swap y x) ∧
      (a t s * a t' s' = q * a v u → ∃ y x : Fin 4, x < y ∧
        Equiv.swap t s * Equiv.swap t' s' = Equiv.swap y x * Equiv.swap v u) := by
  constructor <;> intro hq
  all_goals
    have hl : length 4 q = Multiplicative.ofAdd 1 := by
      have hl := congrArg (fun z => Multiplicative.toAdd (length 4 z)) hq
      simp only [map_mul, toAdd_mul, length_a h.ne', length_a h'.ne', length_a hvu.ne',
        toAdd_ofAdd] at hl
      exact Multiplicative.toAdd.injective
        (show Multiplicative.toAdd (length 4 q) = 1 by omega)
    obtain ⟨y, x, hxy, hp⟩ := exists_perm4_of_length hl
    have hp' := congrArg perm4 hq
    rw [map_mul, map_mul, perm4_a h, perm4_a h', perm4_a hvu, hp] at hp'
    exact ⟨y, x, hxy, hp'⟩

/-- The descending cycle of the strands `2, 1, 0`, on four strands: its braid is `a₂₁ a₁₀`, and
both its starting set and its finishing set consist of the three generators of pairs of strands
of the cycle. -/
theorem descendingCycle_sets :
    startingSetAt (a (2 : Fin 4) 1 * a 1 0) = {a 1 0, a 2 0, a 2 1} ∧
      finishingSetAt (a (2 : Fin 4) 1 * a 1 0) = {a 1 0, a 2 0, a 2 1} := by
  have h₁ : a (2 : Fin 4) 1 * a 1 0 = a 2 0 * a 2 1 := a_mul_a (by decide) (by decide)
  have h₂ : a (2 : Fin 4) 0 * a 2 1 = a 1 0 * a 2 0 := a_mul_a' (by decide) (by decide)
  rw [(bandMonoid_sets _).1, (bandMonoid_sets _).2]
  constructor <;> ext x <;> constructor
  · rintro ⟨⟨v, u, huv, rfl⟩, q, hq⟩
    have hcase : ∀ v u : Fin 4, u < v → (∃ y x : Fin 4, x < y ∧ Equiv.swap (2 : Fin 4) 1 *
        Equiv.swap 1 0 = Equiv.swap v u * Equiv.swap y x) →
        (v = 1 ∧ u = 0) ∨ (v = 2 ∧ u = 0) ∨ (v = 2 ∧ u = 1) := by decide
    rcases hcase v u huv ((perm4_factor (by decide) (by decide) huv).1 hq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨1, 0, by decide, rfl⟩, _, h₁.trans h₂⟩
    · exact ⟨⟨2, 0, by decide, rfl⟩, _, h₁⟩
    · exact ⟨⟨2, 1, by decide, rfl⟩, _, rfl⟩
  · rintro ⟨⟨v, u, huv, rfl⟩, q, hq⟩
    have hcase : ∀ v u : Fin 4, u < v → (∃ y x : Fin 4, x < y ∧ Equiv.swap (2 : Fin 4) 1 *
        Equiv.swap 1 0 = Equiv.swap y x * Equiv.swap v u) →
        (v = 1 ∧ u = 0) ∨ (v = 2 ∧ u = 0) ∨ (v = 2 ∧ u = 1) := by decide
    rcases hcase v u huv ((perm4_factor (by decide) (by decide) huv).2 hq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨1, 0, by decide, rfl⟩, _, rfl⟩
    · exact ⟨⟨2, 0, by decide, rfl⟩, _, h₁.trans h₂⟩
    · exact ⟨⟨2, 1, by decide, rfl⟩, _, h₁⟩

/-- Two parallel descending cycles on four strands, `(1, 0)` and `(3, 2)`: both sets are the
union of the two one-generator sets, and leave out the four other generators. -/
theorem parallelCycles_sets :
    startingSetAt (a (1 : Fin 4) 0 * a 3 2) = {a 1 0, a 3 2} ∧
      finishingSetAt (a (1 : Fin 4) 0 * a 3 2) = {a 1 0, a 3 2} := by
  have hc : a (1 : Fin 4) 0 * a 3 2 = a 3 2 * a 1 0 :=
    a_mul_a_comm (by decide) (by decide) (by decide)
  rw [(bandMonoid_sets _).1, (bandMonoid_sets _).2]
  constructor <;> ext x <;> constructor
  · rintro ⟨⟨v, u, huv, rfl⟩, q, hq⟩
    have hcase : ∀ v u : Fin 4, u < v → (∃ y x : Fin 4, x < y ∧ Equiv.swap (1 : Fin 4) 0 *
        Equiv.swap 3 2 = Equiv.swap v u * Equiv.swap y x) →
        (v = 1 ∧ u = 0) ∨ (v = 3 ∧ u = 2) := by decide
    rcases hcase v u huv ((perm4_factor (by decide) (by decide) huv).1 hq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨1, 0, by decide, rfl⟩, _, rfl⟩
    · exact ⟨⟨3, 2, by decide, rfl⟩, _, hc⟩
  · rintro ⟨⟨v, u, huv, rfl⟩, q, hq⟩
    have hcase : ∀ v u : Fin 4, u < v → (∃ y x : Fin 4, x < y ∧ Equiv.swap (1 : Fin 4) 0 *
        Equiv.swap 3 2 = Equiv.swap y x * Equiv.swap v u) →
        (v = 1 ∧ u = 0) ∨ (v = 3 ∧ u = 2) := by decide
    rcases hcase v u huv ((perm4_factor (by decide) (by decide) huv).2 hq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨1, 0, by decide, rfl⟩, _, hc⟩
    · exact ⟨⟨3, 2, by decide, rfl⟩, _, rfl⟩

end bandMonoid

end StartingSetSanity

end Garside

end
