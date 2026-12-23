/-
Divisor classes of a curve field and their halves.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Divisor classes

Divisors modulo those of functions.  The nonzero differentials have one class, the canonical one,
and the classes whose double is a given one form a torsor under the classes killed by two.

## Main definitions

* `CurveField.principalDivisors`, `CurveField.DivisorClass`, `CurveField.halves`.

## Main results

* `CurveField.formDivisor_smul`, `CurveField.divisorClass_formDivisor_eq`,
  `CurveField.natCard_halves`, `CurveField.exists_divisor_of_isLatticeFamily`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The divisors of nonzero functions. -/
def principalDivisors : AddSubgroup (Place k K →₀ ℤ) where
  carrier := {D | ∃ f : K, f ≠ 0 ∧ principal f = D}
  zero_mem' := ⟨1, one_ne_zero, Finsupp.ext fun x => by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_ne_zero hf hg, Finsupp.ext fun x => by simp [ord_mul x hf hg]⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f⁻¹, inv_ne_zero hf, Finsupp.ext fun x => by simp [ord_inv]⟩

/-- The divisor classes. -/
abbrev DivisorClass : Type _ :=
  (Place k K →₀ ℤ) ⧸ principalDivisors k K

variable {k K}

/-- The classes whose double is the given one. -/
def halves (c : DivisorClass k K) : Set (DivisorClass k K) :=
  {d | 2 • d = c}

/-- Membership among the halves. -/
theorem mem_halves {c d : DivisorClass k K} : d ∈ halves c ↔ 2 • d = c :=
  Iff.rfl

/-- **The halves are a torsor under the classes killed by two.** -/
theorem natCard_halves {c d : DivisorClass k K} (hd : d ∈ halves c) :
    Nat.card (halves c) = Nat.card (halves (0 : DivisorClass k K)) :=
  Nat.card_congr
    { toFun := fun e => ⟨e.1 - d, by rw [mem_halves, nsmul_sub, e.2, hd, sub_self]⟩
      invFun := fun e => ⟨e.1 + d, by rw [mem_halves, nsmul_add, e.2, hd, zero_add]⟩
      left_inv := fun e => Subtype.ext (sub_add_cancel e.1 d)
      right_inv := fun e => Subtype.ext (add_sub_cancel_right e.1 d) }

variable [CharZero k]

/-- The divisor of a multiple of a differential. -/
theorem formDivisor_smul {f : K} (hf : f ≠ 0) {η : Ω[K⁄k]} (hη : η ≠ 0) :
    formDivisor (f • η) = principal f + formDivisor η := by
  refine Finsupp.ext fun x => ?_
  rw [Finsupp.add_apply, principal_apply, formDivisor_apply, formDivisor_apply]
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hiff : ∀ m : ℤ, -formOrder x (f • η) ≤ m ↔ -formOrder x η ≤ m + ord x f := fun m => by
    have h1 := smul_mem_regularForms_iff x (smul_ne_zero hf hη) (π ^ m)
    rw [smul_smul, smul_mem_regularForms_iff x hη, mem_ordGE, mem_ordGE,
      or_iff_right (zpow_ne_zero _ hπ0), or_iff_right (mul_ne_zero (zpow_ne_zero _ hπ0) hf),
      ord_mul x (zpow_ne_zero _ hπ0) hf, ord_zpow, hπ, mul_one] at h1
    exact h1.symm
  have h2 := (hiff _).1 le_rfl
  have h3 := (hiff (-formOrder x η - ord x f)).2 (by omega)
  omega

/-- **All differentials have one class.** -/
theorem divisorClass_formDivisor_eq {η η' : Ω[K⁄k]} (hη : η ≠ 0) (hη' : η' ≠ 0) :
    (formDivisor η' : DivisorClass k K) = formDivisor η := by
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη η'
  have hf : f ≠ 0 := fun h => hη' (by rw [h, zero_smul])
  rw [formDivisor_smul hf hη, QuotientAddGroup.mk_add,
    show ((principal (k := k) f : Place k K →₀ ℤ) : DivisorClass k K) = 0 from
      (QuotientAddGroup.eq_zero_iff _).2 (show principal f ∈ principalDivisors k K from ⟨f, hf, rfl⟩),
    zero_add]

omit [CharZero k] in
/-- **A lattice family of rank one is that of a divisor, times a vector.** -/
theorem exists_divisor_of_isLatticeFamily {V : Type*} [AddCommGroup V] [Module k V] [Module K V]
    [IsScalarTower k K V] (h1 : finrank K V = 1) {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) {v : V} (hv : v ≠ 0) :
    ∃ D : Place k K →₀ ℤ, ∀ x (f : K), f • v ∈ L x ↔ f ∈ divisorLattice D x := by
  have hloc : ∀ x, ∃ n : ℤ, ∀ f : K, f • v ∈ L x ↔ f ∈ ordGE x n := fun x => by
    obtain ⟨b, hb⟩ := hL.exists_basis x
    let i : Fin (finrank K V) := finCongr h1.symm 0
    have hi : ∀ j, j = i := fun j => Fin.ext (by have := j.isLt; omega)
    have hc : b.repr v i ≠ 0 := fun h => hv (b.repr.injective (Finsupp.ext fun j => by
      rw [hi j, h]; simp))
    refine ⟨-ord x (b.repr v i), fun f => ?_⟩
    rw [hb, mem_basisLattice, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rw [or_iff_right hf]
    constructor
    · intro h
      have := h i
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mem_ring_iff x (mul_ne_zero hf hc),
        ord_mul x hf hc] at this
      omega
    · intro h j
      rw [hi j, map_smul, Finsupp.smul_apply, smul_eq_mul, mem_ring_iff x (mul_ne_zero hf hc),
        ord_mul x hf hc]
      omega
  choose n hn using hloc
  obtain ⟨b, hb⟩ := hL.exists_generic
  let i : Fin (finrank K V) := finCongr h1.symm 0
  have hfin : {x : Place k K | n x ≠ 0}.Finite := by
    refine (hb.union (finite_setOf_ord_ne_zero (b.repr v i))).subset fun x hx => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hi : ∀ j, j = i := fun j => Fin.ext (by have := j.isLt; omega)
    have hc : b.repr v i ≠ 0 := fun h => hv (b.repr.injective (Finsupp.ext fun j => by
      rw [hi j, h]; simp))
    have hiff : ∀ m : ℤ, 0 ≤ m ↔ n x ≤ m := fun m => by
      have := hn x (π ^ m)
      rw [h.1, mem_basisLattice, mem_ordGE, or_iff_right (zpow_ne_zero _ hπ0), ord_zpow, hπ,
        mul_one] at this
      rw [← this]
      refine ⟨fun hm j => ?_, fun hm => ?_⟩
      · rw [hi j, map_smul, Finsupp.smul_apply, smul_eq_mul,
          mem_ring_iff x (mul_ne_zero (zpow_ne_zero _ hπ0) hc), ord_mul x (zpow_ne_zero _ hπ0) hc,
          ord_zpow, hπ, h.2]
        omega
      · have := hm i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
          mem_ring_iff x (mul_ne_zero (zpow_ne_zero _ hπ0) hc), ord_mul x (zpow_ne_zero _ hπ0) hc,
          ord_zpow, hπ, h.2] at this
        omega
    have h1 := (hiff 0).1 le_rfl
    have h2 := (hiff (n x)).2 le_rfl
    exact hx (le_antisymm h1 h2)
  refine ⟨Finsupp.ofSupportFinite (fun x => -n x) (hfin.subset fun x hx => by simpa using hx),
    fun x f => ?_⟩
  rw [hn x f, divisorLattice, Finsupp.ofSupportFinite_coe, neg_neg]

end CurveField
