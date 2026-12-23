import Canon.Braid.ExponentSum
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Lemmas on the exponent sum of a braid

Values of `Braid.BraidGroup.exponentSum` on generators and on braids of words, surjectivity for
at least two strands, infinite order of the Artin generators, and the universal property: every
homomorphism from a braid group to a commutative group factors through the exponent sum.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The exponent sum of a generator is `1`. -/
@[simp]
theorem exponentSum_σ (i : Fin (n - 1)) : exponentSum n (σ i) = Multiplicative.ofAdd 1 :=
  lift_σ _ _ _ i

/-- The exponent sum of a generator, as an integer. -/
theorem toAdd_exponentSum_σ (i : Fin (n - 1)) :
    Multiplicative.toAdd (exponentSum n (σ i)) = 1 := by
  rw [exponentSum_σ]; rfl

/-- The exponent sum of the inverse of a generator is `-1`. -/
theorem toAdd_exponentSum_σ_inv (i : Fin (n - 1)) :
    Multiplicative.toAdd (exponentSum n (σ i)⁻¹) = -1 := by
  rw [map_inv, exponentSum_σ]; rfl

/-- The exponent sum of a product is the sum of the exponent sums. -/
theorem toAdd_exponentSum_mul (a b : BraidGroup n) :
    Multiplicative.toAdd (exponentSum n (a * b)) =
      Multiplicative.toAdd (exponentSum n a) + Multiplicative.toAdd (exponentSum n b) := by
  rw [map_mul]; rfl

/-- The exponent sum of an inverse is the negative of the exponent sum. -/
theorem toAdd_exponentSum_inv (a : BraidGroup n) :
    Multiplicative.toAdd (exponentSum n a⁻¹) = -Multiplicative.toAdd (exponentSum n a) := by
  rw [map_inv]; rfl

/-- The exponent sum of a power of a generator is the exponent. -/
theorem toAdd_exponentSum_σ_zpow (i : Fin (n - 1)) (k : ℤ) :
    Multiplicative.toAdd (exponentSum n (σ i ^ k)) = k := by
  rw [map_zpow, exponentSum_σ, ← ofAdd_zsmul]; simp

/-- The exponent sum of a natural power of a generator is the exponent. -/
theorem toAdd_exponentSum_σ_pow (i : Fin (n - 1)) (k : ℕ) :
    Multiplicative.toAdd (exponentSum n (σ i ^ k)) = k := by
  rw [map_pow, exponentSum_σ, ← ofAdd_nsmul]; simp

/-- The exponent sum is invariant under conjugation. -/
theorem exponentSum_conj (a b : BraidGroup n) :
    exponentSum n (a * b * a⁻¹) = exponentSum n b := by
  rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- The exponent sum of the braid of a word given by its list of letters is the number of
letters that are generators minus the number of letters that are inverses of generators. -/
theorem toAdd_exponentSum_mk (w : List (Fin (n - 1) × Bool)) :
    Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w))) =
      (w.countP fun x => x.2 = true) - (w.countP fun x => x.2 = false) := by
  induction w with
  | nil =>
    have h : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    simp [h]
  | cons x w ih =>
    have h : (FreeGroup.mk (x :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [h, map_mul, toAdd_exponentSum_mul, ih]
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, mk_of, toAdd_exponentSum_σ_inv]
      simp
      omega
    · have h1 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i := rfl
      rw [h1, mk_of, toAdd_exponentSum_σ]
      simp
      omega

/-- The generators of the braid group are not trivial. -/
theorem σ_ne_one (i : Fin (n - 1)) : σ i ≠ 1 := by
  intro h
  have h1 := toAdd_exponentSum_σ i
  rw [h, map_one] at h1
  exact absurd h1 (by decide)

/-- No non-zero power of a generator is trivial. -/
theorem σ_zpow_ne_one (i : Fin (n - 1)) {k : ℤ} (hk : k ≠ 0) : σ i ^ k ≠ 1 := by
  intro h
  have h1 := toAdd_exponentSum_σ_zpow i k
  rw [h, map_one] at h1
  exact hk h1.symm

/-- The powers of a generator are pairwise distinct. -/
theorem σ_zpow_injective (i : Fin (n - 1)) : Function.Injective fun k : ℤ => σ i ^ k := by
  intro k l h
  have h1 := toAdd_exponentSum_σ_zpow i k
  have h2 := toAdd_exponentSum_σ_zpow i l
  simp only at h
  rw [h] at h1
  exact h1.symm.trans h2

/-- The generators of the braid group have infinite order. -/
theorem orderOf_σ (i : Fin (n - 1)) : orderOf (σ i) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk h
  have h1 := toAdd_exponentSum_σ_pow i k
  rw [h, map_one] at h1
  have : (k : ℤ) = 0 := h1.symm
  omega

/-- A generator is not conjugate to its inverse. -/
theorem σ_not_isConj_inv (i : Fin (n - 1)) : ¬ IsConj (σ i) (σ i)⁻¹ := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have h1 := exponentSum_conj c (σ i)
  rw [hc] at h1
  have h2 := toAdd_exponentSum_σ_inv i
  rw [h1, toAdd_exponentSum_σ] at h2
  exact absurd h2 (by decide)

/-- With at least two strands, every integer is the exponent sum of a braid. -/
theorem exponentSum_surjective (hn : 2 ≤ n) : Function.Surjective (exponentSum n) := by
  intro k
  refine ⟨σ (⟨0, by omega⟩ : Fin (n - 1)) ^ Multiplicative.toAdd k, ?_⟩
  rw [map_zpow, exponentSum_σ, ← ofAdd_zsmul]
  simp

/-- With at most one strand the braid group is trivial. -/
theorem subsingleton_of_le_one (hn : n ≤ 1) : Subsingleton (BraidGroup n) := by
  have hempty : IsEmpty (Fin (n - 1)) := by
    have h0 : n - 1 = 0 := by omega
    rw [h0]
    infer_instance
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : BraidGroup n, c = 1 := by
    intro c
    have hc : c ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
      rw [closure_range_σ]; trivial
    have hr : Set.range (σ : Fin (n - 1) → BraidGroup n) = ∅ := Set.range_eq_empty _
    rw [hr, Subgroup.closure_empty] at hc
    exact hc
  rw [key a, key b]

/-- A homomorphism from a braid group to a commutative group takes the same value on any two
neighbouring generators. -/
theorem map_σ_eq_of_succ {A : Type*} [CommGroup A] (φ : BraidGroup n →* A)
    {i j : Fin (n - 1)} (h : i.val + 1 = j.val) : φ (σ i) = φ (σ j) := by
  have h1 := congrArg φ (σ_braid h)
  simp only [map_mul] at h1
  have h2 : φ (σ i) * φ (σ j) * φ (σ i) = φ (σ i) * (φ (σ i) * φ (σ j)) := by
    rw [mul_comm]
  have h3 : φ (σ j) * φ (σ i) * φ (σ j) = φ (σ j) * (φ (σ i) * φ (σ j)) := by
    rw [mul_comm (φ (σ j)) (φ (σ i)), mul_comm]
  rw [h2, h3] at h1
  exact mul_right_cancel h1

/-- A homomorphism from a braid group to a commutative group takes the same value on all
generators. -/
theorem map_σ_eq {A : Type*} [CommGroup A] (φ : BraidGroup n →* A) (i j : Fin (n - 1)) :
    φ (σ i) = φ (σ j) := by
  have key : ∀ (k : ℕ) (hk : k < n - 1), φ (σ ⟨k, hk⟩) = φ (σ ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      exact (map_σ_eq_of_succ φ (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl).symm
  rw [key i.val i.isLt, key j.val j.isLt]

/-- Every homomorphism from a braid group to a commutative group factors through the exponent
sum: it sends a braid `b` to the power of the common value `a` of the generators whose exponent
is the exponent sum of `b`. -/
theorem map_eq_zpow_exponentSum {A : Type*} [CommGroup A] (φ : BraidGroup n →* A) (a : A)
    (ha : ∀ i : Fin (n - 1), φ (σ i) = a) (b : BraidGroup n) :
    φ b = a ^ Multiplicative.toAdd (exponentSum n b) := by
  have h : φ = (zpowersHom A a).comp (exponentSum n) := by
    ext i
    rw [ha i, MonoidHom.comp_apply, exponentSum_σ, zpowersHom_apply]
    simp
  rw [h]
  rfl

/-- The kernel of the exponent sum contains the commutator subgroup. -/
theorem commutator_le_ker_exponentSum (n : ℕ) :
    commutator (BraidGroup n) ≤ (exponentSum n).ker :=
  Abelianization.commutator_subset_ker _

/-- The kernel of the exponent sum is the commutator subgroup of the braid group. -/
theorem ker_exponentSum (n : ℕ) : (exponentSum n).ker = commutator (BraidGroup n) := by
  refine le_antisymm ?_ (commutator_le_ker_exponentSum n)
  intro b hb
  rw [MonoidHom.mem_ker] at hb
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := subsingleton_of_le_one (n := n) (by omega)
    rw [Subsingleton.elim b 1]
    exact one_mem _
  · have h := map_eq_zpow_exponentSum (Abelianization.of (G := BraidGroup n))
      (Abelianization.of (σ (⟨0, by omega⟩ : Fin (n - 1))))
      (fun i => map_σ_eq _ i _) b
    rw [hb] at h
    have h' : Abelianization.of b = 1 := by simpa using h
    rw [← Abelianization.ker_of (G := BraidGroup n)]
    exact h'

end BraidGroup

end Braid
