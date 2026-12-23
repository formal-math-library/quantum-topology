import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exponentials of divided powers

A family `d_n` of endomorphisms of a module behaves like the divided powers of one endomorphism if
`d_0 = 1` and `d_m d_n = (m + n choose m) d_(m+n)`. If moreover each vector is killed by almost all
`d_n`, then `exp(a) = ∑ a^n d_n` is a homomorphism from the additive group of the ring to the
automorphisms of the module.
-/

namespace ComplementaryLemmas.KacMoodyGroup

/-- A sum over a square whose terms vanish beyond the antidiagonal is a sum over antidiagonals. -/
lemma sum_square {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M)
    (hf : ∀ m n, N ≤ m + n → f m n = 0) :
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, f m n =
      ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
  rw [← Finset.sum_product', ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.1 + p.2 < N)
    fun p _ hp ↦ not_le.1 fun h ↦ hp (hf _ _ h), ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range N) (g := fun p : ℕ × ℕ ↦ p.1 + p.2) fun p hp ↦ by
      simpa using (Finset.mem_filter.1 hp).2]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  have := Finset.mem_range.1 hk
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  omega

section Power

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The divided power `x^n / n!` of an endomorphism of a vector space. -/
def dividedPower (x : Module.End F V) (n : ℕ) : Module.End F V := (n.factorial : F)⁻¹ • x ^ n

/-- The zeroth divided power is the identity. -/
lemma dividedPower_zero (x : Module.End F V) : dividedPower x 0 = 1 := by
  rw [dividedPower, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]

/-- The powers in terms of the divided powers. -/
lemma pow_eq_dividedPower [CharZero F] (x : Module.End F V) (n : ℕ) (v : V) :
    ((x.restrictScalars ℤ) ^ n) v = (n.factorial : ℤ) • dividedPower x n v := by
  rw [Module.End.pow_apply, show (x.restrictScalars ℤ)^[n] v = (x ^ n) v from
    (Module.End.pow_apply x n v).symm, dividedPower, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul F, smul_smul, Int.cast_natCast,
    mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]

end Power

/-- A family of endomorphisms with the laws of the divided powers of a locally nilpotent
endomorphism. -/
structure DividedFamily (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The `n`-th divided power. -/
  op : ℕ → Module.End R M
  op_zero : op 0 = 1
  op_mul (m n : ℕ) : op m * op n = (m + n).choose m • op (m + n)
  finite (v : M) : ∃ N, ∀ n, N ≤ n → op n v = 0

namespace DividedFamily

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (d : DividedFamily R M)

open Classical in
/-- The sum `∑ a^n d_n v`. -/
noncomputable def expFun (a : R) (v : M) : M :=
  ∑ n ∈ Finset.range (Nat.find (d.finite v)), a ^ n • d.op n v

/-- The sum `∑ a^n d_n v` may be taken over each range beyond which the terms vanish. -/
lemma expFun_eq (a : R) {v : M} {N : ℕ} (h : ∀ n, N ≤ n → d.op n v = 0) :
    d.expFun a v = ∑ n ∈ Finset.range N, a ^ n • d.op n v := by
  classical
  refine Finset.sum_subset (Finset.range_mono (Nat.find_min' _ h)) fun n _ hn ↦ ?_
  rw [Nat.find_spec (d.finite v) n (by simpa using hn), smul_zero]

/-- The automorphism `∑ a^n d_n`, as a linear map. -/
noncomputable def expLin (a : R) : Module.End R M where
  toFun := d.expFun a
  map_add' v w := by
    obtain ⟨N, hN⟩ := d.finite v
    obtain ⟨N', hN'⟩ := d.finite w
    have h1 : ∀ n, max N N' ≤ n → d.op n v = 0 := fun n hn ↦ hN n ((le_max_left _ _).trans hn)
    have h2 : ∀ n, max N N' ≤ n → d.op n w = 0 := fun n hn ↦ hN' n ((le_max_right _ _).trans hn)
    rw [d.expFun_eq a h1, d.expFun_eq a h2, ← Finset.sum_add_distrib, d.expFun_eq a
      (N := max N N') fun n hn ↦ by rw [map_add, h1 n hn, h2 n hn, add_zero]]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_add, smul_add]
  map_smul' c v := by
    obtain ⟨N, hN⟩ := d.finite v
    rw [d.expFun_eq a hN, d.expFun_eq a (N := N) fun n hn ↦ by rw [map_smul, hN n hn, smul_zero],
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_comm]

/-- The values of the exponential. -/
lemma expLin_eq (a : R) {v : M} {N : ℕ} (h : ∀ n, N ≤ n → d.op n v = 0) :
    d.expLin a v = ∑ n ∈ Finset.range N, a ^ n • d.op n v := d.expFun_eq a h

/-- The exponential of zero is the identity. -/
lemma expLin_zero : d.expLin 0 = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := d.finite v
  rw [d.expLin_eq 0 fun n hn ↦ hN n ((Nat.le_succ N).trans hn), Finset.sum_range_succ']
  simp [d.op_zero]

/-- Exponentials turn sums into products. -/
lemma expLin_add (a b : R) : d.expLin (a + b) = d.expLin a * d.expLin b := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := d.finite v
  have h (n m : ℕ) : d.op m (d.op n v) = (m + n).choose m • d.op (m + n) v := by
    rw [← Module.End.mul_apply, d.op_mul, LinearMap.smul_apply]
  have h1 (n m : ℕ) (hm : N ≤ m) : d.op m (d.op n v) = 0 := by
    rw [h, hN _ (hm.trans (Nat.le_add_right m n)), smul_zero]
  have h2 (m n : ℕ) : b ^ n • a ^ m • d.op m (d.op n v) =
      ((a ^ m * b ^ n) * ((m + n).choose m : R)) • d.op (m + n) v := by
    rw [h, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul]
    congr 1
    ring
  rw [Module.End.mul_apply, d.expLin_eq _ hN, d.expLin_eq _ hN, map_sum]
  simp only [map_smul, d.expLin_eq a (h1 _), Finset.smul_sum, h2]
  rw [Finset.sum_comm, sum_square N _ fun m n hmn ↦ by rw [hN _ hmn, smul_zero]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(Commute.all a b).add_pow', Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal.1 hp, nsmul_eq_mul, mul_comm]

/-- The exponentials `exp(a) = ∑ a^n d_n`, as a homomorphism from the additive group of the ring to
the automorphisms of the module. -/
noncomputable def exp : Multiplicative R →* (M ≃ₗ[R] M) where
  toFun a := LinearEquiv.ofLinearMap (d.expLin a.toAdd) (d.expLin (-a.toAdd))
    (by rw [← Module.End.mul_eq_comp, ← expLin_add, add_neg_cancel, expLin_zero]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← expLin_add, neg_add_cancel, expLin_zero]; rfl)
  map_one' := LinearEquiv.ext fun v ↦ LinearMap.congr_fun d.expLin_zero v
  map_mul' a b := LinearEquiv.ext fun v ↦ LinearMap.congr_fun (d.expLin_add a.toAdd b.toAdd) v

/-- The values of the exponential. -/
lemma exp_apply (a : R) {v : M} {N : ℕ} (h : ∀ n, N ≤ n → d.op n v = 0) :
    d.exp (.ofAdd a) v = ∑ n ∈ Finset.range N, a ^ n • d.op n v := d.expFun_eq a h

/-- Families with the same members are equal. -/
@[ext] lemma ext {d d' : DividedFamily R M} (h : ∀ n, d.op n = d'.op n) : d = d' := by
  cases d
  cases d'
  congr
  exact funext h

section Field

variable {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] (x : Module.End F V)
  (hx : ∀ v, ∃ n, (x ^ n) v = 0)

/-- The divided powers `x^n / n!` of a locally nilpotent endomorphism of a vector space over a field
of characteristic zero. -/
def ofNilpotent : DividedFamily F V where
  op := dividedPower x
  op_zero := dividedPower_zero x
  op_mul m n := by
    rw [dividedPower, dividedPower, dividedPower, smul_mul_smul_comm, ← pow_add,
      ← Nat.cast_smul_eq_nsmul F, smul_smul]
    congr 1
    have h := congrArg (Nat.cast (R := F)) (Nat.add_choose_mul_factorial_mul_factorial m n)
    rw [← Nat.choose_symm_add] at h
    push_cast at h
    have h1 : (m.factorial : F) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h2 : (n.factorial : F) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h3 : ((m + n).factorial : F) ≠ 0 := by exact_mod_cast (m + n).factorial_ne_zero
    field_simp
    linear_combination -h
  finite v := by
    obtain ⟨N, hN⟩ := hx v
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dividedPower, LinearMap.smul_apply, ← Nat.sub_add_cancel hn, pow_add, Module.End.mul_apply,
      hN, map_zero, smul_zero]

end Field

end DividedFamily

end ComplementaryLemmas.KacMoodyGroup
