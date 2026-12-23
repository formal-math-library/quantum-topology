/-
Exponentials of locally nilpotent actions and the conjugates of locally nilpotent elements.
-/
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Conjugates of locally nilpotent elements

If `f` acts locally nilpotently in a representation and `(ad f) ^ 3 x = 0`, the exponential of `f`
turns the action of `x` into that of `x + [f, x] + ½ [f, [f, x]]`, and it is onto.  So the latter
element is locally nilpotent with `x`.  As consequences, brackets and reflections of locally
nilpotent root vectors are locally nilpotent.

## Main results

* `LieAlgebra.exists_pow_apply_eq_zero_conj`: conjugates of locally nilpotent elements.
* `LieAlgebra.exists_pow_apply_eq_zero_lie`: the bracket of two root vectors.
* `LieAlgebra.exists_pow_apply_eq_zero_reflect`: the reflection of a root vector in an
  `sl₂`-pair.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Finset

namespace LieAlgebra

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {V : Type*} [AddCommGroup V] [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V)

/-- The exponential series of an endomorphism at a vector (zero if it has infinitely many
terms). -/
noncomputable def expSum (a : Module.End k V) (w : V) : V :=
  ∑ᶠ n : ℕ, ((n.factorial : k))⁻¹ • (a ^ n) w

omit [CharZero k] in
/-- Higher powers kill what a power kills. -/
theorem pow_apply_eq_zero_of_le {a : Module.End k V} {w : V} {m n : ℕ} (hm : (a ^ m) w = 0)
    (h : m ≤ n) : (a ^ n) w = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, Module.End.mul_apply, hm, map_zero]

omit [CharZero k] in
/-- The exponential series is the partial sum up to a power which kills the vector. -/
theorem expSum_eq_sum {a : Module.End k V} {w : V} {N : ℕ} (hN : (a ^ N) w = 0) :
    expSum a w = ∑ n ∈ range N, ((n.factorial : k))⁻¹ • (a ^ n) w :=
  finsum_eq_sum_of_support_subset _ fun n hn => by
    by_contra h
    exact hn (show ((n.factorial : k))⁻¹ • (a ^ n) w = 0 by
      rw [pow_apply_eq_zero_of_le hN (not_lt.1 (mt mem_range.2 (mt mem_coe.2 h))), smul_zero])

/-- The powers of `f` past an element `x` whose second bracket with `f` commutes with `f`. -/
theorem pow_apply_apply {f x y z : L} (hy : ⁅f, x⁆ = y) (hz : ⁅f, y⁆ = z) (h0 : ⁅f, z⁆ = 0)
    (n : ℕ) (w : V) :
    (ρ f ^ (n + 2)) (ρ x w) = ρ x ((ρ f ^ (n + 2)) w) + ((n : k) + 2) • ρ y ((ρ f ^ (n + 1)) w) +
      (((n : k) + 2) * ((n : k) + 1) / 2) • ρ z ((ρ f ^ n) w) := by
  have c : ∀ (s : L) (u : V), ρ f (ρ s u) = ρ s (ρ f u) + ρ ⁅f, s⁆ u := fun s u => by
    rw [rep_lie_apply]; abel
  have hp : ∀ (m : ℕ) (u : V), ρ f ((ρ f ^ m) u) = (ρ f ^ (m + 1)) u := fun m u => by
    rw [pow_succ', Module.End.mul_apply]
  induction n with
  | zero =>
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, Module.End.one_apply, c x,
      map_add, c y, hy, hz, Nat.cast_zero, zero_add]
    module
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, ← hp (n + 2) (ρ x w), ih]
    simp only [map_add, map_smul, c x, c y, c z, hy, hz, h0, map_zero, LinearMap.zero_apply,
      add_zero, hp, Nat.cast_add, Nat.cast_one, show n + 1 + 1 = n + 2 from rfl,
      show n + 2 + 1 = n + 1 + 2 by omega]
    match_scalars <;> ring

/-- The exponential of `f` intertwines `x` with `x + [f, x] + ½ [f, [f, x]]`. -/
theorem expSum_apply_apply {f x y z : L} (hy : ⁅f, x⁆ = y) (hz : ⁅f, y⁆ = z) (h0 : ⁅f, z⁆ = 0)
    {w : V} {N : ℕ} (hw : (ρ f ^ N) w = 0) :
    expSum (ρ f) (ρ x w) = ρ (x + y + (2 : k)⁻¹ • z) (expSum (ρ f) w) := by
  have h3 : (ρ f ^ (N + 3)) (ρ x w) = 0 :=
    pow_add_apply_eq_zero ρ (r := 3) (n := N) (by simp [hy, hz, h0]) hw
  rw [expSum_eq_sum h3, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  conv_rhs =>
    arg 1; arg 1
    rw [expSum_eq_sum (N := N + 1 + 1 + 1) (pow_apply_eq_zero_of_le hw (by omega)),
      sum_range_succ', sum_range_succ']
  conv_rhs =>
    arg 1; arg 2
    rw [expSum_eq_sum (N := N + 1 + 1) (pow_apply_eq_zero_of_le hw (by omega)), sum_range_succ']
  conv_rhs =>
    arg 2
    rw [expSum_eq_sum (N := N + 1) (pow_apply_eq_zero_of_le hw (by omega))]
  rw [show N + 3 = N + 1 + 1 + 1 from rfl, sum_range_succ', sum_range_succ']
  have hc1 : ρ f (ρ x w) = ρ x (ρ f w) + ρ y w := by rw [← hy, rep_lie_apply]; abel
  have hterm : ∀ n : ℕ, (((n + 1 + 1).factorial : k))⁻¹ • (ρ f ^ (n + 1 + 1)) (ρ x w) =
      ρ x ((((n + 1 + 1).factorial : k))⁻¹ • (ρ f ^ (n + 1 + 1)) w) +
        ρ y ((((n + 1).factorial : k))⁻¹ • (ρ f ^ (n + 1)) w) +
        (2 : k)⁻¹ • ρ z (((n.factorial : k))⁻¹ • (ρ f ^ n) w) := fun n => by
    rw [show n + 1 + 1 = n + 2 from rfl, pow_apply_apply ρ hy hz h0, map_smul, map_smul, map_smul]
    have h1 : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h2 : (n : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h3 : (n : k) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h4 : (n : k) + 1 + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring
  rw [sum_congr rfl fun n _ => hterm n]
  simp only [sum_add_distrib, map_add, map_sum, ← smul_sum, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, Module.End.one_apply,
    hc1]
  abel

omit [CharZero k] in
/-- The exponential of a locally nilpotent element is onto. -/
theorem exists_expSum_eq {f : L} (w : V) {N : ℕ} (hw : (ρ f ^ N) w = 0) :
    ∃ u N', (ρ f ^ N') u = 0 ∧ expSum (ρ f) u = w := by
  suffices ∃ u, (ρ f ^ N) u = 0 ∧ expSum (ρ f) u = w from
    let ⟨u, h⟩ := this; ⟨u, N, h⟩
  induction N generalizing w with
  | zero => exact ⟨w, hw, by rw [expSum_eq_sum hw, range_zero, sum_empty, ← hw]; rfl⟩
  | succ N ih =>
    obtain ⟨u, hu, hue⟩ := ih (∑ n ∈ range N, (((n + 1).factorial : k))⁻¹ • (ρ f ^ (n + 1)) w)
      (by
        rw [map_sum]
        refine sum_eq_zero fun n _ => ?_
        rw [map_smul, ← Module.End.mul_apply, ← pow_add,
          pow_apply_eq_zero_of_le hw (by omega), smul_zero])
    have hu' := pow_apply_eq_zero_of_le hu N.le_succ
    have h : (ρ f ^ (N + 1)) (w - u) = 0 := by rw [map_sub, hw, hu', sub_zero]
    refine ⟨w - u, h, ?_⟩
    rw [expSum_eq_sum h]
    simp only [map_sub, smul_sub, sum_sub_distrib]
    rw [← expSum_eq_sum hu', hue, sum_range_succ']
    simp

/-- The conjugate by a locally nilpotent element of a locally nilpotent element is locally
nilpotent. -/
theorem exists_pow_apply_eq_zero_conj {f x y z : L} (hy : ⁅f, x⁆ = y) (hz : ⁅f, y⁆ = z)
    (h0 : ⁅f, z⁆ = 0) (hf : ∀ w, ∃ n, (ρ f ^ n) w = 0) (hx : ∀ w, ∃ n, (ρ x ^ n) w = 0)
    (w : V) : ∃ n, (ρ (x + y + (2 : k)⁻¹ • z) ^ n) w = 0 := by
  obtain ⟨N, hN⟩ := hf w
  obtain ⟨u, -, -, rfl⟩ := exists_expSum_eq ρ w hN
  obtain ⟨n, hn⟩ := hx u
  refine ⟨n, ?_⟩
  have key : ∀ j, expSum (ρ f) ((ρ x ^ j) u) =
      (ρ (x + y + (2 : k)⁻¹ • z) ^ j) (expSum (ρ f) u) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨M, hM⟩ := hf ((ρ x ^ j) u)
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        expSum_apply_apply ρ hy hz h0 hM, ih]
  rw [← key, hn, expSum_eq_sum (N := 0) (map_zero _), range_zero, sum_empty]

omit [CharZero k] in
/-- A multiple of a locally nilpotent element is locally nilpotent. -/
theorem exists_pow_apply_eq_zero_smul {x : L} (c : k) (hx : ∀ w, ∃ n, (ρ x ^ n) w = 0) (w : V) :
    ∃ n, (ρ (c • x) ^ n) w = 0 := by
  obtain ⟨n, hn⟩ := hx w
  exact ⟨n, by rw [map_smul, smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩

omit [CharZero k] in
/-- The sum of commuting locally nilpotent elements is locally nilpotent. -/
theorem exists_pow_apply_eq_zero_add {a b : L} (hab : ⁅a, b⁆ = 0)
    (ha : ∀ w, ∃ n, (ρ a ^ n) w = 0) (hb : ∀ w, ∃ n, (ρ b ^ n) w = 0) (w : V) :
    ∃ n, (ρ (a + b) ^ n) w = 0 := by
  obtain ⟨p, hp⟩ := ha w
  obtain ⟨q, hq⟩ := hb w
  have hcomm : Commute (ρ a) (ρ b) := by
    have := ρ.map_lie a b
    rw [hab, map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at this
    exact this
  refine ⟨p + q, ?_⟩
  rw [map_add, hcomm.add_pow, LinearMap.sum_apply]
  refine sum_eq_zero fun m _ => ?_
  rcases le_or_gt p m with h | h
  · rw [(Commute.pow_pow hcomm m _).eq, mul_assoc, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
      pow_apply_eq_zero_of_le hp h, smul_zero, map_zero]
  · rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
      map_nsmul, pow_apply_eq_zero_of_le hq (by omega), smul_zero, map_zero]

/-- The bracket of locally nilpotent root vectors: if `[f, x]` commutes with `f` and with `x`, it
is locally nilpotent. -/
theorem exists_pow_apply_eq_zero_lie {f x : L} (hf0 : ⁅f, ⁅f, x⁆⁆ = 0) (hx0 : ⁅x, ⁅f, x⁆⁆ = 0)
    (hf : ∀ w, ∃ n, (ρ f ^ n) w = 0) (hx : ∀ w, ∃ n, (ρ x ^ n) w = 0) (w : V) :
    ∃ n, (ρ ⁅f, x⁆ ^ n) w = 0 := by
  have h := exists_pow_apply_eq_zero_add ρ (a := x + ⁅f, x⁆) (b := (-1 : k) • x)
    (by rw [lie_smul, add_lie, lie_self, zero_add, ← lie_skew, hx0, neg_zero, smul_zero])
    (by simpa using exists_pow_apply_eq_zero_conj ρ rfl hf0 (lie_zero f) hf hx)
    (exists_pow_apply_eq_zero_smul ρ _ hx) w
  rwa [show x + ⁅f, x⁆ + (-1 : k) • x = ⁅f, x⁆ by rw [neg_one_smul]; abel] at h

/-- The reflection of a locally nilpotent element in a locally nilpotent `sl₂`-pair. -/
theorem exists_pow_apply_eq_zero_reflect {e f x z : L} (hee : ⁅e, ⁅e, x⁆⁆ = -((2 : k) • z))
    (hez : ⁅e, z⁆ = 0) (hfx : ⁅f, x⁆ = 0) (hfz : ⁅f, z⁆ = -⁅e, x⁆)
    (hfe : ⁅f, ⁅e, x⁆⁆ = (2 : k) • x) (he : ∀ w, ∃ n, (ρ e ^ n) w = 0)
    (hf : ∀ w, ∃ n, (ρ f ^ n) w = 0) (hx : ∀ w, ∃ n, (ρ x ^ n) w = 0) (w : V) :
    ∃ n, (ρ z ^ n) w = 0 := by
  have h1 : ∀ w, ∃ n, (ρ (x + ⁅e, x⁆ - z) ^ n) w = 0 := fun w => by
    have h := exists_pow_apply_eq_zero_conj ρ rfl hee (by rw [lie_neg, lie_smul, hez]; simp)
      he hx w
    rwa [show x + ⁅e, x⁆ + (2 : k)⁻¹ • -((2 : k) • z) = x + ⁅e, x⁆ - z by
      rw [smul_neg, inv_smul_smul₀ (two_ne_zero' k), sub_eq_add_neg]] at h
  have hy : ⁅(-1 : k) • f, x + ⁅e, x⁆ - z⁆ = -((2 : k) • x) - ⁅e, x⁆ := by
    rw [smul_lie, lie_sub, lie_add, hfx, hfe, hfz, neg_one_smul]
    abel
  have hz : ⁅(-1 : k) • f, -((2 : k) • x) - ⁅e, x⁆⁆ = (2 : k) • x := by
    rw [smul_lie, lie_sub, lie_neg, lie_smul, hfx, hfe, neg_one_smul, smul_zero, neg_zero,
      zero_sub, neg_neg]
  have h2 := exists_pow_apply_eq_zero_conj ρ hy hz (by rw [lie_smul, smul_lie, hfx]; simp)
    (exists_pow_apply_eq_zero_smul ρ _ hf) h1
  have h3 := exists_pow_apply_eq_zero_smul ρ (-1 : k) h2 w
  rwa [show (-1 : k) • (x + ⁅e, x⁆ - z + (-((2 : k) • x) - ⁅e, x⁆) +
      (2 : k)⁻¹ • ((2 : k) • x)) = z by
    rw [inv_smul_smul₀ (two_ne_zero' k), neg_one_smul, two_smul]; abel] at h3

end LieAlgebra
