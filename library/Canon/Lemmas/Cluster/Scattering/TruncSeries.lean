/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Lemmas.Cluster.PathOrdered
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The truncated quantum torus of a skew-symmetric matrix

The series in the monomials `z ^ p*(n)` of a quantum torus, truncated in the degree `N`: the ring
in which `e a * e b = q ^ ⟨b, p*(a)⟩ • e (a + b)`. A monomial `z ^ m` is conjugated by a unit `g`
with constant term `1` to `z ^ m` times the series `act m g 1`, and this recovers the composition
`Cluster.crossingComp` of wall-crossing automorphisms.

## Main definitions

* `Cluster.Trunc B q N`: the ring of truncated series.
* `Cluster.Trunc.act m g P`: the series `P'` with `g⁻¹ * (z ^ m * P) * g = z ^ m * P'`.
* `Cluster.Trunc.toPowerSeries m P`: the coefficients of `z ^ m * P` on the monomials
  `z ^ (m + p*(ν))`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The pairing `⟨b, p*(a)⟩` of two degrees. -/
noncomputable def degreePairing (B : Matrix ι ex ℤ) (a b : ex →₀ ℕ) : ℤ :=
  wallHeight b (wallExponent B a)

omit [Fintype ι] in
/-- The covector of a degree is additive. -/
theorem wallNormal_add (a b : ex →₀ ℕ) :
    (wallNormal (a + b) : ι → ℤ) = wallNormal a + wallNormal b := by
  funext i
  by_cases hi : i ∈ ex
  · simp only [Pi.add_apply, wallNormal_coe _ ⟨i, hi⟩]
    simp
  · simp [wallNormal_of_notMem _ hi]

omit [Fintype ι] in
/-- The covector of the degree zero is zero. -/
theorem wallNormal_zero : (wallNormal (0 : ex →₀ ℕ) : ι → ℤ) = 0 := by
  funext i
  by_cases hi : i ∈ ex
  · simp [wallNormal_coe _ ⟨i, hi⟩]
  · simp [wallNormal_of_notMem _ hi]

/-- The height is additive in the degree. -/
theorem wallHeight_add (a b : ex →₀ ℕ) (m : ι → ℤ) :
    wallHeight (a + b) m = wallHeight a m + wallHeight b m := by
  simp [wallHeight, wallNormal_add, dotProduct_add]

/-- The height is additive in the exponent. -/
theorem wallHeight_add_right (a : ex →₀ ℕ) (m m' : ι → ℤ) :
    wallHeight a (m + m') = wallHeight a m + wallHeight a m' :=
  add_dotProduct _ _ _

/-- The height in the degree zero is zero. -/
theorem wallHeight_zero (m : ι → ℤ) : wallHeight (0 : ex →₀ ℕ) m = 0 := by
  simp [wallHeight, wallNormal_zero]

/-- The height at the exponent zero is zero. -/
theorem wallHeight_zero_right (a : ex →₀ ℕ) : wallHeight a (0 : ι → ℤ) = 0 :=
  zero_dotProduct _

variable {B : Matrix ι ex ℤ}

/-- The pairing is additive on the left. -/
theorem degreePairing_add_left (a b c : ex →₀ ℕ) :
    degreePairing B (a + b) c = degreePairing B a c + degreePairing B b c := by
  simp [degreePairing, wallExponent_add, wallHeight_add_right]

/-- The pairing is additive on the right. -/
theorem degreePairing_add_right (a b c : ex →₀ ℕ) :
    degreePairing B a (b + c) = degreePairing B a b + degreePairing B a c := by
  simp [degreePairing, wallHeight_add]

/-- The pairing with zero on the left vanishes. -/
theorem degreePairing_zero_left (b : ex →₀ ℕ) : degreePairing B 0 b = 0 := by
  simp [degreePairing, wallExponent_zero, wallHeight_zero_right]

/-- The pairing with zero on the right vanishes. -/
theorem degreePairing_zero_right (a : ex →₀ ℕ) : degreePairing B a 0 = 0 := by
  simp [degreePairing, wallHeight_zero]

/-- A degree pairs to zero with itself. -/
theorem degreePairing_self (hB : ∀ i j : ex, B i j = -B j i) (a : ex →₀ ℕ) :
    degreePairing B a a = 0 :=
  wallExponent_dotProduct_wallNormal hB a

/-- The pairing is skew-symmetric. -/
theorem degreePairing_comm (hB : ∀ i j : ex, B i j = -B j i) (a b : ex →₀ ℕ) :
    degreePairing B b a = -degreePairing B a b := by
  have h := degreePairing_self hB (a + b)
  rw [degreePairing_add_left, degreePairing_add_right, degreePairing_add_right,
    degreePairing_self hB, degreePairing_self hB] at h
  linarith

/-- Sums over the decompositions of a degree in three parts, taken in either order. -/
theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] {α : Type*} [DecidableEq α]
    (F : (α →₀ ℕ) → (α →₀ ℕ) → (α →₀ ℕ) → M) (n : α →₀ ℕ) :
    (∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.1, F r.1 r.2 p.2) =
      ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.2, F p.1 r.1 r.2 := by
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
  all_goals
    simp +contextual only [Finset.mem_sigma, mem_antidiagonal, true_and, and_imp, implies_true,
      add_assoc, Prod.forall, Sigma.forall]
    try simp +contextual [← add_assoc]

/-- The series of the quantum torus of `B` in the degrees at most `N`, with parameter `q`. -/
@[ext]
structure Trunc (B : Matrix ι ex ℤ) {K : Type*} [Field K] (q : Kˣ) (N : ℕ) where
  /-- The coefficient in a degree. -/
  coeff : (ex →₀ ℕ) → K
  /-- There is no coefficient above the degree `N`. -/
  eq_zero_of_lt : ∀ n, N < n.degree → coeff n = 0

namespace Trunc

variable {K : Type*} [Field K] {q : Kˣ} {N : ℕ}

open Classical in
/-- The truncation of a family of coefficients. -/
noncomputable def mk' (f : (ex →₀ ℕ) → K) : Trunc B q N where
  coeff n := if n.degree ≤ N then f n else 0
  eq_zero_of_lt _ hn := if_neg hn.not_ge

omit [Fintype ι] in
theorem coeff_mk' (f : (ex →₀ ℕ) → K) {n : ex →₀ ℕ} (hn : n.degree ≤ N) :
    (mk' f : Trunc B q N).coeff n = f n :=
  if_pos hn

omit [Fintype ι] in
/-- Two series are equal when they agree in the degrees at most `N`. -/
theorem ext_of_le {f g : Trunc B q N} (h : ∀ n, n.degree ≤ N → f.coeff n = g.coeff n) : f = g := by
  ext n
  by_cases hn : n.degree ≤ N
  · exact h n hn
  · rw [f.eq_zero_of_lt n (not_le.1 hn), g.eq_zero_of_lt n (not_le.1 hn)]

instance : Zero (Trunc B q N) := ⟨⟨0, fun _ _ => rfl⟩⟩
instance : Add (Trunc B q N) :=
  ⟨fun f g => ⟨f.coeff + g.coeff, fun n hn => by
    simp [f.eq_zero_of_lt n hn, g.eq_zero_of_lt n hn]⟩⟩
instance : Neg (Trunc B q N) :=
  ⟨fun f => ⟨-f.coeff, fun n hn => by simp [f.eq_zero_of_lt n hn]⟩⟩
open Classical in
noncomputable instance : One (Trunc B q N) :=
  ⟨⟨fun n => if n = 0 then 1 else 0, fun n hn => if_neg fun h => by simp [h] at hn⟩⟩
open Classical in
noncomputable instance : Mul (Trunc B q N) :=
  ⟨fun f g => mk' fun n => ∑ p ∈ antidiagonal n,
    ((q ^ degreePairing B p.1 p.2 : Kˣ) : K) * f.coeff p.1 * g.coeff p.2⟩

omit [Fintype ι] in
@[simp] theorem coeff_zero (n : ex →₀ ℕ) : (0 : Trunc B q N).coeff n = 0 := rfl
omit [Fintype ι] in
@[simp] theorem coeff_add (f g : Trunc B q N) (n : ex →₀ ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
omit [Fintype ι] in
@[simp] theorem coeff_neg (f : Trunc B q N) (n : ex →₀ ℕ) : (-f).coeff n = -f.coeff n := rfl

omit [Fintype ι] in
theorem coeff_one [DecidableEq (ex →₀ ℕ)] (n : ex →₀ ℕ) :
    (1 : Trunc B q N).coeff n = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

omit [Fintype ι] in
@[simp] theorem coeff_one_zero : (1 : Trunc B q N).coeff 0 = 1 := by
  classical
  simp [coeff_one]

omit [Fintype ι] in
theorem coeff_one_of_ne {n : ex →₀ ℕ} (hn : n ≠ 0) : (1 : Trunc B q N).coeff n = 0 := by
  classical
  simp [coeff_one, hn]

theorem coeff_mul [DecidableEq ι] (f g : Trunc B q N) {n : ex →₀ ℕ} (hn : n.degree ≤ N) :
    (f * g).coeff n = ∑ p ∈ antidiagonal n,
      ((q ^ degreePairing B p.1 p.2 : Kˣ) : K) * f.coeff p.1 * g.coeff p.2 := by
  refine (coeff_mk' (B := B) (q := q) _ hn).trans ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp [mem_antidiagonal]

omit [Fintype ι] in
/-- The degrees of the parts of a degree at most `N` are at most `N`. -/
theorem degree_le_of_mem_antidiagonal [DecidableEq ι] {n : ex →₀ ℕ}
    {p : (ex →₀ ℕ) × (ex →₀ ℕ)} (hp : p ∈ antidiagonal n) :
    p.1.degree ≤ n.degree ∧ p.2.degree ≤ n.degree := by
  rw [← mem_antidiagonal.1 hp, map_add]
  omega

private theorem zpow_add_coe (a b : ℤ) :
    ((q ^ (a + b) : Kˣ) : K) = ((q ^ a : Kˣ) : K) * ((q ^ b : Kˣ) : K) := by
  rw [zpow_add, Units.val_mul]

theorem one_mul' (f : Trunc B q N) : 1 * f = f := by
  classical
  refine ext_of_le fun n hn => ?_
  rw [coeff_mul _ _ hn, Finset.sum_eq_single (0, n)]
  · simp [degreePairing_zero_left]
  · intro p hp hne
    have : p.1 ≠ 0 := fun h => hne (Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp))
    simp [coeff_one_of_ne this]
  · intro h
    exact absurd (mem_antidiagonal.2 (zero_add n)) h

theorem mul_one' (f : Trunc B q N) : f * 1 = f := by
  classical
  refine ext_of_le fun n hn => ?_
  rw [coeff_mul _ _ hn, Finset.sum_eq_single (n, 0)]
  · simp [degreePairing_zero_right]
  · intro p hp hne
    have : p.2 ≠ 0 := fun h => hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 hp) h)
    simp [coeff_one_of_ne this]
  · intro h
    exact absurd (mem_antidiagonal.2 (add_zero n)) h

theorem mul_assoc' (f g h : Trunc B q N) : f * g * h = f * (g * h) := by
  classical
  refine ext_of_le fun n hn => ?_
  rw [coeff_mul _ _ hn, coeff_mul _ _ hn]
  have hl : ∀ p ∈ antidiagonal n,
      ((q ^ degreePairing B p.1 p.2 : Kˣ) : K) * (f * g).coeff p.1 * h.coeff p.2 =
        ∑ r ∈ antidiagonal p.1, ((q ^ (degreePairing B r.1 r.2 + degreePairing B r.1 p.2 +
          degreePairing B r.2 p.2) : Kˣ) : K) * f.coeff r.1 * g.coeff r.2 * h.coeff p.2 := by
    intro p hp
    rw [coeff_mul _ _ ((degree_le_of_mem_antidiagonal hp).1.trans hn), Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mem_antidiagonal.1 hr, degreePairing_add_left, zpow_add_coe, zpow_add_coe,
      zpow_add_coe]
    ring
  have hr : ∀ p ∈ antidiagonal n,
      ((q ^ degreePairing B p.1 p.2 : Kˣ) : K) * f.coeff p.1 * (g * h).coeff p.2 =
        ∑ r ∈ antidiagonal p.2, ((q ^ (degreePairing B p.1 r.1 + degreePairing B p.1 r.2 +
          degreePairing B r.1 r.2) : Kˣ) : K) * f.coeff p.1 * g.coeff r.1 * h.coeff r.2 := by
    intro p hp
    rw [coeff_mul _ _ ((degree_le_of_mem_antidiagonal hp).2.trans hn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mem_antidiagonal.1 hr, degreePairing_add_right, zpow_add_coe, zpow_add_coe,
      zpow_add_coe]
    ring
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr,
    sum_antidiagonal_assoc (fun a b c => ((q ^ (degreePairing B a b + degreePairing B a c +
      degreePairing B b c) : Kˣ) : K) * f.coeff a * g.coeff b * h.coeff c)]

noncomputable instance : Ring (Trunc B q N) where
  add_assoc f g h := by ext n; simp [add_assoc]
  zero_add f := by ext n; simp
  add_zero f := by ext n; simp
  add_comm f g := by ext n; simp [add_comm]
  neg_add_cancel f := by ext n; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib f g h := by
    classical
    refine ext_of_le fun n hn => ?_
    simp only [coeff_add, coeff_mul _ _ hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  right_distrib f g h := by
    classical
    refine ext_of_le fun n hn => ?_
    simp only [coeff_add, coeff_mul _ _ hn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  zero_mul f := by
    classical
    refine ext_of_le fun n hn => ?_
    simp [coeff_mul _ _ hn]
  mul_zero f := by
    classical
    refine ext_of_le fun n hn => ?_
    simp [coeff_mul _ _ hn]

@[simp] theorem coeff_sub (f g : Trunc B q N) (n : ex →₀ ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

/-- The lowest degree in which a power of a series without constant term can be non-zero. -/
theorem coeff_pow_eq_zero {f : Trunc B q N} (hf : f.coeff 0 = 0) (k : ℕ) :
    ∀ n : ex →₀ ℕ, n.degree < k → (f ^ k).coeff n = 0 := by
  classical
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    by_cases hN : n.degree ≤ N
    · rw [pow_succ, coeff_mul _ _ hN]
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases eq_or_ne p.2 0 with h | h
      · simp [h, hf]
      · have h2 : 0 < p.2.degree :=
          Nat.pos_of_ne_zero fun h0 => h ((Finsupp.degree_eq_zero_iff _).1 h0)
        have h3 : p.1.degree + p.2.degree = n.degree := by
          rw [← mem_antidiagonal.1 hp, map_add]
        simp [ih p.1 (by omega)]
    · exact (f ^ (k + 1)).eq_zero_of_lt n (not_le.1 hN)

/-- A series without constant term is nilpotent. -/
theorem pow_eq_zero {f : Trunc B q N} (hf : f.coeff 0 = 0) {k : ℕ} (hk : N < k) : f ^ k = 0 :=
  ext_of_le fun n hn => coeff_pow_eq_zero hf k n (hn.trans_lt hk)

/-- A series with constant term `1` is invertible. -/
theorem isUnit_of_coeff_zero {f : Trunc B q N} (hf : f.coeff 0 = 1) : IsUnit f := by
  have h : IsNilpotent (1 - f) := ⟨N + 1, pow_eq_zero (by simp [hf]) N.lt_succ_self⟩
  simpa using h.isUnit_one_sub

/-- A series with constant term `1`, as a unit. -/
noncomputable def unit (f : Trunc B q N) (hf : f.coeff 0 = 1) : (Trunc B q N)ˣ :=
  (isUnit_of_coeff_zero hf).unit

/-! ### Conjugation of monomials -/

/-- Moving a series across the monomial `z ^ m`: `f * z ^ m = z ^ m * twist m f`. -/
noncomputable def twist (m : ι → ℤ) : Trunc B q N →+* Trunc B q N where
  toFun f := ⟨fun n => ((q ^ (-2 * wallHeight n m) : Kˣ) : K) * f.coeff n,
    fun n hn => by simp [f.eq_zero_of_lt n hn]⟩
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]
  map_one' := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [wallHeight_zero]
    · simp [coeff_one_of_ne hn]
  map_mul' f g := by
    classical
    refine ext_of_le fun n hn => ?_
    simp only [coeff_mul _ _ hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, wallHeight_add, mul_add, zpow_add_coe]
    ring

theorem coeff_twist (m : ι → ℤ) (f : Trunc B q N) (n : ex →₀ ℕ) :
    (twist m f).coeff n = ((q ^ (-2 * wallHeight n m) : Kˣ) : K) * f.coeff n :=
  rfl

/-- The series `P'` with `g⁻¹ * (z ^ m * P) * g = z ^ m * P'`. -/
noncomputable def act (m : ι → ℤ) (g : (Trunc B q N)ˣ) (P : Trunc B q N) : Trunc B q N :=
  twist m ((g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) * P * g

/-- Conjugation by a product is the composite of the conjugations, the left factor first. -/
theorem act_mul (m : ι → ℤ) (g h : (Trunc B q N)ˣ) (P : Trunc B q N) :
    act m (g * h) P = act m h (act m g P) := by
  simp [act, mul_assoc]

/-- The coefficients of `z ^ m * P` on the monomials `z ^ (m + p*(ν))`. -/
noncomputable def toPowerSeries (m : ι → ℤ) (P : Trunc B q N) : MvPowerSeries ex K :=
  fun ν => ((q ^ wallHeight ν m : Kˣ) : K) * P.coeff ν

theorem coeff_toPowerSeries (m : ι → ℤ) (P : Trunc B q N) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (toPowerSeries m P) = ((q ^ wallHeight ν m : Kˣ) : K) * P.coeff ν :=
  rfl

/-- The automorphism of the quantum torus by conjugation with a unit, recorded by its values on
monomials. -/
noncomputable def automorphism (g : (Trunc B q N)ˣ) : (ι → ℤ) → MvPowerSeries ex K :=
  fun m => toPowerSeries m (act m g 1)

/-- Conjugation of `z ^ m * P` in the coefficients: it applies to every monomial the value of
the automorphism. -/
theorem coeff_toPowerSeries_act [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i) (m : ι → ℤ)
    (g : (Trunc B q N)ˣ) (P : Trunc B q N) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (toPowerSeries m (act m g P)) = ∑ p ∈ antidiagonal ν,
      MvPowerSeries.coeff p.1 (toPowerSeries m P) *
        MvPowerSeries.coeff p.2 (automorphism g (m + wallExponent B p.1)) := by
  classical
  set h : Trunc B q N := ((g⁻¹ : (Trunc B q N)ˣ) : Trunc B q N) with hh
  set u : Trunc B q N := ((g : (Trunc B q N)ˣ) : Trunc B q N) with hu
  have hl : MvPowerSeries.coeff ν (toPowerSeries m (act m g P)) =
      ∑ p ∈ antidiagonal ν, ∑ r ∈ antidiagonal p.1, ((q ^ (wallHeight r.1 m + wallHeight r.2 m +
        wallHeight p.2 m - 2 * wallHeight r.1 m + degreePairing B r.1 r.2 +
          degreePairing B r.1 p.2 + degreePairing B r.2 p.2) : Kˣ) : K) *
        h.coeff r.1 * P.coeff r.2 * u.coeff p.2 := by
    rw [coeff_toPowerSeries, act, coeff_mul _ _ hν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_mul _ _ ((degree_le_of_mem_antidiagonal hp).1.trans hν), Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mem_antidiagonal.1 hp, ← mem_antidiagonal.1 hr, coeff_twist, wallHeight_add,
      wallHeight_add, degreePairing_add_left, ← hh, ← hu, sub_eq_add_neg, ← neg_mul]
    simp only [zpow_add_coe]
    ring
  have hr : ∀ p ∈ antidiagonal ν, MvPowerSeries.coeff p.1 (toPowerSeries m P) *
      MvPowerSeries.coeff p.2 (automorphism g (m + wallExponent B p.1)) =
        ∑ r ∈ antidiagonal p.2, ((q ^ (wallHeight r.1 m + wallHeight p.1 m +
        wallHeight r.2 m - 2 * wallHeight r.1 m + degreePairing B r.1 p.1 +
          degreePairing B r.1 r.2 + degreePairing B p.1 r.2) : Kˣ) : K) *
        h.coeff r.1 * P.coeff p.1 * u.coeff r.2 := by
    intro p hp
    rw [automorphism, coeff_toPowerSeries, coeff_toPowerSeries, act, mul_one,
      coeff_mul _ _ ((degree_le_of_mem_antidiagonal hp).2.trans hν), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mem_antidiagonal.1 hr, coeff_twist, ← hh, ← hu]
    have hexp : wallHeight r.1 m + wallHeight p.1 m + wallHeight r.2 m - 2 * wallHeight r.1 m +
        degreePairing B r.1 p.1 + degreePairing B r.1 r.2 + degreePairing B p.1 r.2 =
          wallHeight p.1 m + wallHeight (r.1 + r.2) (m + wallExponent B p.1) +
            degreePairing B r.1 r.2 + -2 * wallHeight r.1 (m + wallExponent B p.1) := by
      rw [wallHeight_add, wallHeight_add_right, wallHeight_add_right, degreePairing_comm hB p.1 r.1]
      simp only [degreePairing]
      ring
    rw [hexp]
    simp only [zpow_add_coe]
    ring
  rw [hl, Finset.sum_congr rfl hr]
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ => ⟨(b, a + c), (a, c)⟩)
    (fun ⟨⟨b, _⟩, ⟨a, c⟩⟩ => ⟨(a + b, c), (a, b)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, c⟩, ⟨a, b⟩⟩
    simp only [Finset.mem_sigma, mem_antidiagonal]
    rintro ⟨rfl, rfl⟩
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨b, x⟩, ⟨a, c⟩⟩
    simp only [Finset.mem_sigma, mem_antidiagonal]
    rintro ⟨rfl, rfl⟩
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨x, c⟩, ⟨a, b⟩⟩
    simp only [Finset.mem_sigma, mem_antidiagonal]
    rintro ⟨-, rfl⟩
    rfl
  · rintro ⟨⟨b, x⟩, ⟨a, c⟩⟩
    simp only [Finset.mem_sigma, mem_antidiagonal]
    rintro ⟨-, rfl⟩
    rfl
  · rintro ⟨⟨x, c⟩, ⟨a, b⟩⟩ -
    rfl

end Trunc

end Cluster
