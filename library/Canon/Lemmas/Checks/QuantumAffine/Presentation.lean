import Canon.Lemmas.Checks.QuantumAffine.ExpSeries
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Int.Order.Units

/-!
# The quantum affine algebra by the relations of Chari and Pressley

Chari and Pressley present the quantum affine algebra by generators `x^±_{i,r}`, `h_{i,r}`,
`k_i^{±1}`, `c^{±1/2}` and relations, among which there is none between the `h_{i,r}`. The library's
`QuantumGroup.QuantumAffine` asks in addition that `h_{i,r}` and `h_{j,t}` commute, up to a
combination of powers of `c` for `r + t = 0`. This follows from the other relations as soon as their
denominators `q_i - q_i⁻¹` are not zero: the bracket of `h_{i,r}` with the series of the
`φ^±_{j,n}` comes from its brackets with the `x^±_{j,l}`, and the `h_{j,t}` are the coefficients of
the logarithm of that series.

## Main definitions

* `Checks.QuantumAffine.Generators.IsDrinfeld`: the relations of the source, for elements of any
  algebra. The exponential in the `φ^±_{i,r}` is multiplied out (`expSeries`).

## Main results

* `Checks.QuantumAffine.Generators.IsDrinfeld.h_h`: the relation between the `h_{i,r}`.
* `Checks.QuantumAffine.isDrinfeld_generators`, `Checks.QuantumAffine.existsUnique_algHom`: the
  library's algebra is the algebra with the generators and relations of the source.
* `Checks.QuantumAffine.phi_generators`: its elements `φ^±_{i,r}` are those of the source.
-/

namespace Checks.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine Finset

variable {I : Type*} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Elements of an algebra in the places of the generators: `x s i r` for `x^s_{i,r}`, `h i r` for
`h_{i,r}`, where `h i 0` plays no role, `k i` for `k_i` and `c` for `c^{1/2}`. -/
structure Generators (I : Type*) (A : Type*) [Ring A] where
  /-- The elements `x^s_{i,r}`. -/
  x : ℤˣ → I → ℤ → A
  /-- The elements `h_{i,r}`, `r ≠ 0`. -/
  h : I → ℤ → A
  /-- The elements `k_i`. -/
  k : I → Aˣ
  /-- The element `c^{1/2}`. -/
  c : Aˣ

namespace Generators

variable (G : Generators I A) (C : CartanDatum I) (q : ℂˣ)

/-- The element `φ^s_{i,r}`, the coefficient of `u ^ r` in
`k_i^s exp (s (q_i - q_i⁻¹) ∑_{m ≥ 1} h_{i,s m} u ^ (s m))`. -/
noncomputable def phi (s : ℤˣ) (i : I) (r : ℤ) : A :=
  if 0 ≤ (s : ℤ) * r then ((G.k i ^ (s : ℤ) : Aˣ) : A) * expSeries (fun m : ℕ =>
    (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) • G.h i ((s : ℤ) * m)) r.natAbs
  else 0

/-- The defining relations of Chari and Pressley. -/
structure IsDrinfeld : Prop where
  /-- `c^{1/2}` is central. -/
  c_x : ∀ s i r, Commute (G.c : A) (G.x s i r)
  /-- `c^{1/2}` is central. -/
  c_h : ∀ i r, r ≠ 0 → Commute (G.c : A) (G.h i r)
  /-- `c^{1/2}` is central. -/
  c_k : ∀ i, Commute (G.c : A) (G.k i)
  /-- The `k_i` commute. -/
  k_k : ∀ i j, Commute (G.k i : A) (G.k j)
  /-- The `k_i` commute with the `h_{j,r}`. -/
  k_h : ∀ i j r, r ≠ 0 → Commute (G.k i : A) (G.h j r)
  /-- `k_i x^s_{j,r} k_i⁻¹ = q_i^{s a_ij} x^s_{j,r}`. -/
  k_x : ∀ (s : ℤˣ) i j r, (G.k i : A) * G.x s j r * ((G.k i)⁻¹ : Aˣ) =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • G.x s j r
  /-- `[h_{i,r}, x^s_{j,l}] = s r⁻¹ [r a_ij]_{q_i} c^{-s |r| / 2} x^s_{j,r+l}`. -/
  h_x : ∀ (s : ℤˣ) i j r l, r ≠ 0 → ⁅G.h i r, G.x s j l⁆ =
    (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)) •
      (((G.c ^ (-((s : ℤ) * |r|)) : Aˣ) : A) * G.x s j (r + l))
  /-- The quadratic relation. -/
  x_x : ∀ (s : ℤˣ) i j r l, G.x s i (r + 1) * G.x s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (G.x s j l * G.x s i (r + 1)) =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (G.x s i r * G.x s j (l + 1)) -
      G.x s j (l + 1) * G.x s i r
  /-- `(q_i - q_i⁻¹) [x^+_{i,r}, x^-_{i,l}]` is
  `c^{(r-l)/2} φ^+_{i,r+l} - c^{-(r-l)/2} φ^-_{i,r+l}`. -/
  x_comm : ∀ i r l, ⁅G.x 1 i r, G.x (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (((G.c ^ (r - l) : Aˣ) : A) * G.phi C q 1 i (r + l) -
        ((G.c ^ (-(r - l)) : Aˣ) : A) * G.phi C q (-1) i (r + l))
  /-- `[x^+_{i,r}, x^-_{j,l}] = 0` for `i ≠ j`. -/
  x_ne : ∀ i j, i ≠ j → ∀ r l, ⁅G.x 1 i r, G.x (-1) j l⁆ = 0
  /-- The relation of Drinfeld and Serre. -/
  serre : ∀ (s : ℤˣ) i j, i ≠ j → ∀ m : ℕ, (m : ℤ) = 1 - C.cartan i j → ∀ (r : Fin m → ℤ) (l : ℤ),
    ∑ π : Equiv.Perm (Fin m), ∑ t ∈ range (m + 1), ((-1 : ℂ) ^ t * qBinomial (qPow C q i) m t) •
      (((List.ofFn fun p => G.x s i (r (π p))).take t).prod * G.x s j l *
        ((List.ofFn fun p => G.x s i (r (π p))).drop t).prod) = 0

/-- The images under an algebra map. -/
def map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) : Generators I B where
  x s i r := f (G.x s i r)
  h i r := f (G.h i r)
  k i := Units.map (f : A →* B) (G.k i)
  c := Units.map (f : A →* B) G.c

variable {G C q}

section Map

variable {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)

/-- An algebra map sends the powers of `k_i` to the powers of its image. -/
theorem map_k_zpow (i : I) (n : ℤ) :
    (((G.map f).k i ^ n : Bˣ) : B) = f ((G.k i ^ n : Aˣ) : A) :=
  congrArg Units.val (map_zpow (Units.map (f : A →* B)) (G.k i) n).symm

/-- An algebra map sends the powers of `c^{1/2}` to the powers of its image. -/
theorem map_c_zpow (n : ℤ) : (((G.map f).c ^ n : Bˣ) : B) = f ((G.c ^ n : Aˣ) : A) :=
  congrArg Units.val (map_zpow (Units.map (f : A →* B)) G.c n).symm

/-- An algebra map takes the elements `φ^s_{i,r}` to each other. -/
theorem phi_map (s : ℤˣ) (i : I) (r : ℤ) : (G.map f).phi C q s i r = f (G.phi C q s i r) := by
  rw [phi, phi]
  split_ifs
  · rw [map_mul, ← expCoeff_eq_expSeries, ← expCoeff_eq_expSeries, map_expCoeff, map_k_zpow]
    simp only [map_smul]
    rfl
  · rw [map_zero]

end Map

/-- The bracket is linear. -/
theorem smul_lie' (a : ℂ) (y z : A) : ⁅a • y, z⁆ = a • ⁅y, z⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- The bracket is linear. -/
theorem lie_smul' (a : ℂ) (y z : A) : ⁅y, a • z⁆ = a • ⁅y, z⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]

omit [Algebra ℂ A] in
/-- The bracket is additive. -/
theorem lie_neg' (y z : A) : ⁅y, -z⁆ = -⁅y, z⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_neg, neg_mul, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

omit [Algebra ℂ A] in
/-- An element that commutes with the second argument leaves the bracket. -/
theorem mul_lie_of_commute {z a b : A} (h : Commute z b) : ⁅z * a, b⁆ = z * ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_sub, mul_assoc, ← mul_assoc b, ← h.eq, mul_assoc]

omit [Algebra ℂ A] in
/-- An element that commutes with the first argument leaves the bracket. -/
theorem lie_mul_of_commute {z a b : A} (h : Commute z a) : ⁅a, z * b⁆ = z * ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc, ← h.eq, mul_assoc, mul_assoc]

omit [Algebra ℂ A] in
/-- The identity of Jacobi. -/
theorem lie_lie_eq (a b c : A) : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

namespace IsDrinfeld

variable (hG : G.IsDrinfeld C q)
include hG

/-- The bracket of `h_{i,r}` with the difference of the two series. -/
theorem h_phi_aux (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (i j : I) {r : ℤ}
    (hr : r ≠ 0) (n : ℤ) :
    ⁅G.h i r, ((G.c ^ n : Aˣ) : A) * G.phi C q 1 j n -
        ((G.c ^ (-n) : Aˣ) : A) * G.phi C q (-1) j n⁆ =
      ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)) •
        ((((G.c ^ (n + r - |r|) : Aˣ) : A) - ((G.c ^ (n - r + |r|) : Aˣ) : A)) *
            G.phi C q 1 j (n + r) +
          (((G.c ^ (r + |r| - n) : Aˣ) : A) - ((G.c ^ (-r - |r| - n) : Aˣ) : A)) *
            G.phi C q (-1) j (n + r)) := by
  have hx (s : ℤˣ) (l m : ℤ) : Commute ((G.c ^ m : Aˣ) : A) (G.x s j l) :=
    (hG.c_x s j l).units_zpow_left m
  have e := lie_lie_eq (G.h i r) (G.x 1 j n) (G.x (-1) j 0)
  rw [hG.h_x 1 i j r n hr, hG.h_x (-1) i j r 0 hr, lie_smul', smul_lie',
    mul_lie_of_commute (hx _ _ _), lie_mul_of_commute (hx _ _ _), hG.x_comm, hG.x_comm, hG.x_comm,
    lie_smul'] at e
  have hZ (a b : ℤ) (y : A) : ((G.c ^ a : Aˣ) : A) * (((G.c ^ b : Aˣ) : A) * y) =
      ((G.c ^ (a + b) : Aˣ) : A) * y := by rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
  simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, one_mul, neg_mul, neg_neg,
    add_zero, sub_zero, mul_smul_comm, mul_sub, hZ, neg_smul] at e
  refine smul_right_injective A (inv_ne_zero (hq j)) ?_
  simp only [e]
  rw [add_comm r n]
  simp only [sub_mul]
  rw [show -|r| + (n + r) = n + r - |r| by ring, show -|r| + -(n + r) = -r - |r| - n by ring,
    show |r| + (n - r) = n - r + |r| by ring, show |r| + -(n - r) = r + |r| - n by ring]
  module

omit hG in
/-- The series are one-sided. -/
theorem phi_eq_zero {s : ℤˣ} {r : ℤ} (h : (s : ℤ) * r < 0) (i : I) : G.phi C q s i r = 0 :=
  if_neg (not_le.2 h)

/-- The bracket of `h_{i,r}` with the coefficients of the series. -/
theorem h_phi (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (u : ℤˣ) (i j : I) {r : ℤ}
    (hr : r ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ⁅G.h i r, G.phi C q u j ((u : ℤ) * n)⁆ = if 0 < (u : ℤ) * r then 0 else
      (((u : ℤ) : ℂ) * ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j))) •
        ((((G.c ^ (2 * r) : Aˣ) : A) - ((G.c ^ (-(2 * r)) : Aˣ) : A)) *
          G.phi C q u j ((u : ℤ) * n + r)) := by
  have hn' : (0 : ℤ) < n := by omega
  have hc (m : ℤ) : Commute ((G.c ^ m : Aˣ) : A) (G.h i r) := (hG.c_h i r hr).units_zpow_left m
  have e := hG.h_phi_aux hq i j hr ((u : ℤ) * n)
  have hZ (a b : ℤ) (y : A) : ((G.c ^ a : Aˣ) : A) * (((G.c ^ b : Aˣ) : A) * y) =
      ((G.c ^ (a + b) : Aˣ) : A) * y := by rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
  have hcan (y : A) : ((G.c ^ (-(n : ℤ)) : Aˣ) : A) * (((G.c ^ (n : ℤ) : Aˣ) : A) * y) = y := by
    rw [hZ, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [Units.val_one, one_mul, Int.cast_one] at e ⊢
    rw [phi_eq_zero (s := -1) (by simpa using hn'), mul_zero, sub_zero,
      lie_mul_of_commute (hc _)] at e
    rw [← hcan ⁅_, _⁆, e]
    rcases lt_or_gt_of_ne hr with h | h
    · rw [if_neg h.not_gt, abs_of_neg h, show r + -r - (n : ℤ) = -r - -r - n by ring, sub_self,
        zero_mul, add_zero, mul_smul_comm, sub_mul, mul_sub, hZ, hZ, ← sub_mul]
      ring_nf
    · rw [if_pos h, abs_of_pos h, phi_eq_zero (s := -1) (by simp; omega)]
      simp
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, Int.cast_neg, Int.cast_one,
      neg_neg] at e ⊢
    rw [phi_eq_zero (s := 1) (by simpa using hn'), mul_zero, zero_sub, ← mul_neg,
      lie_mul_of_commute (hc _)] at e
    rw [← neg_inj, ← lie_neg', ← hcan ⁅_, _⁆, e]
    rcases lt_or_gt_of_ne hr with h | h
    · rw [if_pos (by omega), abs_of_neg h, phi_eq_zero (s := 1) (by simp; omega)]
      simp
    · rw [if_neg (by omega), abs_of_pos h, show -(n : ℤ) + r - r = -n - r + r by ring, sub_self,
        zero_mul, zero_add, mul_smul_comm, sub_mul, mul_sub, hZ, hZ, ← sub_mul, neg_smul, neg_neg]
      ring_nf

variable (G C q) in
omit hG in
/-- The exponents of the series: the coefficient of `u ^ (s m)`. -/
noncomputable def _root_.Checks.QuantumAffine.Generators.exponent (s : ℤˣ) (i : I) (m : ℕ) : A :=
  (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) • G.h i ((s : ℤ) * m)

omit hG in
/-- The coefficients of the series. -/
theorem phi_natCast (s : ℤˣ) (i : I) (n : ℕ) : G.phi C q s i ((s : ℤ) * n) =
    ((G.k i ^ (s : ℤ) : Aˣ) : A) * expSeries (G.exponent C q s i) n := by
  have h : (s : ℤ) * ((s : ℤ) * n) = n := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rw [phi, if_pos (by omega), Int.natAbs_mul, Int.natAbs_natCast, Int.units_natAbs, one_mul]
  rfl

/-- The bracket of `h_{i,r}` with the exponentials. -/
theorem h_expSeries (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (u : ℤˣ) (i j : I)
    {r : ℤ} (hr : r ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ⁅G.h i r, expSeries (G.exponent C q u j) n⁆ = if 0 < (u : ℤ) * r then 0 else
      if r.natAbs ≤ n then
        ((((u : ℤ) : ℂ) * ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j))) •
          (((G.c ^ (2 * r) : Aˣ) : A) - ((G.c ^ (-(2 * r)) : Aˣ) : A))) *
            expSeries (G.exponent C q u j) (n - r.natAbs)
      else 0 := by
  have e := hG.h_phi hq u i j hr hn
  have hk : Commute ((G.k j ^ (u : ℤ) : Aˣ) : A) (G.h i r) := (hG.k_h j i r hr).units_zpow_left _
  have hck (m : ℤ) : Commute ((G.k j ^ (u : ℤ) : Aˣ) : A) ((G.c ^ m : Aˣ) : A) :=
    ((hG.c_k j).symm.units_zpow_left _).units_zpow_right _
  rw [phi_natCast, lie_mul_of_commute hk] at e
  refine (G.k j ^ (u : ℤ)).isUnit.mul_right_injective ?_
  simp only
  rw [e]
  have hu : (u : ℤ) * (u : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  split_ifs with h1 h2
  · rw [mul_zero]
  · have hr' : (u : ℤ) * n + r = (u : ℤ) * ((n - r.natAbs : ℕ) : ℤ) := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp at h1 ⊢ <;> omega
    rw [hr', phi_natCast, smul_mul_assoc, mul_smul_comm, ((hck _).sub_right (hck _)).left_comm]
  · rw [phi_eq_zero, mul_zero, smul_zero, mul_zero]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp at h1 ⊢ <;> omega

omit hG in
/-- The term of degree `m` of the exponent, divided by `± (q_j - q_j⁻¹)`, is `h_{j,±m}`. -/
theorem smul_exponent (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (u : ℤˣ) (j : I)
    (m : ℕ) : (((u : ℤ) : ℂ) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
      G.exponent C q u j m = G.h j ((u : ℤ) * m) := by
  have hu : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Generators.exponent, smul_smul, mul_mul_mul_comm, hu, inv_mul_cancel₀ (hq j), one_mul,
    one_smul]

/-- The elements `h_{i,r}` and `h_{j,t}` with `r`, `t` of one sign commute. -/
theorem commute_exponent (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (u : ℤˣ)
    (i j : I) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    Commute (G.h i ((u : ℤ) * n)) (G.exponent C q u j m) := by
  refine commute_of_commute_expSeries (fun p => ?_) m hm
  rcases eq_or_ne p 0 with rfl | hp
  · rw [expSeries_zero]
    exact Commute.one_right _
  · have hu : (u : ℤ) * ((u : ℤ) * n) = n := by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    have e := hG.h_expSeries hq u i j (r := (u : ℤ) * n)
      (mul_ne_zero u.ne_zero (Nat.cast_ne_zero.2 hn)) hp
    rw [if_pos (by rw [hu]; omega), Ring.lie_def] at e
    exact sub_eq_zero.1 e

/-- **The relation between the `h_{i,r}`** follows from the others. -/
theorem h_h (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (i j : I) {r t : ℤ}
    (hr : r ≠ 0) (ht : t ≠ 0) :
    ⁅G.h i r, G.h j t⁆ = if r + t = 0 then
      ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j) *
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
          (((G.c ^ (2 * r) : Aˣ) : A) - ((G.c ^ (-(2 * r)) : Aˣ) : A)) else 0 := by
  obtain ⟨u, n, hn, rfl⟩ : ∃ (u : ℤˣ) (n : ℕ), n ≠ 0 ∧ t = (u : ℤ) * n := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-1, t.natAbs, by omega, by rw [Units.val_neg, Units.val_one]; omega⟩
    · exact ⟨1, t.natAbs, by omega, by rw [Units.val_one]; omega⟩
  have hu : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [← smul_exponent hq, lie_smul']
  by_cases h : 0 < (u : ℤ) * r
  · have hru : r = (u : ℤ) * r.natAbs := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp only [Units.val_one, one_mul, Units.val_neg, neg_mul] at h ⊢ <;> omega
    have hne : r + (u : ℤ) * n ≠ 0 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp only [Units.val_one, one_mul, Units.val_neg, neg_mul] at h ⊢ <;> omega
    rw [if_neg hne, hru, Ring.lie_def, (hG.commute_exponent hq u i j (by omega) hn).eq, sub_self,
      smul_zero]
  · set z : A := (((u : ℤ) : ℂ) * ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j))) •
      (((G.c ^ (2 * r) : Aˣ) : A) - ((G.c ^ (-(2 * r)) : Aˣ) : A)) with hz
    have hiff : n = r.natAbs ↔ r + (u : ℤ) * n = 0 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        simp only [Units.val_one, one_mul, Units.val_neg, neg_mul] at h ⊢ <;> omega
    have hc (m : ℕ) (hm : m ≠ 0) (p : ℤ) :
        Commute ((G.c ^ p : Aˣ) : A) (G.exponent C q u j m) :=
      ((hG.c_h j _ (mul_ne_zero u.ne_zero (by exact_mod_cast hm))).units_zpow_left p).smul_right _
    rw [lie_of_lie_expSeries (a := G.exponent C q u j) (z := z) (m₀ := r.natAbs)
      (fun m p hm hp => (hG.commute_exponent hq u j j hm hp).smul_left _)
      (fun m hm => ((hc m hm _).sub_left (hc m hm _)).smul_left _) (by omega)
      (fun m hm => by rw [hG.h_expSeries hq u i j hr hm, if_neg h]) n hn]
    simp only [hiff]
    split_ifs
    · rw [hz, smul_smul]
      congr 1
      linear_combination ((r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j) *
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) * hu
    · rw [smul_zero]

/-- An algebra map preserves the relations. -/
theorem map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) : (G.map f).IsDrinfeld C q where
  c_x s i r := (hG.c_x s i r).map f
  c_h i r hr := (hG.c_h i r hr).map f
  c_k i := (hG.c_k i).map f
  k_k i j := (hG.k_k i j).map f
  k_h i j r hr := (hG.k_h i j r hr).map f
  k_x s i j r := by
    have h := congrArg f (hG.k_x s i j r)
    simp only [map_mul, map_smul] at h
    exact h
  h_x s i j r l hr := by
    have h := congrArg f (hG.h_x s i j r l hr)
    simp only [Ring.lie_def, map_sub, map_mul, map_smul, ← map_c_zpow] at h
    exact h
  x_x s i j r l := by
    have h := congrArg f (hG.x_x s i j r l)
    simp only [map_sub, map_mul, map_smul] at h
    exact h
  x_comm i r l := by
    have h := congrArg f (hG.x_comm i r l)
    simp only [Ring.lie_def, map_sub, map_mul, map_smul, ← map_c_zpow, ← phi_map] at h
    exact h
  x_ne i j hij r l := by
    have h := congrArg f (hG.x_ne i j hij r l)
    simp only [Ring.lie_def, map_sub, map_mul, map_zero] at h
    exact h
  serre s i j hij m hm r l := by
    have h := congrArg f (hG.serre s i j hij m hm r l)
    simp only [map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
      List.map_ofFn, Function.comp_def, map_zero] at h
    exact h

/-- Elements with the relations are the images of the generators. -/
theorem exists_algHom (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) :
    ∃ f : QuantumAffine C q →ₐ[ℂ] A, (∀ s i r, f (QuantumAffine.x C q s i r) = G.x s i r) ∧
      (∀ i r (hr : r ≠ 0), f (QuantumAffine.h C q i ⟨r, hr⟩) = G.h i r) ∧
      (∀ i, f (QuantumAffine.k C q 1 i) = G.k i) ∧ f (cHalf C q 1) = G.c := by
  let g : Gen I → A
    | .inl (s, i, r) => G.x s i r
    | .inr (.inl (i, r)) => G.h i r
    | .inr (.inr (.inl (s, i))) => ((G.k i ^ (s : ℤ) : Aˣ) : A)
    | .inr (.inr (.inr s)) => ((G.c ^ (s : ℤ) : Aˣ) : A)
  have hX : ∀ s i r, FreeAlgebra.lift ℂ g (freeX s i r) = G.x s i r := fun s i r => by
    simp [freeX, g]
  have hK : ∀ s i, FreeAlgebra.lift ℂ g (freeK s i) = ((G.k i ^ (s : ℤ) : Aˣ) : A) := fun s i => by
    simp [freeK, g]
  have hH : ∀ i r, FreeAlgebra.lift ℂ g (freeH i r) = G.h i r := fun i r => by simp [freeH, g]
  have hC : ∀ s, FreeAlgebra.lift ℂ g (freeC s) = ((G.c ^ (s : ℤ) : Aˣ) : A) := fun s => by
    simp [freeC, g]
  have hCP : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = ((G.c ^ n : Aˣ) : A) := fun n => by
    unfold freeCPow
    split_ifs with hn <;> rw [map_pow, hC, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    · rw [Units.val_one, one_mul, Int.toNat_of_nonneg hn]
    · rw [Units.val_neg, Units.val_one, Int.toNat_of_nonneg (by omega), neg_mul_neg, one_mul]
  have hphi : ∀ u i n, FreeAlgebra.lift ℂ g (freePhi C q u i n) = G.phi C q u i n := by
    intro u i n
    unfold freePhi Generators.phi
    split_ifs with hn
    · rw [map_mul, hK, map_expCoeff, expCoeff_eq_expSeries, show ((u : ℤ) * n).toNat = n.natAbs by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          simp only [Units.val_one, one_mul, Units.val_neg, neg_mul] at hn ⊢ <;> omega]
      congr 1
      exact expSeries_congr (fun m hm => by rw [dif_neg hm, map_smul, hH]) _
    · rw [map_zero]
  have hrel : ∀ a b, Rel C q a b → FreeAlgebra.lift ℂ g a = FreeAlgebra.lift ℂ g b := by
    intro a b hab
    rcases hab with ⟨s, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
    · rw [map_mul, hC, hC, map_one, ← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel,
        zpow_zero, Units.val_one]
    · rw [map_mul, map_mul, hC, Units.val_one, zpow_one, FreeAlgebra.lift_ι_apply]
      refine Commute.eq ?_
      rcases w with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
      exacts [hG.c_x s i r, hG.c_h i r r.2, (hG.c_k i).units_zpow_right _,
        (Commute.refl (G.c : A)).units_zpow_right _]
    · rw [map_mul, hK, hK, map_one, ← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel,
        zpow_zero, Units.val_one]
    · simp only [map_mul, hK, Units.val_one, zpow_one]
      exact (hG.k_k i j).eq
    · simp only [map_mul, hK, hH, Units.val_one, zpow_one]
      exact (hG.k_h i j r r.2).eq
    · simp only [map_mul, map_smul, hK, hX, Units.val_one, zpow_one]
      rw [← smul_mul_assoc, ← hG.k_x, Units.inv_mul_cancel_right]
    · rw [apply_ite (FreeAlgebra.lift ℂ g)]
      simp only [map_sub, map_mul, map_smul, hH, hCP, map_zero]
      exact hG.h_h hq i j r.2 t.2
    · simp only [map_sub, map_mul, map_smul, hH, hX, hCP]
      exact hG.h_x s i j r l r.2
    · simp only [map_sub, map_mul, map_smul, hX]
      exact hG.x_x s i j r l
    · simp only [map_sub, map_mul, map_smul, hX, hCP, hphi]
      have e := hG.x_comm i r l
      rw [neg_sub] at e
      exact e
    · simp only [map_sub, map_mul, hX, map_zero]
      exact hG.x_ne i j hij r l
    · simp only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
        List.map_ofFn, Function.comp_def, hX, map_zero]
      refine hG.serre s i j hij _ ?_ r l
      have := C.cartan_nonpos i j hij
      rw [CartanDatum.serreExp]
      omega
  refine ⟨lift g hrel, fun s i r => ?_, fun i r hr => ?_, fun i => ?_, ?_⟩
  · rw [QuantumAffine.x, lift_mk, hX]
  · rw [QuantumAffine.h, lift_mk, hH]
  · rw [QuantumAffine.k, lift_mk, hK, Units.val_one, zpow_one]
  · rw [cHalf, lift_mk, hC, Units.val_one, zpow_one]

end IsDrinfeld

end Generators

variable (C : CartanDatum I) (q : ℂˣ)

/-- The generators of the library's algebra. -/
noncomputable def generators : Generators I (QuantumAffine C q) where
  x := QuantumAffine.x C q
  h i r := if hr : r ≠ 0 then QuantumAffine.h C q i ⟨r, hr⟩ else 0
  k := kUnit C q
  c :=
    { val := cHalf C q 1
      inv := cHalf C q (-1)
      val_inv := by
        have h := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * freeC (-1)) (v := 1)
          (.inl ⟨1, rfl, rfl⟩)
        rwa [map_mul, map_one] at h
      inv_val := by
        have h := mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC 1) (v := 1)
          (.inl ⟨-1, by rw [neg_neg], rfl⟩)
        rwa [map_mul, map_one] at h }

variable {C q} in
/-- For `r ≠ 0` the element `h_{i,r}` among the generators is the library's. -/
theorem generators_h (i : I) {r : ℤ} (hr : r ≠ 0) :
    (generators C q).h i r = QuantumAffine.h C q i ⟨r, hr⟩ :=
  dif_pos hr

/-- The powers of `c^{1/2}`. -/
theorem val_generators_c_zpow (n : ℤ) :
    (((generators C q).c ^ n : (QuantumAffine C q)ˣ) : QuantumAffine C q) = cHalfPow C q n := by
  unfold cHalfPow freeCPow
  split_ifs with hn
  · lift n to ℕ using hn
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast, map_pow]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_neg, Int.toNat_natCast,
      map_pow]
    rfl

/-- The powers of `k_i`. -/
theorem val_generators_k_zpow (s : ℤˣ) (i : I) :
    (((generators C q).k i ^ (s : ℤ) : (QuantumAffine C q)ˣ) : QuantumAffine C q) =
      QuantumAffine.k C q s i := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one, zpow_one]
    rfl
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]
    rfl

/-- The library's elements `φ^s_{i,r}` are the coefficients of the exponential series. -/
theorem phi_generators (s : ℤˣ) (i : I) (r : ℤ) :
    (generators C q).phi C q s i r = QuantumAffine.phi C q s i r := by
  unfold Generators.phi QuantumAffine.phi freePhi
  split_ifs with hr
  · rw [map_mul, map_expCoeff, expCoeff_eq_expSeries, val_generators_k_zpow,
      show ((s : ℤ) * r).toNat = r.natAbs by
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          simp only [Units.val_one, one_mul, Units.val_neg, neg_mul] at hr ⊢ <;> omega]
    congr 1
    refine expSeries_congr (fun m hm => ?_) _
    rw [dif_neg hm, map_smul, generators_h i (mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm))]
    rfl
  · rw [map_zero]

/-- `c^{1/2}` commutes with the generators. -/
theorem commute_generators_c (w : Gen I) :
    Commute ((generators C q).c : QuantumAffine C q)
      (QuantumAffine.mk C q (FreeAlgebra.ι ℂ w)) := by
  have h := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * FreeAlgebra.ι ℂ w)
    (v := FreeAlgebra.ι ℂ w * freeC 1) (.inr <| .inl ⟨w, rfl, rfl⟩)
  rwa [map_mul, map_mul] at h

/-- The library's algebra has the relations of Chari and Pressley. -/
theorem isDrinfeld_generators : (generators C q).IsDrinfeld C q where
  c_x s i r := commute_generators_c C q _
  c_h i r hr := generators_h i hr ▸ commute_generators_c C q _
  c_k i := commute_generators_c C q _
  k_k i j := k_mul_k_comm i j
  k_h i j r hr := by
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeH j ⟨r, hr⟩)
      (v := freeH j ⟨r, hr⟩ * freeK 1 i) (.inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, _, rfl, rfl⟩)
    rw [map_mul, map_mul] at h
    rw [generators_h j hr]
    exact h
  k_x s i j r := by
    rw [← Units.mul_left_inj ((generators C q).k i), Units.inv_mul_cancel_right, smul_mul_assoc]
    exact k_mul_x s i j r
  h_x s i j r l hr := by
    have h := mk_eq_of_rel (C := C) (q := q)
      (u := freeH i ⟨r, hr⟩ * freeX s j l - freeX s j l * freeH i ⟨r, hr⟩) (v := _)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, ⟨r, hr⟩, l, rfl, rfl⟩)
    simp only [map_sub, map_mul, map_smul] at h
    rw [generators_h i hr, val_generators_c_zpow]
    exact h
  x_x s i j r l := by
    have h := mk_eq_of_rel (C := C) (q := q)
      (u := freeX s i (r + 1) * freeX s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
      (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨s, i, j, r, l, rfl, rfl⟩)
    simp only [map_sub, map_mul, map_smul] at h
    exact h
  x_comm i r l := by
    have h := mk_eq_of_rel (C := C) (q := q)
      (u := freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r) (v := _)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨i, r, l, rfl, rfl⟩)
    simp only [map_sub, map_mul, map_smul] at h
    rw [neg_sub, val_generators_c_zpow, val_generators_c_zpow, phi_generators, phi_generators]
    exact h
  x_ne i j hij r l := by
    rw [Ring.lie_def, sub_eq_zero]
    exact x_mul_x_of_ne hij r l
  serre s i j hij m hm r l := by
    obtain rfl : m = C.serreExp i j := by rw [CartanDatum.serreExp]; omega
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeSerre C q s i j r l) (v := 0)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
        ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    simp only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
      List.map_ofFn, Function.comp_def, map_zero] at h
    exact h

variable {C q}

/-- **The quantum affine algebra of Chari and Pressley.**  Its generators have the relations of the
source (`isDrinfeld_generators`), and elements of any algebra with these relations are their images
under a unique algebra map. -/
theorem existsUnique_algHom (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {G : Generators I A} (hG : G.IsDrinfeld C q) :
    ∃! f : QuantumAffine C q →ₐ[ℂ] A,
      (∀ s i r, f ((generators C q).x s i r) = G.x s i r) ∧
      (∀ i r, r ≠ 0 → f ((generators C q).h i r) = G.h i r) ∧
      (∀ i, f ((generators C q).k i) = G.k i) ∧ f (generators C q).c = G.c := by
  obtain ⟨f, hx, hh, hk, hc⟩ := hG.exists_algHom hq
  refine ⟨f, ⟨hx, fun i r hr => generators_h i hr ▸ hh i r hr, hk, hc⟩, ?_⟩
  rintro f' ⟨hx', hh', hk', hc'⟩
  have hunit (u : (QuantumAffine C q)ˣ) (h : f' u = f u) : f' (u⁻¹ : (QuantumAffine C q)ˣ) =
      f (u⁻¹ : (QuantumAffine C q)ˣ) :=
    congrArg (fun v : Aˣ => ((v⁻¹ : Aˣ) : A))
      (Units.ext h : Units.map (f' : QuantumAffine C q →* A) u = Units.map (f : _ →* A) u)
  refine algHom_ext fun w => ?_
  rcases w with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact (hx' s i r).trans (hx s i r).symm
  · have := hh' i r r.2
    rw [generators_h i r.2] at this
    exact this.trans (hh i r r.2).symm
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact (hk' i).trans (hk i).symm
    · exact hunit _ ((hk' i).trans (hk i).symm)
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact hc'.trans hc.symm
    · exact hunit _ (hc'.trans hc.symm)

end Checks.QuantumAffine
