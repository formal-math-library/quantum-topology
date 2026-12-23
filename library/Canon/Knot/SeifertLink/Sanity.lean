/-
Tests for the Seifert links and the key-chain links of the 3-sphere.
-/
import Canon.Knot.SeifertLink
import Canon.Knot.TorusKnot.Sanity
import Canon.Knot.Torus.Witnesses.Radius
import Canon.Lemmas.Knot.ConjPow
import Canon.Lemmas.Knot.KeyChain
import Canon.Lemmas.Knot.KeyChainSphere
import Canon.Lemmas.Knot.SphereShear
import Canon.Lemmas.Knot.TorusCurveStretch
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere

/-!
# Tests for `Knot.seifertLink` and `Knot.keyChainLink`

A point `x` of the 3-sphere has the complex coordinates `z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`.

For `p q > 0` the set `S(p, q | X)` is cut out by the equation `z₁ ^ p = z₂ ^ q` with integer
powers; this equation has no solution on the sphere when `p` and `q` have opposite signs, while
for coprime exponents of any signs `S(p, q | ∅)` is ambient isotopic to the
parametrised curve `z ↦ (z ^ q, z ^ p)/√2` of the source, and `S(p, -q | X)` is the mirror image
of `S(p, q | X)`.  Further values: the symmetries
in `(p, q)`, the two circles named by `X`, the sets for `p = 0` or `q = 0`.  Examples: for
coprime `p`, `q` the set `S(p, q | ∅)` is a torus knot; for positive `p`, `q` it carries a link
isotopic to the torus link `Knot.torusLink p q`; `S(2, 2 | ∅)` is a pair of great circles, the
Hopf link.  Property: `S(p, q | X)` is a closed union of fibres of a Seifert fibration of the
sphere, so that its complement is Seifert fibred.  Non-examples: the trefoil `S(3, 2 | ∅)` is not
ambient isotopic to the unknot `S(1, 1 | ∅)`, and `S(2, 2 | ∅)` is not a knot.

The key-chain link with `n` keys: the values for `n = 0` (an unknot, ambient isotopic to
`S(1, q | ∅)` for `q ≥ 1`) and `n = 1` (the Hopf link, ambient isotopic to `S(2, 2 | ∅)` and to
`S(1, q | {0})` for `q ≥ 1`), the step from `n` to `n + 1`, its `n + 1` components, the disc
bounded by a key, which meets the ring once and misses the other keys, the complement, a
punctured open disc times the circle, the mirror symmetry, the link `Knot.keyChain n` of `ℝ³`,
which becomes this one in the sphere, and some points on it and off it.
-/

namespace Knot

open Topology
open scoped Manifold

/-! ### The power with conjugates

The proofs use one equation for all signs, between the powers `Knot.conjPow` of the lemmas. -/

/-- Value. For an exponent `n ≥ 0` the power with conjugates is the usual power. -/
theorem conjPow_natCast (z : ℂ) (n : ℕ) : conjPow z n = z ^ n := by
  simp [conjPow]

/-- Value. For an exponent `-n ≤ 0` the power with conjugates is the `n`-th power of the
conjugate. -/
theorem conjPow_neg_natCast (z : ℂ) (n : ℕ) :
    conjPow z (-(n : ℤ)) = (starRingEnd ℂ z) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [conjPow]
  · have h : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
    unfold conjPow
    rw [if_neg h, neg_neg, Int.toNat_natCast]

/-- Property. Changing the sign of the exponent conjugates the base. -/
theorem conjPow_neg (z : ℂ) (n : ℤ) : conjPow z (-n) = conjPow (starRingEnd ℂ z) n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [conjPow_neg_natCast, conjPow_natCast]
  · rw [neg_neg, conjPow_natCast, conjPow_neg_natCast, Complex.conj_conj]

/-- Property. The power with conjugates commutes with conjugation. -/
theorem conjPow_conj (z : ℂ) (n : ℤ) :
    conjPow (starRingEnd ℂ z) n = starRingEnd ℂ (conjPow z n) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [conjPow_natCast, conjPow_natCast, map_pow]
  · rw [conjPow_neg_natCast, conjPow_neg_natCast, map_pow]

/-- Property. The power with conjugates is multiplicative in the base. -/
theorem conjPow_mul (z w : ℂ) (n : ℤ) : conjPow (z * w) n = conjPow z n * conjPow w n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [conjPow_natCast, conjPow_natCast, conjPow_natCast, mul_pow]
  · rw [conjPow_neg_natCast, conjPow_neg_natCast, conjPow_neg_natCast, map_mul, mul_pow]

/-- Value. On the unit circle the power with conjugates is the usual power with an integer
exponent. -/
theorem conjPow_circle (z : Circle) (n : ℤ) : conjPow z n = ((z ^ n : Circle) : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [conjPow_natCast, zpow_natCast, Circle.coe_pow]
  · rw [conjPow_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow, Circle.coe_pow,
      Circle.coe_inv_eq_conj]

/-- Property. For a non-zero exponent the power with conjugates vanishes only at `0`. -/
theorem conjPow_eq_zero_iff {n : ℤ} (hn : n ≠ 0) (z : ℂ) : conjPow z n = 0 ↔ z = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    rw [conjPow_natCast, pow_eq_zero_iff hk]
  · have hk : k ≠ 0 := by rintro rfl; exact hn (by simp)
    rw [conjPow_neg_natCast, pow_eq_zero_iff hk, map_eq_zero]

/-! ### The sets `S(p, q | X)` -/

/-- Value. For exponents `p, q ≥ 0` the set `S(p, q | X)` is given by the equation
`z₁ ^ p = z₂ ^ q` with the usual powers, and by the two circles named by `X`. -/
theorem mem_seifertLink_natCast (p q : ℕ) (X : Set (Fin 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ seifertLink p q X ↔ (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q ∨
      (0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0) ∨ (1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0) := by
  simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, conjPow_natCast, or_assoc]

/-- Value. Changing the sign of `q` gives the mirror image: `S(p, -q | X)` is the image of
`S(p, q | X)` under the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere, which
conjugates `z₂`. -/
theorem mem_seifertLink_neg_right (p q : ℤ) (X : Set (Fin 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ seifertLink p (-q) X ↔ ∃ y ∈ seifertLink p q X,
      x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = -y.1 3 := by
  have hconj : ∀ a b : ℝ, starRingEnd ℂ (⟨a, b⟩ : ℂ) = ⟨a, -b⟩ := fun a b => rfl
  have key : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x.1 0 = y.1 0 → x.1 1 = y.1 1 → x.1 2 = y.1 2 → x.1 3 = -y.1 3 →
        (x ∈ seifertLink p (-q) X ↔ y ∈ seifertLink p q X) := by
    intro y h0 h1 h2 h3
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, conjPow_neg, hconj, h0, h1, h2, h3,
      neg_neg, neg_eq_zero]
  constructor
  · intro hx
    refine ⟨sphereMirror x, ?_, ?_⟩
    · obtain ⟨e0, e1, e2, e3⟩ := sphereMirror_apply x
      exact (key _ e0.symm e1.symm e2.symm (by rw [e3, neg_neg])).1 hx
    · obtain ⟨e0, e1, e2, e3⟩ := sphereMirror_apply x
      exact ⟨e0.symm, e1.symm, e2.symm, by rw [e3, neg_neg]⟩
  · rintro ⟨y, hy, h0, h1, h2, h3⟩
    exact (key y h0 h1 h2 h3).2 hy

/-- Value. Changing the signs of both `p` and `q` does not change the set. -/
theorem seifertLink_neg_neg (p q : ℤ) (X : Set (Fin 2)) :
    seifertLink (-p) (-q) X = seifertLink p q X := by
  ext x
  simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, conjPow_neg, conjPow_conj]
  rw [(starRingEnd ℂ).injective.eq_iff]

/-- Property. The set grows with `X`, and `S(p, q | X ∪ Y) = S(p, q | X) ∪ S(p, q | Y)`. -/
theorem seifertLink_union (p q : ℤ) (X Y : Set (Fin 2)) :
    seifertLink p q (X ∪ Y) = seifertLink p q X ∪ seifertLink p q Y := by
  ext x
  simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Property. For non-zero `p` and `q` the three sets of which `S(p, q | X)` is the union are
disjoint: the set `z₁ ^ p = z₂ ^ q`, which is `S(p, q | ∅)`, the circle `z₂ = 0` and the circle
`z₁ = 0`. -/
theorem disjoint_seifertLink_empty_circles {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    Disjoint (seifertLink p q ∅) {x | x.1 2 = 0 ∧ x.1 3 = 0} ∧
      Disjoint (seifertLink p q ∅) {x | x.1 0 = 0 ∧ x.1 1 = 0} ∧
      Disjoint {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
        {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  have hz : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = 0 ↔ a = 0 ∧ b = 0 := fun a b => Complex.ext_iff
  have hmem : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ seifertLink p q ∅ ↔
      conjPow ⟨x.1 0, x.1 1⟩ p = conjPow ⟨x.1 2, x.1 3⟩ q := by
    intro x
    simp [seifertLink_eq_conjPow]
  have hboth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ¬ ((x.1 0 = 0 ∧ x.1 1 = 0) ∧ (x.1 2 = 0 ∧ x.1 3 = 0)) := by
    rintro x ⟨⟨h0, h1⟩, h2, h3⟩
    have h := sum_sq_apply_sphere x
    rw [h0, h1, h2, h3] at h
    norm_num at h
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hx2
    have hx' := (hmem x).1 hx
    have h2 : (⟨x.1 2, x.1 3⟩ : ℂ) = 0 := (hz _ _).2 hx2
    rw [h2, (conjPow_eq_zero_iff hq 0).2 rfl, conjPow_eq_zero_iff hp, hz] at hx'
    exact hboth x ⟨hx', hx2⟩
  · rw [Set.disjoint_left]
    intro x hx hx1
    have hx' := (hmem x).1 hx
    have h1 : (⟨x.1 0, x.1 1⟩ : ℂ) = 0 := (hz _ _).2 hx1
    rw [h1, (conjPow_eq_zero_iff hp 0).2 rfl, eq_comm, conjPow_eq_zero_iff hq, hz] at hx'
    exact hboth x ⟨hx1, hx'⟩
  · rw [Set.disjoint_left]
    intro x hx2 hx1
    exact hboth x ⟨hx1, hx2⟩

/-- Value. For non-zero `p` and `q` the point `(1, 0)` of the circle `z₂ = 0` lies in
`S(p, q | X)` exactly when `0 ∈ X`, and the point `(0, 1)` of the circle `z₁ = 0` exactly when
`1 ∈ X`: the element `0` of `X` adds the circle `z₂ = 0` and the element `1` the circle
`z₁ = 0`. -/
theorem mem_seifertLink_iff_mem_marks {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (X : Set (Fin 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x.1 0 = 1 → (x ∈ seifertLink p q X ↔ 0 ∈ X)) ∧
      (x.1 2 = 1 → (x ∈ seifertLink p q X ↔ 1 ∈ X)) := by
  have h := sum_sq_apply_sphere x
  have hone : ∀ n : ℤ, conjPow 1 n = 1 := by
    intro n
    have h1 := conjPow_circle 1 n
    rw [one_zpow] at h1
    exact h1
  constructor
  · intro h0
    have h1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
    have h2 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
    have h3 : x.1 3 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
    have e1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    have e0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, h0, h1, h2, h3, e1, e0, hone,
      (conjPow_eq_zero_iff hq 0).2 rfl]
    simp
  · intro h2
    have h0 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
    have h1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
    have h3 : x.1 3 = 0 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
    have e1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    have e0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, h0, h1, h2, h3, e1, e0, hone,
      (conjPow_eq_zero_iff hp 0).2 rfl]
    simp

/-- Value. For non-zero `p` and `q` the circle `z₂ = 0` is contained in `S(p, q | X)` exactly when
`0 ∈ X`, and the circle `z₁ = 0` exactly when `1 ∈ X`. -/
theorem circle_subset_seifertLink_iff {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (X : Set (Fin 2)) :
    ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ⊆
        seifertLink p q X ↔ 0 ∈ X) ∧
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ⊆
        seifertLink p q X ↔ 1 ∈ X) := by
  constructor
  · constructor
    · intro h
      have hmem : sphereMk 1 0 0 0 (by norm_num) ∈ seifertLink p q X := h ⟨rfl, rfl⟩
      exact ((mem_seifertLink_iff_mem_marks hp hq X _).1 rfl).1 hmem
    · intro hX x hx
      exact Or.inl (Or.inr ⟨hX, hx⟩)
  · constructor
    · intro h
      have hmem : sphereMk 0 0 1 0 (by norm_num) ∈ seifertLink p q X := h ⟨rfl, rfl⟩
      exact ((mem_seifertLink_iff_mem_marks hp hq X _).2 rfl).1 hmem
    · intro hX x hx
      exact Or.inr ⟨hX, hx⟩

/-- Value. For `p q > 0` the set `S(p, q | X)` is the source's set, the points of the 3-sphere
with `z₁ ^ p = z₂ ^ q`, the powers being the usual powers with integer exponents, with the circles
named by `X`. -/
theorem seifertLink_eq_setOf_zpow_eq {p q : ℤ} (h : 0 < p * q) (X : Set (Fin 2)) :
    seifertLink p q X = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} ∪
      {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0} := by
  simp only [seifertLink, if_pos h.le]

/-- Value. For `S(1, -1 | ∅)` the mirror image `z₁ = conj z₂` of the great circle `z₁ = z₂` results:
the point `((1 + i)/2, (1 - i)/2)` lies on it and the point `((1 + i)/2, (1 + i)/2)` does not. -/
theorem seifertLink_one_neg_one_points :
    sphereMk (1 / 2) (1 / 2) (1 / 2) (-1 / 2) (by norm_num) ∈ seifertLink 1 (-1) ∅ ∧
      sphereMk (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by norm_num) ∉ seifertLink 1 (-1) ∅ := by
  constructor <;> simp [seifertLink_eq_conjPow, conjPow, sphereMk, Complex.ext_iff] <;> norm_num

/-- Value. Why the signs matter: for integers `p` and `q` of opposite signs no point of the
3-sphere satisfies `z₁ ^ p = z₂ ^ q` with the usual powers, a negative power being the inverse of a
positive one, whereas the set `S(p, q | ∅)`, the mirror image, is not empty. -/
theorem seifertLink_nonempty_and_setOf_zpow_eq_empty {p q : ℤ} (h : p * q < 0) :
    (seifertLink p q ∅).Nonempty ∧
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} = ∅ := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h
  have hreal : ∀ (r : ℝ) (n : ℤ), conjPow (⟨r, 0⟩ : ℂ) n = ((r ^ n.natAbs : ℝ) : ℂ) := by
    intro r n
    have e : (⟨r, 0⟩ : ℂ) = (r : ℂ) := rfl
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [conjPow_natCast, e, Int.natAbs_natCast, Complex.ofReal_pow]
    · rw [conjPow_neg_natCast, e, Complex.conj_ofReal, Int.natAbs_neg, Int.natAbs_natCast,
        Complex.ofReal_pow]
  refine ⟨?_, ?_⟩
  · obtain ⟨r, r', -, -, hrr', hpow⟩ := exists_pos_sq_add_sq_eq_one_and_pow_eq_pow
      (Int.natAbs_pos.2 hp) (Int.natAbs_pos.2 hq)
    refine ⟨sphereMk r 0 r' 0 (by linarith), ?_⟩
    rw [seifertLink_eq_conjPow]
    refine Or.inl (Or.inl ?_)
    show conjPow ⟨r, 0⟩ p = conjPow ⟨r', 0⟩ q
    rw [hreal, hreal, hpow]
  · have key : ∀ (a b : ℕ) (z w : ℂ), 0 < a → 0 < b → ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 →
        z ^ (a : ℤ) ≠ w ^ (-(b : ℤ)) := by
      intro a b z w ha hb hzw hEq
      rw [zpow_natCast, zpow_neg, zpow_natCast] at hEq
      by_cases hw : w = 0
      · rw [hw, zero_pow hb.ne', inv_zero, pow_eq_zero_iff ha.ne'] at hEq
        rw [hEq, hw] at hzw
        norm_num at hzw
      · have hwb : w ^ b ≠ 0 := pow_ne_zero b hw
        have h1 : z ^ a * w ^ b = 1 := by rw [hEq, inv_mul_cancel₀ hwb]
        have h2 : ‖z‖ ^ a * ‖w‖ ^ b = 1 := by rw [← norm_pow, ← norm_pow, ← norm_mul, h1, norm_one]
        have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
        have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
        have hz1 : ‖z‖ < 1 := by nlinarith
        have hw1 : ‖w‖ ≤ 1 := by nlinarith
        have h3 : ‖z‖ ^ a < 1 := pow_lt_one₀ hz0 hz1 ha.ne'
        have h4 : ‖w‖ ^ b ≤ 1 := pow_le_one₀ hw0.le hw1
        have h5 : 0 ≤ ‖z‖ ^ a := pow_nonneg hz0 a
        have h6 : 0 < ‖w‖ ^ b := pow_pos hw0 b
        nlinarith
    have hn : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
      intro x
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
      have := sum_sq_apply_sphere x
      linarith
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' : (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q := hx
    obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg q
    · have : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by positivity
      omega
    · have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      exact key a b _ _ ha hb (hn x) hx'
    · have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      exact key b a _ _ hb ha (by rw [add_comm]; exact hn x) hx'.symm
    · have : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by positivity
      have h' : -(a : ℤ) * -(b : ℤ) = (a : ℤ) * (b : ℤ) := by ring
      omega

/-- Value. Exchanging `p` and `q` exchanges the two complex coordinates: `S(q, p | X')` is the
image of `S(p, q | X)` under `(z₁, z₂) ↦ (z₂, z₁)`, where `X'` is `X` with `0` and `1`
exchanged. -/
theorem mem_seifertLink_swap (p q : ℤ) (X : Set (Fin 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ seifertLink q p (Fin.rev ⁻¹' X) ↔ ∃ y ∈ seifertLink p q X,
      x.1 0 = y.1 2 ∧ x.1 1 = y.1 3 ∧ x.1 2 = y.1 0 ∧ x.1 3 = y.1 1 := by
  have h0 : ((0 : Fin 2) ∈ Fin.rev ⁻¹' X) ↔ (1 : Fin 2) ∈ X := Iff.rfl
  have h1 : ((1 : Fin 2) ∈ Fin.rev ⁻¹' X) ↔ (0 : Fin 2) ∈ X := Iff.rfl
  have key : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x.1 0 = y.1 2 → x.1 1 = y.1 3 → x.1 2 = y.1 0 → x.1 3 = y.1 1 →
        (x ∈ seifertLink q p (Fin.rev ⁻¹' X) ↔ y ∈ seifertLink p q X) := by
    intro y e0 e1 e2 e3
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, e0, e1, e2, e3, h0, h1]
    rw [eq_comm]
    tauto
  constructor
  · intro hx
    have hs := sum_sq_apply_sphere x
    refine ⟨sphereMk (x.1 2) (x.1 3) (x.1 0) (x.1 1) (by linarith), ?_, rfl, rfl, rfl, rfl⟩
    exact (key _ rfl rfl rfl rfl).1 hx
  · rintro ⟨y, hy, e0, e1, e2, e3⟩
    exact (key y e0 e1 e2 e3).2 hy

/-- Value, outside the source's domain. For `p = 0` or `q = 0` the formula does not give a link:
`S(1, 0 | ∅)` is the point `(1, 0)`, `S(0, 1 | ∅)` is the point `(0, 1)`, and `S(0, 0 | X)` is the
whole sphere. -/
theorem seifertLink_zero (X : Set (Fin 2)) :
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ seifertLink 1 0 ∅ ↔ x.1 0 = 1) ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ seifertLink 0 1 ∅ ↔ x.1 2 = 1) ∧
      seifertLink 0 0 X = Set.univ := by
  have e10 : ∀ z : ℂ, conjPow z 1 = z := fun z => by
    have h := conjPow_natCast z 1
    rw [pow_one] at h
    exact h
  have e00 : ∀ z : ℂ, conjPow z 0 = 1 := fun z => by
    have h := conjPow_natCast z 0
    rw [pow_zero] at h
    exact h
  have hone : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → ((⟨a, b⟩ : ℂ) = 1 ↔ a = 1) := by
    intro a b hab
    rw [Complex.ext_iff]
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, ?_⟩
      show b = 0
      rw [h] at hab
      nlinarith
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · have hs := sum_sq_apply_sphere x
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and,
      or_false, e10, e00]
    exact hone _ _ (by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)])
  · have hs := sum_sq_apply_sphere x
    simp only [seifertLink_eq_conjPow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and,
      or_false, e10, e00]
    rw [eq_comm]
    exact hone _ _ (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)])
  · ext x
    simp [seifertLink_eq_conjPow, e00]

/-! ### Examples -/

/-- Example. For coprime non-zero integers `p` and `q`, of any signs, the set `S(p, q | ∅)` is a
torus knot: it is the torus knot `T(p, q)` of the source. -/
theorem isTorusKnot_seifertLink {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : IsCoprime p q) :
    IsTorusKnot (seifertLink p q ∅) := by
  have hpos : ∀ a b : ℕ, (a : ℤ) ≠ 0 → (b : ℤ) ≠ 0 → IsCoprime (a : ℤ) (b : ℤ) →
      IsTorusKnot (seifertLink a b ∅) := by
    intro a b ha hb hab
    have hset : seifertLink a b ∅ =
        {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ a = (⟨x.1 2, x.1 3⟩ : ℂ) ^ b} := by
      ext x
      rw [mem_seifertLink_natCast]
      simp
    rw [hset]
    exact isTorusKnot_setOf_pow_eq_pow (Nat.pos_of_ne_zero fun h => ha (by simp [h]))
      (Nat.pos_of_ne_zero fun h => hb (by simp [h])) (Nat.isCoprime_iff_coprime.1 hab)
  have hmirror : ∀ a b : ℕ, (a : ℤ) ≠ 0 → (b : ℤ) ≠ 0 → IsCoprime (a : ℤ) (b : ℤ) →
      IsTorusKnot (seifertLink a (-(b : ℤ)) ∅) := by
    intro a b ha hb hab
    have hset : seifertLink a (-(b : ℤ)) ∅ = {x | ∃ y ∈ seifertLink a b ∅,
        x.1 0 = y.1 0 ∧ x.1 1 = y.1 1 ∧ x.1 2 = y.1 2 ∧ x.1 3 = -y.1 3} := by
      ext x
      exact mem_seifertLink_neg_right _ _ _ x
    rw [hset]
    exact isTorusKnot_mirror (hpos a b ha hb hab)
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · exact hpos a b hp hq hpq
  · exact hmirror a b hp (neg_ne_zero.1 hq) ((IsCoprime.neg_right_iff _ _).1 hpq)
  · have h := seifertLink_neg_neg (a : ℤ) (-(b : ℤ)) ∅
    rw [neg_neg] at h
    rw [h]
    exact hmirror a b (neg_ne_zero.1 hp) hq ((IsCoprime.neg_left_iff _ _).1 hpq)
  · rw [seifertLink_neg_neg]
    exact hpos a b (neg_ne_zero.1 hp) (neg_ne_zero.1 hq) ((IsCoprime.neg_neg_iff _ _).1 hpq)

/-- Value. For coprime non-zero `p` and `q`, of any signs, the set `S(p, q | ∅)` is ambient isotopic
to the curve `z ↦ (z ^ q, z ^ p)/√2`, `|z| = 1`, on the Clifford torus, the parametrisation that
the source gives for it; here `z ^ n` is the usual power with an integer exponent. -/
theorem ambientIsotopic_seifertLink_torusCurve {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : IsCoprime p q) :
    AmbientIsotopic (seifertLink p q ∅)
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ q / ((Real.sqrt 2 : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ p / ((Real.sqrt 2 : ℝ) : ℂ)} := by
  rw [← range_cliffordCurve]
  have hneg : ∀ a b : ℤ, Set.range (cliffordCurve (-a) (-b)) = Set.range (cliffordCurve a b) := by
    intro a b
    have h : cliffordCurve (-a) (-b) = cliffordCurve a b ∘ fun z => z⁻¹ := by
      funext z
      simp [cliffordCurve, zpow_neg]
    rw [h, Function.Surjective.range_comp fun z => ⟨z⁻¹, inv_inv z⟩]
  have hmir : ∀ a b : ℤ,
      sphereMirror '' Set.range (cliffordCurve a b) = Set.range (cliffordCurve (-a) b) := by
    intro a b
    rw [← Set.range_comp]
    congr 1
    funext z
    obtain ⟨h0, h1, h2, h3⟩ := sphereMirror_apply (cliffordCurve a b z)
    obtain ⟨c0, c1, c2, c3⟩ := cliffordMap_apply (z ^ b) (z ^ a)
    obtain ⟨d0, d1, d2, d3⟩ := cliffordMap_apply (z ^ b) (z ^ (-a))
    apply sphere_ext_apply
    · show (sphereMirror (cliffordCurve a b z)).1 0 = (cliffordMap (z ^ b) (z ^ (-a))).1 0
      rw [h0, d0]; exact c0
    · show (sphereMirror (cliffordCurve a b z)).1 1 = (cliffordMap (z ^ b) (z ^ (-a))).1 1
      rw [h1, d1]; exact c1
    · show (sphereMirror (cliffordCurve a b z)).1 2 = (cliffordMap (z ^ b) (z ^ (-a))).1 2
      rw [h2, d2, zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_re]; exact c2
    · show (sphereMirror (cliffordCurve a b z)).1 3 = (cliffordMap (z ^ b) (z ^ (-a))).1 3
      rw [h3, d3, zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_im, mul_neg]
      exact congrArg Neg.neg c3
  have hconj : ∀ (K L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      AmbientIsotopic K L → AmbientIsotopic (sphereMirror '' K) (sphereMirror '' L) := by
    rintro K L ⟨h, hc, h0, h1⟩
    refine ⟨fun t => (sphereMirror.symm.trans (h t)).trans sphereMirror, ?_, ?_, ?_⟩
    · exact sphereMirror.continuous.comp (hc.comp
        (continuous_fst.prodMk (sphereMirror.symm.continuous.comp continuous_snd)))
    · ext x : 1
      simp [h0]
    · rw [← Set.image_comp, ← h1, ← Set.image_comp]
      congr 1
      funext x
      simp
  have hset : ∀ a b : ℕ, seifertLink a b ∅ =
      {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ a = (⟨x.1 2, x.1 3⟩ : ℂ) ^ b} := by
    intro a b
    ext x
    rw [mem_seifertLink_natCast]
    simp
  have hpos : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      AmbientIsotopic (seifertLink a b ∅) (Set.range (cliffordCurve a b)) := by
    intro a b ha hb hab
    rw [hset]
    exact ambientIsotopic_setOf_pow_eq_pow_range_cliffordCurve ha hb hab
  have hmix : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      AmbientIsotopic (seifertLink (-(a : ℤ)) b ∅) (Set.range (cliffordCurve (-(a : ℤ)) b)) := by
    intro a b ha hb hab
    have hs : seifertLink (-(a : ℤ)) b ∅ = sphereMirror '' seifertLink a b ∅ := by
      rw [sphereMirror_image, ← seifertLink_neg_neg, neg_neg]
      ext x
      exact mem_seifertLink_neg_right _ _ _ x
    rw [hs, ← hmir]
    exact hconj _ _ (hpos a b ha hb hab)
  have hp' := Int.natAbs_pos.2 hp
  have hq' := Int.natAbs_pos.2 hq
  have hc : Nat.Coprime p.natAbs q.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hpq
  rcases Int.natAbs_eq p with hP | hP <;> rcases Int.natAbs_eq q with hQ | hQ <;>
    rw [hP, hQ]
  · exact hpos _ _ hp' hq' hc
  · have h := seifertLink_neg_neg (-(p.natAbs : ℤ)) (q.natAbs : ℤ) ∅
    have h' := hneg (-(p.natAbs : ℤ)) (q.natAbs : ℤ)
    rw [neg_neg] at h h'
    rw [h, h']
    exact hmix _ _ hp' hq' hc
  · exact hmix _ _ hp' hq' hc
  · rw [seifertLink_neg_neg, hneg]
    exact hpos _ _ hp' hq' hc

/-- Example. For positive integers `p` and `q` the set `S(p, q | ∅)` is the set of points of a
link with `gcd(p, q)` components that is isotopic to the torus link `Knot.torusLink p q`. -/
theorem exists_isotopic_torusLink_carrier_eq_seifertLink {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q),
      L.IsotopicB (torusLink p q) ∧ L.carrier = seifertLink p q ∅ := by
  obtain ⟨L, hL, hc⟩ := TorusRadius.exists_isotopic_torusLink_carrier_eq hp hq
  refine ⟨L, hL, ?_⟩
  rw [hc]
  ext x
  rw [mem_seifertLink_natCast]
  simp

/-- Example. The set `S(2, 2 | ∅)` is the union of the two great circles `z₂ = z₁` and
`z₂ = -z₁`. -/
theorem mem_seifertLink_two_two_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ seifertLink 2 2 ∅ ↔
      (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨ (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1) := by
  have h := mem_seifertLink_natCast 2 2 ∅ x
  have e : seifertLink ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) ∅ = seifertLink 2 2 ∅ := rfl
  rw [e] at h
  rw [h]
  simp only [Set.mem_empty_iff_false, false_and, or_false]
  rw [sq_eq_sq_iff_eq_or_eq_neg, Complex.ext_iff, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.neg_im]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Property. The power with conjugates is continuous in the base. -/
theorem continuous_conjPow (n : ℤ) : Continuous fun z : ℂ => conjPow z n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [conjPow_natCast]
    exact continuous_pow k
  · simp only [conjPow_neg_natCast]
    exact Complex.continuous_conj.pow k

/-- Property. For all integers `p`, `q` and all `X` the set `S(p, q | X)` is closed. -/
theorem isClosed_seifertLink (p q : ℤ) (X : Set (Fin 2)) : IsClosed (seifertLink p q X) := by
  have h1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨x.1 0, x.1 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply_sphere 0).prodMk (continuous_apply_sphere 1))
  have h2 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨x.1 2, x.1 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply_sphere 2).prodMk (continuous_apply_sphere 3))
  have hA : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      conjPow ⟨x.1 0, x.1 1⟩ p = conjPow ⟨x.1 2, x.1 3⟩ q} :=
    isClosed_eq ((continuous_conjPow p).comp h1) ((continuous_conjPow q).comp h2)
  have hc : ∀ i j : Fin 4, IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 i = 0 ∧ x.1 j = 0} := fun i j =>
    (isClosed_eq (continuous_apply_sphere i) continuous_const).inter
      (isClosed_eq (continuous_apply_sphere j) continuous_const)
  have hB : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (0 : Fin 2) ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} := by
    by_cases h : (0 : Fin 2) ∈ X
    · simpa [h] using hc 2 3
    · simp [h]
  have hC : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (1 : Fin 2) ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0} := by
    by_cases h : (1 : Fin 2) ∈ X
    · simpa [h] using hc 0 1
    · simp [h]
  rw [seifertLink_eq_conjPow]
  exact (hA.union hB).union hC

/-- Property. For non-zero `p` and `q`, with `d = gcd(p, q)`, the set `S(p, q | X)` is a union of
fibres of a Seifert fibration of the 3-sphere, the fibration by the orbits of the circle action
`θ • (z₁, z₂) = (θ ^ (q / d) z₁, θ ^ (p / d) z₂)`; so the complement of `S(p, q | X)` admits a
Seifert fibration. -/
theorem exists_seifertFibration_seifertLink {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (X : Set (Fin 2)) :
    (∃ S : Manifold3.SeifertFibration (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, S.fibres.r x y ↔ ∃ θ : Circle,
        (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ (q / (Int.gcd p q : ℤ)) : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) ∧
          (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ (p / (Int.gcd p q : ℤ)) : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ)) ∧
        ∀ x ∈ seifertLink p q X, ∀ y, S.fibres.r x y → y ∈ seifertLink p q X) ∧
      Nonempty (Manifold3.SeifertFibration ↥(seifertLink p q X)ᶜ) := by
  have hd : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left q hp
  have hab := isCoprime_div_gcd hd
  have e1 : q / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ) = q :=
    Int.ediv_mul_cancel (Int.gcd_dvd_right p q)
  have e2 : p / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ) = p :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left p q)
  have ha0 : q / (Int.gcd p q : ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact hq e1.symm
  have hb0 : p / (Int.gcd p q : ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e2
    exact hp e2.symm
  have hcomm : q / (Int.gcd p q : ℤ) * p = p / (Int.gcd p q : ℤ) * q := by
    calc q / (Int.gcd p q : ℤ) * p
        = q / (Int.gcd p q : ℤ) * (p / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) := by rw [e2]
      _ = p / (Int.gcd p q : ℤ) * (q / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) := by ring
      _ = p / (Int.gcd p q : ℤ) * q := by rw [e1]
  obtain ⟨S, hS⟩ := Manifold3.exists_seifertFibration_sphere hab ha0 hb0
  have hz : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = 0 ↔ a = 0 ∧ b = 0 := fun a b => Complex.ext_iff
  have hsat : ∀ x ∈ seifertLink p q X, ∀ y, S.fibres.r x y → y ∈ seifertLink p q X := by
    rw [seifertLink_eq_conjPow]
    intro x hx y hxy
    obtain ⟨θ, h1, h2⟩ := (hS x y).1 hxy
    have h1' : (⟨y.1 0, y.1 1⟩ : ℂ) =
        (θ ^ (q / (Int.gcd p q : ℤ)) : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) := h1
    have h2' : (⟨y.1 2, y.1 3⟩ : ℂ) =
        (θ ^ (p / (Int.gcd p q : ℤ)) : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ) := h2
    rcases hx with (hx | ⟨hX, hx2, hx3⟩) | ⟨hX, hx0, hx1⟩
    · refine Or.inl (Or.inl ?_)
      have hx' : conjPow ⟨x.1 0, x.1 1⟩ p = conjPow ⟨x.1 2, x.1 3⟩ q := hx
      show conjPow ⟨y.1 0, y.1 1⟩ p = conjPow ⟨y.1 2, y.1 3⟩ q
      rw [h1', h2', conjPow_mul, conjPow_mul, conjPow_circle, conjPow_circle, hx', ← zpow_mul,
        ← zpow_mul, hcomm]
    · refine Or.inl (Or.inr ⟨hX, ?_⟩)
      have h0 : (⟨x.1 2, x.1 3⟩ : ℂ) = 0 := (hz _ _).2 ⟨hx2, hx3⟩
      rw [h0, mul_zero] at h2'
      exact (hz _ _).1 h2'
    · refine Or.inr ⟨hX, ?_⟩
      have h0 : (⟨x.1 0, x.1 1⟩ : ℂ) = 0 := (hz _ _).2 ⟨hx0, hx1⟩
      rw [h0, mul_zero] at h1'
      exact (hz _ _).1 h1'
  exact ⟨⟨S, hS, hsat⟩, ⟨S.restrictCompl _ (isClosed_seifertLink p q X) hsat⟩⟩

/-- Example. The set `S(1, 1 | ∅)`, the great circle `z₁ = z₂`, is an unknot: it is ambient
isotopic to the great circle `z₂ = 0`. -/
theorem ambientIsotopic_seifertLink_one_one_greatCircle :
    AmbientIsotopic (seifertLink 1 1 ∅)
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  have h11 : seifertLink 1 1 ∅ = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (⟨x.1 0, x.1 1⟩ : ℂ) ^ 1 = (⟨x.1 2, x.1 3⟩ : ℂ) ^ 1} := by
    ext x
    have h := mem_seifertLink_natCast 1 1 ∅ x
    have e : seifertLink ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ∅ = seifertLink 1 1 ∅ := rfl
    rw [e] at h
    rw [h]
    simp
  have i11 := ambientIsotopic_setOf_pow_eq_pow_range_cliffordCurve (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have e11 : cliffordCurve ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = cliffordCurve 1 1 := rfl
  rw [e11, ← h11, ← tilt_image_greatCircle] at i11
  exact i11.trans (ambientIsotopic_tilt_image _ _).symm

/-! ### Non-examples -/

/-- Non-example. The set `S(3, 2 | ∅)`, a trefoil, is knotted: it is not ambient isotopic to the
unknot `S(1, 1 | ∅)`, the great circle `z₁ = z₂`. -/
theorem not_ambientIsotopic_seifertLink_three_two_seifertLink_one_one :
    ¬ AmbientIsotopic (seifertLink 3 2 ∅) (seifertLink 1 1 ∅) := by
  have h32 : seifertLink 3 2 ∅ = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (⟨x.1 0, x.1 1⟩ : ℂ) ^ 3 = (⟨x.1 2, x.1 3⟩ : ℂ) ^ 2} := by
    ext x
    have h := mem_seifertLink_natCast 3 2 ∅ x
    have e : seifertLink ((3 : ℕ) : ℤ) ((2 : ℕ) : ℤ) ∅ = seifertLink 3 2 ∅ := rfl
    rw [e] at h
    rw [h]
    simp
  have i32 := ambientIsotopic_setOf_pow_eq_pow_range_cliffordCurve (p := 3) (q := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have e32 : cliffordCurve ((3 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = cliffordCurve 3 2 := rfl
  rw [e32, ← h32] at i32
  have hs : ∀ s : Circle, SphereTrefoil.curve s = cliffordCurve 3 2 s := by
    intro s
    have h2 : ((s ^ (2 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 2 := by
      rw [zpow_ofNat, Circle.coe_pow]
    have h3 : ((s ^ (3 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 3 := by
      rw [zpow_ofNat, Circle.coe_pow]
    apply sphere_ext_apply <;>
      simp only [cliffordCurve, cliffordMap, sphereMk_apply_zero, sphereMk_apply_one,
        sphereMk_apply_two, sphereMk_apply_three, h2, h3, cliffordRadius] <;>
      simp [SphereTrefoil.curve, SphereTrefoil.pt, div_eq_inv_mul]
  have hr : Set.range (cliffordCurve 3 2) = Set.range SphereTrefoil.curve := by
    congr 1
    funext s
    exact (hs s).symm
  intro hiso
  have hfinal : AmbientIsotopic (Set.range (cliffordCurve 3 2))
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} :=
    i32.symm.trans (hiso.trans ambientIsotopic_seifertLink_one_one_greatCircle)
  rw [hr] at hfinal
  exact SphereTrefoil.not_ambientIsotopic_range_curve_greatCircle hfinal

/-- Non-example. The set `S(2, 2 | ∅)` is not a knot: it is not a torus knot, although
`S(1, 1 | ∅)` is one. -/
theorem not_isTorusKnot_seifertLink_two_two : ¬ IsTorusKnot (seifertLink 2 2 ∅) := by
  have h : seifertLink 2 2 ∅ = {x | (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨
      (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1)} := by
    ext x
    exact mem_seifertLink_two_two_iff x
  have hiso : AmbientIsotopic ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) (seifertLink 2 2 ∅) := by
    rw [h, ← tilt_image_axes, Set.union_comm]
    exact ambientIsotopic_tilt_image _ _
  intro hT
  exact not_isTorusKnot_hopfLink ((isTorusKnot_iff_of_ambientIsotopic hiso).2 hT)

/-! ### Key-chain links -/

/-- Value. With no key the key-chain link is the great circle `z₁ = 0`; it is an unknot, being
ambient isotopic to the great circle `z₂ = 0`. -/
theorem keyChainLink_zero :
    keyChainLink 0 = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∧
      AmbientIsotopic {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ x.1 3 = 0} (keyChainLink 0) := by
  have h : keyChainLink 0 = {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
    ext x
    simp [keyChainLink]
  refine ⟨h, ?_⟩
  rw [h, ← tilt_image_greatCircle_snd]
  exact ambientIsotopic_tilt_image _ _

/-- Value. With one key the key-chain link is the union of the two great circles `z₁ = 0` and
`z₂ = 0`, the Hopf link `H¹` of the source. -/
theorem keyChainLink_one :
    keyChainLink 1 = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = 0 ∧ x.1 3 = 0} := by
  ext x
  simp [keyChainLink]

/-- Value. One more key adds the circle `z₂ = n / (n + 1)`. -/
theorem keyChainLink_succ (n : ℕ) :
    keyChainLink (n + 1) = keyChainLink n ∪ {x | x.1 2 = (n : ℝ) / (n + 1) ∧ x.1 3 = 0} := by
  ext x
  simp only [keyChainLink, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact Or.inl (Or.inr ⟨j, hlt, h⟩)
      · exact Or.inr h
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩

/-- Example. The key-chain link with one key is ambient isotopic to `S(2, 2 | ∅)`: both are the
Hopf link. -/
theorem ambientIsotopic_keyChainLink_one_seifertLink_two_two :
    AmbientIsotopic (keyChainLink 1) (seifertLink 2 2 ∅) := by
  have h : seifertLink 2 2 ∅ = {x | (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨
      (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1)} := by
    ext x
    exact mem_seifertLink_two_two_iff x
  rw [keyChainLink_one, h, ← tilt_image_axes]
  exact ambientIsotopic_tilt_image _ _

/-- Value. The sets `S(1, q | X)` that the source keeps out of its torus knots and Seifert links,
where `p` may not divide `q`: for every `q ≥ 1` the set `S(1, q | ∅)`, the curve `z₁ = z₂ ^ q`,
is ambient isotopic to the key-chain link without keys, an unknot, and the set `S(1, q | {0})`,
this curve together with the great circle `z₂ = 0`, is ambient isotopic to the key-chain link
with one key, the Hopf link. -/
theorem ambientIsotopic_seifertLink_one_keyChainLink {q : ℕ} (hq : 0 < q) :
    AmbientIsotopic (seifertLink 1 q ∅) (keyChainLink 0) ∧
      AmbientIsotopic (seifertLink 1 q {0}) (keyChainLink 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hset : ∀ X : Set (Fin 2), (1 : Fin 2) ∉ X → seifertLink 1 ((k + 1 : ℕ) : ℤ) X =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (⟨x.1 0, x.1 1⟩ : ℂ) = (⟨x.1 2, x.1 3⟩ : ℂ) ^ (k + 1)} ∪
        {x | (0 : Fin 2) ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} := by
    intro X hX
    ext x
    have h := mem_seifertLink_natCast 1 (k + 1) X x
    have e : seifertLink ((1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) X =
        seifertLink 1 ((k + 1 : ℕ) : ℤ) X := rfl
    rw [e] at h
    rw [h]
    simp [hX]
  constructor
  · rw [hset ∅ (by simp), keyChainLink_zero.1]
    have h := ambientIsotopic_setOf_eq_pow_union k ((0 : Fin 2) ∈ (∅ : Set (Fin 2)))
    have e : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | (0 : Fin 2) ∈ (∅ : Set (Fin 2)) ∧ x.1 2 = 0 ∧ x.1 3 = 0} =
        {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
      ext x
      simp
    rw [e] at h
    exact h
  · rw [hset {0} (by simp), keyChainLink_one]
    have h := ambientIsotopic_setOf_eq_pow_union k ((0 : Fin 2) ∈ ({0} : Set (Fin 2)))
    have e : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} ∪
        {x | (0 : Fin 2) ∈ ({0} : Set (Fin 2)) ∧ x.1 2 = 0 ∧ x.1 3 = 0} =
        {x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = 0 ∧ x.1 3 = 0} := by
      ext x
      simp
    rw [e] at h
    exact h

/-- Property. The key-chain link with `n` keys has `n + 1` components: it is the union of `n + 1`
pairwise disjoint simple closed curves. -/
theorem exists_circles_keyChainLink (n : ℕ) :
    ∃ γ : Fin (n + 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (γ i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      keyChainLink n = ⋃ i, Set.range (γ i) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_circles_iUnion_range_eq n
  exact ⟨γ, h1, h2, h3.symm⟩

/-- Property. Every key goes once around the ring and is not linked with the other keys: the
`j`-th key, the circle `z₂ = j / (j + 1)`, bounds an embedded disc that meets the key-chain link,
apart from its boundary, in exactly one point, and this point lies on the ring `z₁ = 0`. -/
theorem exists_disc_keyChainLink {n j : ℕ} (hj : j < n) :
    ∃ D : Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding D ∧
      D '' {w | ‖(w : ℂ)‖ = 1} = {x | x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0} ∧
      ∃ w₀ : Metric.closedBall (0 : ℂ) 1, ‖(w₀ : ℂ)‖ < 1 ∧ (D w₀).1 0 = 0 ∧ (D w₀).1 1 = 0 ∧
        Set.range D ∩ keyChainLink n =
          {x | x.1 2 = (j : ℝ) / (j + 1) ∧ x.1 3 = 0} ∪ {D w₀} := by
  obtain ⟨D, hD, himg, h2, h3, h01⟩ := exists_disc_setOf_snd_eq (natCast_div_succ_sq_lt_one j)
  have h0mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hD0 := (h01 ⟨0, h0mem⟩).2 rfl
  refine ⟨D, hD, himg, ⟨0, h0mem⟩, by simp, hD0.1, hD0.2, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨w, rfl⟩, hw⟩
    rcases hw with hw | ⟨k, -, hk2, hk3⟩
    · refine Or.inr ?_
      have hw0 : (w : ℂ) = 0 := (h01 w).1 hw
      have : w = ⟨0, h0mem⟩ := Subtype.ext hw0
      rw [this]
      rfl
    · exact Or.inl ⟨h2 w, hk3⟩
  · rintro (hx | hx)
    · refine ⟨?_, Or.inr ⟨j, hj, hx⟩⟩
      have hx' : x ∈ D '' {w | ‖(w : ℂ)‖ = 1} := by
        rw [himg]
        exact hx
      obtain ⟨w, -, rfl⟩ := hx'
      exact ⟨w, rfl⟩
    · have hx' : x = D ⟨0, h0mem⟩ := hx
      rw [hx']
      exact ⟨⟨_, rfl⟩, Or.inl hD0⟩

/-- Value. The complement of the key-chain link with `n` keys is homeomorphic to the product of
the open unit disc minus the `n` points `j / (j + 1)` with the circle, by the map
`(z₁, z₂) ↦ (z₂, z₁/|z₁|)`; so it admits a Seifert fibration, with the circles `z₂ = c` as
fibres. -/
theorem nonempty_homeomorph_compl_keyChainLink (n : ℕ) :
    Nonempty (↥(keyChainLink n)ᶜ ≃ₜ
        {w : ℂ | ‖w‖ < 1 ∧ ∀ j < n, w ≠ (((j : ℝ) / (j + 1) : ℝ) : ℂ)} × Circle) ∧
      Nonempty (Manifold3.SeifertFibration ↥(keyChainLink n)ᶜ) :=
  ⟨nonempty_homeomorph_compl_greatCircle_union_circles n,
    nonempty_seifertFibration_compl_greatCircle_union_circles n⟩

/-- Value. It is the image in the 3-sphere of the key chain `Knot.keyChain n` of `ℝ³`, up to
isotopies in `ℝ³` and in the sphere. -/
theorem exists_isotopicB_ambientIsotopic_keyChainLink (n : ℕ) :
    ∃ L, (keyChain n).IsotopicB L ∧ AmbientIsotopic L.toSphere.carrier (keyChainLink n) :=
  exists_isotopicB_keyChain n

/-- Property. The key-chain link grows with the number of keys. -/
theorem keyChainLink_mono {m n : ℕ} (h : m ≤ n) : keyChainLink m ⊆ keyChainLink n := by
  rintro x (hx | ⟨j, hj, hx⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨j, lt_of_lt_of_le hj h, hx⟩

/-- Property. The key-chain link is its own mirror image under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere. -/
theorem mem_keyChainLink_mirror (n : ℕ) {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) (h3 : x.1 3 = -y.1 3) :
    x ∈ keyChainLink n ↔ y ∈ keyChainLink n := by
  simp only [keyChainLink, Set.mem_union, Set.mem_ofPred_eq, h0, h1, h2, h3, neg_eq_zero]

/-- Value. Points on and off the key-chain link with two keys: the point `(1, 0)` of the first
key `z₂ = 0` and the point `(√3/2, 1/2)` of the second key `z₂ = 1/2` lie on it; the antipode
`(-√3/2, -1/2)` of the latter does not, so the second key is not a great circle; and the point
`(√3/2, 1/2)` does not lie on the key-chain link with one key. -/
theorem keyChainLink_two_points
    (x y z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : x.1 0 = 1) (hy : y.1 2 = 1 / 2 ∧ y.1 3 = 0) (hz : z.1 2 = -(1 / 2) ∧ z.1 3 = 0) :
    x ∈ keyChainLink 2 ∧ y ∈ keyChainLink 2 ∧ z ∉ keyChainLink 2 ∧ y ∉ keyChainLink 1 := by
  have hsx := sum_sq_apply_sphere x
  have hsy := sum_sq_apply_sphere y
  have hsz := sum_sq_apply_sphere z
  have hx2 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  have hx3 : x.1 3 = 0 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  refine ⟨Or.inr ⟨0, by norm_num, by simp [hx2], hx3⟩,
    Or.inr ⟨1, by norm_num, by rw [hy.1]; norm_num, hy.2⟩, ?_, ?_⟩
  · rintro (⟨h0, h1⟩ | ⟨j, -, h2, -⟩)
    · have h0' : z.1 0 = 0 := h0
      have h1' : z.1 1 = 0 := h1
      rw [h0', h1', hz.1, hz.2] at hsz
      norm_num at hsz
    · have h2' : z.1 2 = (j : ℝ) / (j + 1) := h2
      have hpos : (0 : ℝ) ≤ (j : ℝ) / (j + 1) := by positivity
      rw [hz.1] at h2'
      linarith
  · rw [keyChainLink_one]
    rintro (⟨h0, h1⟩ | ⟨h2, -⟩)
    · have h0' : y.1 0 = 0 := h0
      have h1' : y.1 1 = 0 := h1
      rw [h0', h1', hy.1, hy.2] at hsy
      norm_num at hsy
    · have h2' : y.1 2 = 0 := h2
      rw [hy.1] at h2'
      norm_num at h2'

/-- Non-example. The key-chain link with one key is not a knot: it is not a torus knot, although
the key-chain link with no key is one. -/
theorem isTorusKnot_keyChainLink_zero_and_not_one :
    IsTorusKnot (keyChainLink 0) ∧ ¬ IsTorusKnot (keyChainLink 1) := by
  refine ⟨?_, ?_⟩
  · exact (isTorusKnot_iff_of_ambientIsotopic keyChainLink_zero.2).1 isTorusKnot_greatCircle.1
  · rw [keyChainLink_one, Set.union_comm]
    exact not_isTorusKnot_hopfLink

end Knot
