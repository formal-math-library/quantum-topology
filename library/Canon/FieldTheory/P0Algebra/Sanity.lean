/-
Tests for commutative dg algebras and P₀ algebras of elements.
-/
import Canon.FieldTheory.P0Algebra
import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sanity checks for P₀ algebras

The polyvector fields `ℝ[x] ⊕ ℝ[x] ξ` on the line, `ξ = ∂/∂x` of degree `-1`, with the Schouten
bracket and the contraction with the differential of a function, are a P₀ algebra with a bracket
and a differential that are not zero.  The divergence is no derivation of the product, and the
symmetrised bracket is none of a P₀ algebra.  A commutative dg algebra in non-negative degrees
gives one in the sense tested here, and so does a commutative algebra put in degree zero.

The cochains of the two-dimensional non-abelian Lie algebra, spanned by `1`, `e₁`, `e₂` and
`e₁ e₂` with `d e₂ = e₁ e₂`, have two odd elements whose product is not zero and changes sign
when they are exchanged; with the symmetric product they are no commutative dg algebra.  From the
laws follow the right unit, linearity in the second factor, the vanishing of `d 1` and of squares
of odd elements, and that the product of a boundary and a cocycle is a boundary.

On a square-zero extension `K ⊕ M` the differentials are the linear maps of `M` with square zero
and, with `M` in degree `-1`, the brackets are the Lie brackets on `M`.  The symmetrised product of
matrices and a bracket that the differential does not respect are refused.  The Lie superalgebra
`gl(1|1)`, which has even and odd elements, gives a P₀ algebra in which the signs of the Jacobi
identity and of the differential matter.  A bracket may be changed off the homogeneous elements.
-/

namespace P0AlgebraTests

open Polynomial

noncomputable section

/-- A pair `(f, g)` stands for `f + g ξ`. -/
abbrev Pair : Type := ℝ[X] × ℝ[X]

/-- The polyvector fields of degree `p`. -/
def piece (p : ℤ) : Set Pair :=
  {v | (p ≠ 0 → v.1 = 0) ∧ (p ≠ -1 → v.2 = 0)}

/-- The product. -/
def product (a b : Pair) : Pair := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

/-- The contraction with `x dx`. -/
def contraction (a : Pair) : Pair := (a.2 * X, 0)

/-- The divergence. -/
def divergence (a : Pair) : Pair := (derivative a.2, 0)

/-- The Schouten bracket. -/
def schouten (a b : Pair) : Pair :=
  (a.2 * derivative b.1 - b.2 * derivative a.1, a.2 * derivative b.2 - b.2 * derivative a.2)

theorem piece_cases {p : ℤ} {a : Pair} (h : a ∈ piece p) :
    (p = 0 ∧ a = (a.1, 0)) ∨ (p = -1 ∧ a = (0, a.2)) ∨ a = 0 := by
  by_cases h0 : p = 0
  · exact .inl ⟨h0, Prod.ext rfl (h.2 (by omega))⟩
  by_cases h1 : p = -1
  · exact .inr (.inl ⟨h1, Prod.ext (h.1 h0) rfl⟩)
  exact .inr (.inr (Prod.ext (h.1 h0) (h.2 h1)))

theorem negOnePow_smul_pair (k : ℤ) (a : Pair) :
    k.negOnePow • a = (if Even k then a else -a) := by
  by_cases h : Even k
  · simp [Int.negOnePow_even k h, h]
  · simp [Int.negOnePow_odd k (Int.not_even_iff_odd.mp h), h]

theorem isCommDGAlgebraOn_polyvector :
    IsCommDGAlgebraOn ℝ piece ((1, 0) : Pair) product contraction where
  zero_mem p := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem p a ha b hb :=
    ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
  smul_mem p c a ha := ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩
  one_mem := by simp [piece]
  mul_mem p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb]; simp [piece, product])
  d_mem p a ha := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      (rw [ea]; simp [piece, contraction])
  add_mul p q a _ a' _ b _ := by ext1 <;> simp [product] <;> ring
  smul_mul p q c a _ b _ := by ext1 <;> simp [product]
  one_mul p a _ := by ext1 <;> simp [product]
  mul_assoc p q r a _ b _ c _ := by ext1 <;> simp [product] <;> ring
  mul_comm p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_pair]; ext1 <;> simp [product, mul_comm])
  d_add p a _ b _ := by ext1 <;> simp [contraction, add_mul]
  d_smul p c a _ := by ext1 <;> simp [contraction]
  d_d p a _ := by ext1 <;> simp [contraction]
  d_mul p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_pair]; ext1 <;> simp [product, contraction] <;> ring)

theorem isP0AlgebraOn_polyvector :
    IsP0AlgebraOn ℝ piece ((1, 0) : Pair) product contraction schouten where
  __ := isCommDGAlgebraOn_polyvector
  br_mem p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb]; simp [piece, schouten])
  add_br p q a _ a' _ b _ := by ext1 <;> simp [schouten] <;> ring
  smul_br p q c a _ b _ := by ext1 <;> simp [schouten, smul_sub]
  br_comm p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_pair]; ext1 <;> simp [schouten])
  br_mul p q r a ha b hb c hc := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        rcases piece_cases hc with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
          (rw [ea, eb, ec, negOnePow_smul_pair]; ext1 <;> simp [schouten, product] <;> ring)
  jacobi p q r a ha b hb c hc := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        rcases piece_cases hc with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
          (rw [ea, eb, ec, negOnePow_smul_pair]; ext1 <;> simp [schouten] <;> ring)
  d_br p q a ha b hb := by
    rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_pair]; ext1 <;> simp [schouten, contraction] <;> ring)

/-- The vector field and the coordinate have bracket one, and the differential is not zero. -/
theorem schouten_values :
    schouten (0, 1) (X, 0) = (1, 0) ∧ schouten (X, 0) (0, 1) = (-1, 0) ∧
      contraction (0, 1) = (X, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext1 <;> simp [schouten, contraction]

/-- The divergence has degree one and square zero but is no derivation. -/
theorem not_isCommDGAlgebraOn_divergence :
    ¬IsCommDGAlgebraOn ℝ piece ((1, 0) : Pair) product divergence := by
  intro h
  have h1 := h.d_mul 0 (-1) (X, 0) (by simp [piece]) (0, 1) (by simp [piece])
  simp [product, divergence] at h1

/-- The bracket with the wrong relative sign is no P₀ bracket. -/
theorem not_isP0AlgebraOn_symmetrised :
    ¬IsP0AlgebraOn ℝ piece ((1, 0) : Pair) product contraction
      (fun a b => (a.2 * derivative b.1 + b.2 * derivative a.1, 0)) := by
  intro h
  have h1 := h.br_comm (-1) 0 (0, 1) (by simp [piece]) (X, 0) (by simp [piece])
  norm_num [Prod.ext_iff] at h1

/-- Each piece contains zero: over a zero module, empty negative pieces are not allowed. -/
theorem not_isCommDGAlgebraOn_empty :
    ¬IsCommDGAlgebraOn ℤ (fun p => {_a : PUnit.{1} | 0 ≤ p}) PUnit.unit (fun _ _ => PUnit.unit)
      (fun _ => PUnit.unit) := fun h => absurd (h.zero_mem (-1)) (by simp)

/-- The pieces are closed under sums: the diagonal and one axis of the plane are not enough. -/
theorem not_isCommDGAlgebraOn_twoLines :
    ¬IsCommDGAlgebraOn ℝ (fun p => {v : ℝ × ℝ | if p = 0 then v.1 = v.2 ∨ v.2 = 0 else v = 0})
      (1, 1) (· * ·) (fun _ => 0) := by
  intro h
  have h1 := h.add_mem 0 (1, 1) (by simp) (1, 0) (by simp)
  norm_num at h1

/-- The bracket is a derivation in the first argument as well. -/
theorem mul_br {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {S : ℤ → Set V}
    {one : V} {mul : V → V → V} {d : V → V} {br : V → V → V}
    (h : IsP0AlgebraOn R S one mul d br) {p q r : ℤ} {a b c : V} (ha : a ∈ S p) (hb : b ∈ S q)
    (hc : c ∈ S r) : br (mul a b) c = -(((p + q + 1) * (r + 1)).negOnePow •
      (mul (br c a) b + ((r + 1) * p).negOnePow • mul a (br c b))) := by
  rw [h.br_comm (p + q) r _ (h.mul_mem p q a ha b hb) c hc, h.br_mul r p q c hc a ha b hb]

/-- A commutative dg algebra graded by the natural numbers gives one on the integers. -/
theorem isCommDGAlgebraOn_commDGAlgebra {K : Type*} {A : Type*} [Field K] [Ring A] [Algebra K A]
    (D : CommDGAlgebra K A) :
    IsCommDGAlgebraOn K (fun p : ℤ => {a : A | a = 0 ∨ ∃ i : ℕ, (i : ℤ) = p ∧ a ∈ D.deg i})
      1 (· * ·) D.d where
  zero_mem _ := .inl rfl
  add_mem p a ha b hb := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · simpa using hb
    rcases hb with rfl | ⟨j, hj, hb⟩
    · exact .inr ⟨i, rfl, by simpa using ha⟩
    exact .inr ⟨i, rfl, add_mem ha (by obtain rfl := Nat.cast_inj.mp hj; exact hb)⟩
  smul_mem p c a ha := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · exact .inl (smul_zero c)
    exact .inr ⟨i, rfl, Submodule.smul_mem _ c ha⟩
  one_mem := .inr ⟨0, rfl, D.one_mem⟩
  mul_mem p q a ha b hb := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · exact .inl (zero_mul b)
    rcases hb with rfl | ⟨j, rfl, hb⟩
    · exact .inl (mul_zero a)
    exact .inr ⟨i + j, by push_cast; rfl, D.mul_mem ha hb⟩
  d_mem p a ha := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · exact .inl (map_zero D.d)
    exact .inr ⟨i + 1, by push_cast; rfl, D.d_mem ha⟩
  add_mul p q a _ a' _ b _ := add_mul a a' b
  smul_mul p q c a _ b _ := smul_mul_assoc c a b
  one_mul p a _ := one_mul a
  mul_assoc p q r a _ b _ c _ := mul_assoc a b c
  mul_comm p q a ha b hb := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · simp
    rcases hb with rfl | ⟨j, rfl, hb⟩
    · simp
    rw [D.mul_comm' ha hb, ← Nat.cast_mul]
    rcases Nat.even_or_odd (i * j) with h | h
    · simp only [h.neg_one_pow, Int.negOnePow_even _ ((Int.even_coe_nat _).mpr h), one_smul]
    · simp only [h.neg_one_pow, Int.negOnePow_odd _ ((Int.odd_coe_nat _).mpr h), neg_smul,
        one_smul, Units.neg_smul]
  d_add p a _ b _ := map_add D.d a b
  d_smul p c a _ := map_smul D.d c a
  d_d p a _ := LinearMap.congr_fun D.d_comp_d a
  d_mul p q a ha b _ := by
    rcases ha with rfl | ⟨i, rfl, ha⟩
    · simp
    rw [D.d_mul b ha]
    rcases Nat.even_or_odd i with h | h
    · simp only [h.neg_one_pow, Int.negOnePow_even _ ((Int.even_coe_nat _).mpr h), one_smul]
    · simp only [h.neg_one_pow, Int.negOnePow_odd _ ((Int.odd_coe_nat _).mpr h), neg_smul,
        one_smul, Units.neg_smul]

/-- A tuple `(c, u, v, t)` stands for `c + u e₁ + v e₂ + t e₁ e₂`. -/
abbrev Quad : Type := ℝ × ℝ × ℝ × ℝ

/-- The cochains of degree `p` of a Lie algebra of dimension two. -/
def lieCochains (p : ℤ) : Set Quad :=
  {x | (p ≠ 0 → x.1 = 0) ∧ (p ≠ 1 → x.2.1 = 0 ∧ x.2.2.1 = 0) ∧ (p ≠ 2 → x.2.2.2 = 0)}

/-- The exterior product. -/
def wedge (x y : Quad) : Quad :=
  (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2.1 + x.2.2.1 * y.1,
    x.1 * y.2.2.2 + x.2.2.2 * y.1 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1)

/-- The Chevalley–Eilenberg differential of the non-abelian algebra: `d e₂ = e₁ e₂`. -/
def lieDifferential (x : Quad) : Quad := (0, 0, 0, x.2.2.1)

theorem lieCochains_cases {p : ℤ} {a : Quad} (h : a ∈ lieCochains p) :
    (p = 0 ∧ a = (a.1, 0, 0, 0)) ∨ (p = 1 ∧ a = (0, a.2.1, a.2.2.1, 0)) ∨
      (p = 2 ∧ a = (0, 0, 0, a.2.2.2)) ∨ a = 0 := by
  by_cases h0 : p = 0
  · exact .inl ⟨h0, Prod.ext rfl (Prod.ext (h.2.1 (by omega)).1
      (Prod.ext (h.2.1 (by omega)).2 (h.2.2 (by omega))))⟩
  by_cases h1 : p = 1
  · exact .inr (.inl ⟨h1, Prod.ext (h.1 h0) (Prod.ext rfl (Prod.ext rfl (h.2.2 (by omega))))⟩)
  by_cases h2 : p = 2
  · exact .inr (.inr (.inl ⟨h2, Prod.ext (h.1 h0) (Prod.ext (h.2.1 h1).1
      (Prod.ext (h.2.1 h1).2 rfl))⟩))
  exact .inr (.inr (.inr (Prod.ext (h.1 h0) (Prod.ext (h.2.1 h1).1
    (Prod.ext (h.2.1 h1).2 (h.2.2 h2))))))

theorem negOnePow_smul_quad (k : ℤ) (a : Quad) :
    k.negOnePow • a = (if Even k then a else -a) := by
  by_cases h : Even k
  · simp [Int.negOnePow_even k h, h]
  · simp [Int.negOnePow_odd k (Int.not_even_iff_odd.mp h), h]

/-- The cochains of the non-abelian Lie algebra of dimension two form a commutative dg algebra. -/
theorem isCommDGAlgebraOn_lieCochains :
    IsCommDGAlgebraOn ℝ lieCochains ((1, 0, 0, 0) : Quad) wedge lieDifferential where
  zero_mem p := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  add_mem p a ha b hb :=
    ⟨fun h => by simp [ha.1 h, hb.1 h],
      fun h => by simp [(ha.2.1 h).1, (ha.2.1 h).2, (hb.2.1 h).1, (hb.2.1 h).2],
      fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  smul_mem p c a ha :=
    ⟨fun h => by simp [ha.1 h], fun h => by simp [(ha.2.1 h).1, (ha.2.1 h).2],
      fun h => by simp [ha.2.2 h]⟩
  one_mem := by simp [lieCochains]
  mul_mem p q a ha b hb := by
    rcases lieCochains_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases lieCochains_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb]; simp [lieCochains, wedge])
  d_mem p a ha := by
    rcases lieCochains_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      (rw [ea]; simp [lieCochains, lieDifferential])
  add_mul p q a _ a' _ b _ := by ext <;> simp [wedge] <;> ring
  smul_mul p q c a _ b _ := by ext <;> simp [wedge] <;> ring
  one_mul p a _ := by ext <;> simp [wedge]
  mul_assoc p q r a _ b _ c _ := by ext <;> simp [wedge] <;> ring
  mul_comm p q a ha b hb := by
    rcases lieCochains_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases lieCochains_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_quad]; ext <;> simp [wedge] <;> ring)
  d_add p a _ b _ := by ext <;> simp [lieDifferential]
  d_smul p c a _ := by ext <;> simp [lieDifferential]
  d_d p a _ := by ext <;> simp [lieDifferential]
  d_mul p q a ha b hb := by
    rcases lieCochains_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
      rcases lieCochains_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
        (rw [ea, eb, negOnePow_smul_quad]; ext <;> simp [wedge, lieDifferential])

/-- Two odd elements anticommute with a product that is not zero, and `d e₂ = e₁ e₂`. -/
theorem lieCochains_values :
    wedge (0, 1, 0, 0) (0, 0, 1, 0) = (0, 0, 0, 1) ∧
      wedge (0, 0, 1, 0) (0, 1, 0, 0) = (0, 0, 0, -1) ∧
        lieDifferential (0, 0, 1, 0) = wedge (0, 1, 0, 0) (0, 0, 1, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [wedge, lieDifferential]

/-- The same space with two odd elements that commute, without differential, is no commutative dg
algebra: commutativity has the Koszul sign. -/
theorem not_isCommDGAlgebraOn_symmetric :
    ¬IsCommDGAlgebraOn ℝ lieCochains ((1, 0, 0, 0) : Quad)
      (fun x y => (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2.1 + x.2.2.1 * y.1,
        x.1 * y.2.2.2 + x.2.2.2 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1))
      (fun _ => 0) := by
  intro h
  have h1 := h.mul_comm 1 1 (0, 1, 0, 0) (by simp [lieCochains]) (0, 0, 1, 0)
    (by simp [lieCochains])
  norm_num [Int.negOnePow_one, Prod.ext_iff] at h1

/-- A commutative algebra is a commutative dg algebra in degree zero. -/
theorem isCommDGAlgebraOn_degreeZero (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    IsCommDGAlgebraOn K (fun p : ℤ => {a : A | p ≠ 0 → a = 0}) 1 (· * ·) (fun _ => 0) where
  zero_mem _ _ := rfl
  add_mem p a ha b hb h := by simp [ha h, hb h]
  smul_mem p c a ha h := by simp [ha h]
  one_mem h := absurd rfl h
  mul_mem p q a ha b hb h := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [hb (by simpa using h)]
    · simp [ha hp]
  d_mem _ _ _ _ := rfl
  add_mul p q a _ a' _ b _ := add_mul a a' b
  smul_mul p q c a _ b _ := smul_mul_assoc c a b
  one_mul p a _ := one_mul a
  mul_assoc p q r a _ b _ c _ := mul_assoc a b c
  mul_comm p q a ha b hb := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [mul_comm]
    · simp [ha hp]
  d_add _ _ _ _ _ := (add_zero 0).symm
  d_smul _ c _ _ := (smul_zero c).symm
  d_d _ _ _ := rfl
  d_mul p q a _ b _ := by simp

section Extensions

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- The product of `K ⊕ M` in which two elements of `M` have the product zero. -/
def squareZero (a b : K × M) : K × M := (a.1 * b.1, a.1 • b.2 + b.1 • a.2)

/-- With a module `M` in every degree, a map `δ` of `M` makes `K ⊕ M` a commutative dg algebra
exactly if it is linear with square zero. -/
theorem isCommDGAlgebraOn_everyDegree_iff (δ : M → M) :
    IsCommDGAlgebraOn K (fun p : ℤ => {v : K × M | p ≠ 0 → v.1 = 0}) (1, 0) squareZero
        (fun a => (0, δ a.2)) ↔
      IsLinearMap K δ ∧ ∀ x, δ (δ x) = 0 := by
  constructor
  · intro h
    refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun x => ?_⟩
    · exact congrArg Prod.snd (h.d_add 1 (0, x) (fun _ => rfl) (0, y) fun _ => rfl)
    · exact congrArg Prod.snd (h.d_smul 1 c (0, x) fun _ => rfl)
    · exact congrArg Prod.snd (h.d_d 1 (0, x) fun _ => rfl)
  · rintro ⟨hl, h2⟩
    have h0 : δ 0 = 0 := hl.map_zero
    exact
      { zero_mem := fun _ _ => rfl
        add_mem := fun p a ha b hb h => by simp [ha h, hb h]
        smul_mem := fun p c a ha h => by simp [ha h]
        one_mem := fun h => absurd rfl h
        mul_mem := fun p q a ha b hb h => by
          rcases eq_or_ne p 0 with rfl | hp
          · simp [squareZero, hb (by simpa using h)]
          · simp [squareZero, ha hp]
        d_mem := fun _ _ _ _ => rfl
        add_mul := fun p q a _ a' _ b _ => by
          ext1 <;> simp [squareZero, add_mul, add_smul]; abel
        smul_mul := fun p q c a _ b _ => by
          ext1 <;> simp [squareZero, mul_assoc, mul_smul, smul_comm b.1 c]
        one_mul := fun p a _ => by simp [squareZero]
        mul_assoc := fun p q r a _ b _ c _ => by
          ext1 <;> simp [squareZero, mul_assoc, mul_smul, smul_comm c.1]; abel
        mul_comm := fun p q a ha b hb => by
          rcases eq_or_ne p 0 with rfl | hp
          · simp [squareZero, mul_comm, add_comm]
          rcases eq_or_ne q 0 with rfl | hq
          · simp [squareZero, mul_comm, add_comm]
          · simp [squareZero, ha hp, hb hq]
        d_add := fun p a _ b _ => by simp [hl.map_add]
        d_smul := fun p c a _ => by simp [hl.map_smul]
        d_d := fun p a _ => by simp [h2]
        d_mul := fun p q a ha b _ => by
          rcases eq_or_ne p 0 with rfl | hp
          · ext1 <;> simp [squareZero, hl.map_add, hl.map_smul, add_comm]
          · ext1 <;> simp [squareZero, hl.map_smul, ha hp] }

/-- The pieces of `K ⊕ M` with `M` in degree `-1`. -/
def shiftedPiece (K M : Type*) [CommRing K] [AddCommGroup M] (p : ℤ) : Set (K × M) :=
  {v | (p ≠ 0 → v.1 = 0) ∧ (p ≠ -1 → v.2 = 0)}

omit [Module K M] in
theorem shiftedPiece_cases {p : ℤ} {a : K × M} (h : a ∈ shiftedPiece K M p) :
    (p = 0 ∧ a = (a.1, 0)) ∨ (p = -1 ∧ a = (0, a.2)) ∨ a = 0 := by
  by_cases h0 : p = 0
  · exact .inl ⟨h0, Prod.ext rfl (h.2 (by omega))⟩
  by_cases h1 : p = -1
  · exact .inr (.inl ⟨h1, Prod.ext (h.1 h0) rfl⟩)
  exact .inr (.inr (Prod.ext (h.1 h0) (h.2 h1)))

/-- With a module `M` in degree `-1`, a map `β` makes `K ⊕ M` a P₀ algebra exactly if it is a Lie
bracket on `M`: bilinear, antisymmetric and subject to the Jacobi identity. -/
theorem isP0AlgebraOn_lie_iff (β : M → M → M) :
    IsP0AlgebraOn K (shiftedPiece K M) (1, 0) squareZero (fun _ => 0)
        (fun a b => (0, β a.2 b.2)) ↔
      (∀ y, IsLinearMap K fun x => β x y) ∧ (∀ x y, β x y = -β y x) ∧
        ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z) := by
  have hm : ∀ x : M, ((0 : K), x) ∈ shiftedPiece K M (-1) :=
    fun x => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  constructor
  · intro h
    refine ⟨fun y => ⟨fun x x' => ?_, fun c x => ?_⟩, fun x y => ?_, fun x y z => ?_⟩
    · simpa using congrArg Prod.snd (h.add_br (-1) (-1) _ (hm x) _ (hm x') _ (hm y))
    · simpa using congrArg Prod.snd (h.smul_br (-1) (-1) c _ (hm x) _ (hm y))
    · simpa using congrArg Prod.snd (h.br_comm (-1) (-1) _ (hm x) _ (hm y))
    · simpa using congrArg Prod.snd (h.jacobi (-1) (-1) (-1) _ (hm x) _ (hm y) _ (hm z))
  · rintro ⟨hl, hc, hj⟩
    have h0 : ∀ y, β 0 y = 0 := fun y => (hl y).map_zero
    have h0' : ∀ y, β y 0 = 0 := fun y => by rw [hc, h0, neg_zero]
    have hs : ∀ (c : K) x y, β x (c • y) = c • β x y := fun c x y => by
      rw [hc, (hl x).map_smul c y, hc y x, smul_neg, neg_neg]
    exact
      { zero_mem := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
        add_mem := fun p a ha b hb =>
          ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
        smul_mem := fun p c a ha => ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩
        one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
        mul_mem := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [shiftedPiece, squareZero])
        d_mem := fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
        add_mul := fun p q a _ a' _ b _ => by
          ext1 <;> simp [squareZero, add_mul, add_smul]; abel
        smul_mul := fun p q c a _ b _ => by
          ext1 <;> simp [squareZero, mul_assoc, mul_smul, smul_comm b.1 c]
        one_mul := fun p a _ => by simp [squareZero]
        mul_assoc := fun p q r a _ b _ c _ => by
          ext1 <;> simp [squareZero, mul_assoc, mul_smul, smul_comm c.1]; abel
        mul_comm := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [squareZero, mul_comm])
        d_add := fun _ _ _ _ _ => (add_zero 0).symm
        d_smul := fun _ c _ _ => (smul_zero c).symm
        d_d := fun _ _ _ => rfl
        d_mul := fun p q a _ b _ => by ext1 <;> simp [squareZero]
        br_mem := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [shiftedPiece, h0, h0'])
        add_br := fun p q a _ a' _ b _ => by simp [(hl b.2).map_add]
        smul_br := fun p q c a _ b _ => by simp [(hl b.2).map_smul]
        br_comm := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [h0, h0', ← hc])
        br_mul := fun p q r a ha b hb c hc' => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              rcases shiftedPiece_cases hc' with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
                (rw [ea, eb, ec]; simp [squareZero, h0, h0', hs])
        jacobi := fun p q r a ha b hb c hc' => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              rcases shiftedPiece_cases hc' with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
                (rw [ea, eb, ec]; simp [h0, h0', ← hj])
        d_br := fun p q a _ b _ => by ext1 <;> simp [h0, h0'] }

end Extensions

/-- The symmetrised product of matrices, in degree zero, is commutative with a unit but not
associative, so it gives no commutative dg algebra. -/
theorem not_isCommDGAlgebraOn_jordan :
    ¬IsCommDGAlgebraOn ℚ (fun p : ℤ => {A : Matrix (Fin 2) (Fin 2) ℚ | p ≠ 0 → A = 0}) 1
      (fun A B => (1 / 2 : ℚ) • (A * B + B * A)) (fun _ => 0) := by
  intro h
  have h1 := congrFun (congrFun (h.mul_assoc 0 0 0 !![0, 1; 0, 0] (by simp) !![0, 0; 1, 0]
    (by simp) !![1, 0; 0, 0] (by simp)) 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The element `c + u e₁ + v e₂ + t s` of a square-zero extension, with `e₁`, `e₂` of degree `-1`
and `s` of degree `-2`. -/
def conePiece (p : ℤ) : Set Quad :=
  {x | (p ≠ 0 → x.1 = 0) ∧ (p ≠ -1 → x.2.1 = 0 ∧ x.2.2.1 = 0) ∧ (p ≠ -2 → x.2.2.2 = 0)}

/-- The differential is a derivation of the bracket: if `s` has the bracket zero with everything,
then so must `d s`, but here `d s = e₁` and `[e₁, e₂] = e₂`. -/
theorem not_isP0AlgebraOn_central :
    ¬IsP0AlgebraOn ℝ conePiece ((1, 0, 0, 0) : Quad)
      (fun x y => (x.1 * y.1, x.1 * y.2.1 + y.1 * x.2.1, x.1 * y.2.2.1 + y.1 * x.2.2.1,
        x.1 * y.2.2.2 + y.1 * x.2.2.2))
      (fun x => (0, x.2.2.2, 0, 0)) (fun x y => (0, 0, x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1, 0)) := by
  intro h
  have h1 := h.d_br (-2) (-1) (0, 0, 0, 1) (by simp [conePiece]) (0, 0, 1, 0) (by simp [conePiece])
  norm_num [Prod.ext_iff] at h1

/-- The pieces of the Lie superalgebra `gl(1|1)` with the scalars added.  The tuple
`(c, a, n, e, b)` stands for `c + a ψ₊ + n N + e E + b ψ₋`, with `ψ₊` in degree `0`, `N` and `E` in
degree `-1` and `ψ₋` in degree `-2`. -/
def superPiece (p : ℤ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {x | (p ≠ 0 → x.1 = 0 ∧ x.2.1 = 0) ∧ (p ≠ -1 → x.2.2.1 = 0 ∧ x.2.2.2.1 = 0) ∧
    (p ≠ -2 → x.2.2.2.2 = 0)}

/-- The bracket `[N, ψ₊] = ψ₊`, `[N, ψ₋] = -ψ₋`, `[ψ₊, ψ₋] = [ψ₋, ψ₊] = E`. -/
def superBracket (x y : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (0, x.2.2.1 * y.2.1 - x.2.1 * y.2.2.1, 0, x.2.1 * y.2.2.2.2 + x.2.2.2.2 * y.2.1,
    x.2.2.2.2 * y.2.2.1 - x.2.2.1 * y.2.2.2.2)

theorem superPiece_cases {p : ℤ} {x : ℝ × ℝ × ℝ × ℝ × ℝ} (h : x ∈ superPiece p) :
    (Even p ∧ ¬ Odd p ∧ x = (x.1, x.2.1, 0, 0, x.2.2.2.2)) ∨
      (Odd p ∧ ¬ Even p ∧ x = (0, 0, x.2.2.1, x.2.2.2.1, 0)) := by
  obtain ⟨c, a, n, e, b⟩ := x
  obtain ⟨h0, h1, h2⟩ := h
  by_cases hp : Even p
  · have := h1 (by rintro rfl; exact absurd hp (by decide))
    simp_all
  · have := h0 (by rintro rfl; exact hp (by decide))
    have := h2 (by rintro rfl; exact hp (by decide))
    simp_all

theorem negOnePow_smul_super (k : ℤ) (a : ℝ × ℝ × ℝ × ℝ × ℝ) :
    k.negOnePow • a = (if Even k then a else -a) := by
  by_cases h : Even k
  · simp [Int.negOnePow_even k h, h]
  · simp [Int.negOnePow_odd k (Int.not_even_iff_odd.mp h), h]

/-- The signs of the Jacobi identity and of the differential: the Lie superalgebra `gl(1|1)`, with
the scalars added and with the differential `[ψ₊, ·]`, is a P₀ algebra. -/
theorem isP0AlgebraOn_super :
    IsP0AlgebraOn ℝ superPiece (1, 0) squareZero (superBracket (0, 1, 0)) superBracket where
  zero_mem p := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  add_mem p a ha b hb :=
    ⟨fun h => by simp [(ha.1 h).1, (ha.1 h).2, (hb.1 h).1, (hb.1 h).2],
      fun h => by simp [(ha.2.1 h).1, (ha.2.1 h).2, (hb.2.1 h).1, (hb.2.1 h).2],
      fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  smul_mem p c a ha :=
    ⟨fun h => by simp [(ha.1 h).1, (ha.1 h).2], fun h => by simp [(ha.2.1 h).1, (ha.2.1 h).2],
      fun h => by simp [ha.2.2 h]⟩
  one_mem := by simp [superPiece]
  mul_mem p q a ha b hb := by
    simp [superPiece, squareZero] at ha hb ⊢
    grind
  d_mem p a ha := by
    simp [superPiece, superBracket] at ha ⊢
    grind
  add_mul p q a _ a' _ b _ := by ext <;> simp [squareZero] <;> ring
  smul_mul p q c a _ b _ := by ext <;> simp [squareZero] <;> ring
  one_mul p a _ := by ext <;> simp [squareZero]
  mul_assoc p q r a _ b _ c _ := by ext <;> simp [squareZero] <;> ring
  mul_comm p q a ha b hb := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      rcases superPiece_cases hb with ⟨hq, hq', eb⟩ | ⟨hq, hq', eb⟩ <;>
        (rw [ea, eb, negOnePow_smul_super]
         ext <;> simp [squareZero, Int.even_mul, hp, hp', hq, hq'] <;> ring)
  d_add p a _ b _ := by ext <;> simp [superBracket]; ring
  d_smul p c a _ := by ext <;> simp [superBracket]
  d_d p a _ := by ext <;> simp [superBracket]
  d_mul p q a ha b _ := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      (rw [ea, negOnePow_smul_super]; ext <;> simp [squareZero, superBracket, hp, hp'] <;> ring)
  br_mem p q a ha b hb := by
    simp [superPiece, superBracket] at ha hb ⊢
    grind
  add_br p q a _ a' _ b _ := by ext <;> simp [superBracket] <;> ring
  smul_br p q c a _ b _ := by ext <;> simp [superBracket] <;> ring
  br_comm p q a ha b hb := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      rcases superPiece_cases hb with ⟨hq, hq', eb⟩ | ⟨hq, hq', eb⟩ <;>
        (rw [ea, eb, negOnePow_smul_super]
         ext <;> simp [superBracket, Int.even_mul, hp, hp', hq, hq'] <;> ring)
  br_mul p q r a ha b hb c _ := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      rcases superPiece_cases hb with ⟨hq, hq', eb⟩ | ⟨hq, hq', eb⟩ <;>
        (rw [ea, eb, negOnePow_smul_super]
         ext <;> simp [squareZero, superBracket, Int.even_mul, hp, hp', hq, hq'] <;> ring)
  jacobi p q r a ha b hb c _ := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      rcases superPiece_cases hb with ⟨hq, hq', eb⟩ | ⟨hq, hq', eb⟩ <;>
        (rw [ea, eb, negOnePow_smul_super]
         ext <;> simp [superBracket, Int.even_mul, hp, hp', hq, hq'] <;> ring)
  d_br p q a ha b _ := by
    rcases superPiece_cases ha with ⟨hp, hp', ea⟩ | ⟨hp, hp', ea⟩ <;>
      (rw [ea, negOnePow_smul_super]
       ext <;> simp [superBracket, hp, hp'])

/-- Only the values on the pieces count: a bracket that agrees with that of a P₀ algebra on all
homogeneous elements gives a P₀ algebra, whatever it does with their sums. -/
theorem isP0AlgebraOn_congr {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {S : ℤ → Set V}
    {one : V} {mul : V → V → V} {d : V → V} {br br' : V → V → V}
    (h : IsP0AlgebraOn R S one mul d br)
    (e : ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q, br' a b = br a b) : IsP0AlgebraOn R S one mul d br' where
  toIsCommDGAlgebraOn := h.toIsCommDGAlgebraOn
  br_mem p q a ha b hb := e p q a ha b hb ▸ h.br_mem p q a ha b hb
  add_br p q a ha a' ha' b hb := by
    rw [e p q _ (h.add_mem p a ha a' ha') b hb, e p q a ha b hb, e p q a' ha' b hb]
    exact h.add_br p q a ha a' ha' b hb
  smul_br p q c a ha b hb := by
    rw [e p q _ (h.smul_mem p c a ha) b hb, e p q a ha b hb]
    exact h.smul_br p q c a ha b hb
  br_comm p q a ha b hb := by
    rw [e p q a ha b hb, e q p b hb a ha]
    exact h.br_comm p q a ha b hb
  br_mul p q r a ha b hb c hc := by
    rw [e p _ a ha _ (h.mul_mem q r b hb c hc), e p q a ha b hb, e p r a ha c hc]
    exact h.br_mul p q r a ha b hb c hc
  jacobi p q r a ha b hb c hc := by
    rw [e q r b hb c hc, e p _ a ha _ (h.br_mem q r b hb c hc), e p q a ha b hb,
      e _ r _ (h.br_mem p q a ha b hb) c hc, e p r a ha c hc,
      e q _ b hb _ (h.br_mem p r a ha c hc)]
    exact h.jacobi p q r a ha b hb c hc
  d_br p q a ha b hb := by
    rw [e p q a ha b hb, e _ q _ (h.d_mem p a ha) b hb, e p _ a ha _ (h.d_mem q b hb)]
    exact h.d_br p q a ha b hb

/-- A commutative algebra in degree zero alone has no bracket but zero. -/
theorem br_eq_zero_of_degreeZero {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    {S : ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V} {br : V → V → V}
    (h : IsP0AlgebraOn R S one mul d br) (h1 : S 1 = {0}) {a b : V} (ha : a ∈ S 0)
    (hb : b ∈ S 0) : br a b = 0 := by
  have h2 := h.br_mem 0 0 a ha b hb
  rwa [zero_add, zero_add, h1] at h2

section Properties

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {S : ℤ → Set V}
  {one : V} {mul : V → V → V} {d : V → V} {p q : ℤ} {a b b' : V}

/-- The unit is a right unit. -/
theorem mul_one_of (h : IsCommDGAlgebraOn R S one mul d) (ha : a ∈ S p) : mul a one = a := by
  rw [h.mul_comm p 0 a ha one h.one_mem, h.one_mul p a ha]
  simp

/-- The differential of the unit vanishes. -/
theorem d_one_of (h : IsCommDGAlgebraOn R S one mul d) : d one = 0 := by
  have h1 := h.d_mul 0 0 one h.one_mem one h.one_mem
  rw [h.one_mul 0 one h.one_mem, mul_one_of h (h.d_mem 0 one h.one_mem),
    h.one_mul _ _ (h.d_mem 0 one h.one_mem), Int.negOnePow_zero, one_smul] at h1
  exact add_eq_left.mp h1.symm

/-- The product is linear in the second factor. -/
theorem mul_add_smul_of (h : IsCommDGAlgebraOn R S one mul d) (c : R) (ha : a ∈ S p)
    (hb : b ∈ S q) (hb' : b' ∈ S q) :
    mul a (b + c • b') = mul a b + c • mul a b' := by
  have hs := h.smul_mem q c b' hb'
  rw [h.mul_comm p q a ha _ (h.add_mem q b hb _ hs), h.add_mul q p b hb _ hs a ha,
    h.smul_mul q p c b' hb' a ha, h.mul_comm p q a ha b hb, h.mul_comm p q a ha b' hb', smul_add,
    smul_comm]

/-- An element of odd degree squares to zero where two is not a zero divisor. -/
theorem mul_self_of_odd [IsAddTorsionFree V] (h : IsCommDGAlgebraOn R S one mul d) (hp : Odd p)
    (ha : a ∈ S p) : mul a a = 0 := by
  have h1 := h.mul_comm p p a ha a ha
  rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul] at h1
  exact self_eq_neg.mp h1

/-- The product of a boundary and a cocycle is a boundary. -/
theorem mul_boundary_of (h : IsCommDGAlgebraOn R S one mul d) (ha : a ∈ S p) (hb : b ∈ S q)
    (hdb : d b = 0) : mul (d a) b = d (mul a b) := by
  have h0 : mul a (0 : V) = 0 := by
    have h1 := mul_add_smul_of h (-1 : R) ha hb hb
    simpa using h1
  rw [h.d_mul p q a ha b hb, hdb, h0, smul_zero, add_zero]

end Properties

end

end P0AlgebraTests
