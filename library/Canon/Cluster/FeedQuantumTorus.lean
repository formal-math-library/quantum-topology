import Canon.Cluster.Feed
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Group

/-!
# The quantum torus algebra of a feed

Fock and Goncharov attach to a feed `i = (I, ε, d)` a quantum torus algebra: the ring with
invertible generators `X k`, for `k` in `I`, and an invertible central `q`, in which
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for the rational skew-symmetric matrix
`ε̂ k l = ε k l / d l`. The exponents lie in `D⁻¹ ℤ` for the least common multiple `D` of the
`d k`, so a central root `q ^ (1 / D)` is adjoined. The algebra carries the involution `*`
that reverses products, fixes every `X k` and inverts `q ^ (1 / D)`.

## Main definitions

* `Cluster.Feed.QuantumTorus i`: the quantum torus algebra of the feed `i` with its involution:
  the pair of a ring, presented by generators and relations, and a ring homomorphism from it to
  its opposite ring.
* `Cluster.Feed.QuantumTorus.Carrier i`: the underlying ring.
* `Cluster.Feed.QuantumTorus.X i k`, `Cluster.Feed.QuantumTorus.qRoot i`: its generators `X k`
  and `q ^ (1 / D)`, as units.
* `Cluster.Feed.QuantumTorus.lift i u t ht hu`: the ring homomorphism out of the quantum torus
  algebra given by units `u k` and `t` that satisfy the defining relations.
* `Cluster.Feed.QuantumTorus.starHom i`: the involution `*`, as a ring homomorphism to the
  opposite ring.
-/

noncomputable section

namespace Cluster.Feed

open FreeAlgebra MulOpposite

variable {I : Type*}

namespace QuantumTorus

/-- The letter of the generator `g` in the free ring on the generators and their inverses:
`some k` is the generator `X k` and `none` is the generator `q ^ (1 / D)`. -/
def letter (g : Option I) : FreeAlgebra ℤ (Option I ⊕ Option I) :=
  ι ℤ (Sum.inl g)

/-- The letter of the inverse of the generator `g`. -/
def letterInv (g : Option I) : FreeAlgebra ℤ (Option I ⊕ Option I) :=
  ι ℤ (Sum.inr g)

/-- The word `q ^ (r / D)`, the `r`-th power of `q ^ (1 / D)` for an integer `r`: the `r`-th
power of the letter of `q ^ (1 / D)` if `0 ≤ r`, and the `(-r)`-th power of the letter of its
inverse `q ^ (-1 / D)` if `r ≤ 0`. -/
def qPow (r : ℤ) : FreeAlgebra ℤ (Option I ⊕ Option I) :=
  letter none ^ r.toNat * letterInv none ^ (-r).toNat

/-- A ring homomorphism from the free ring that sends the letters of `q ^ (1 / D)` and of its
inverse to a unit `t` and to `t⁻¹` sends the word `q ^ (r / D)` to `t ^ r`. -/
theorem map_qPow {B : Type*} [Ring B] (φ : FreeAlgebra ℤ (Option I ⊕ Option I) →+* B) (t : Bˣ)
    (h : φ (letter none) = t) (h' : φ (letterInv none) = ↑t⁻¹) (r : ℤ) :
    φ (qPow r) = ↑(t ^ r) := by
  have hr : t ^ r = t ^ r.toNat * t⁻¹ ^ (-r).toNat := by
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg,
      Int.toNat_sub_toNat_neg]
  rw [qPow, map_mul, map_pow, map_pow, h, h', hr, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

/-- In a group, if `t` commutes with `x` and `y` and `t ^ a * x * y = t ^ b * y * x`, then
`y * (x * t⁻¹ ^ a) = x * (y * t⁻¹ ^ b)`: the relation read in the opposite group, with `t⁻¹` in
place of `t`. -/
theorem mul_mul_inv_zpow_of_commute {G : Type*} [Group G] {t x y : G} (hx : Commute t x)
    (hy : Commute t y) {a b : ℤ} (h : t ^ a * x * y = t ^ b * y * x) :
    y * (x * t⁻¹ ^ a) = x * (y * t⁻¹ ^ b) := by
  have e1 : y * (x * t⁻¹ ^ a) = t⁻¹ ^ a * (y * x) := by
    rw [← mul_assoc]
    exact ((hy.inv_left.mul_right hx.inv_left).zpow_left a).eq.symm
  have e2 : x * (y * t⁻¹ ^ b) = t⁻¹ ^ b * (x * y) := by
    rw [← mul_assoc]
    exact ((hx.inv_left.mul_right hy.inv_left).zpow_left b).eq.symm
  have h1 : t⁻¹ ^ a * (y * x) = t⁻¹ ^ a * t⁻¹ ^ b * (t ^ b * y * x) := by group
  have h2 : t⁻¹ ^ b * (x * y) = t⁻¹ ^ a * t⁻¹ ^ b * (t ^ a * x * y) := by group
  rw [e1, e2, h1, h2, h]

end QuantumTorus

variable [Finite I]

namespace QuantumTorus

/-- The least common multiple `D` of the integers `d k` of a feed; it is `1` if `I` is
empty. -/
def lcmD (i : Feed I) : ℕ :=
  (Set.finite_range i.d).toFinset.lcm id

/-- The integer `D * ε̂ k l` of a feed, where `ε̂ k l = ε k l / d l` and `D` is the least common
multiple of the `d k`: the product of `ε k l` and the quotient `D / d l`. -/
def scaledSkew (i : Feed I) (k l : I) : ℤ :=
  i.ε k l * (lcmD i / i.d l : ℕ)

/-- The defining relations of the quantum torus algebra of a feed, on the free ring: every
generator is inverse to its inverse letter on both sides; `q ^ (1 / D)` commutes with every
letter; and `q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for all `k` and `l`. -/
def Rel (i : Feed I) (x y : FreeAlgebra ℤ (Option I ⊕ Option I)) : Prop :=
  (∃ g : Option I, (x = letter g * letterInv g ∨ x = letterInv g * letter g) ∧ y = 1) ∨
    (∃ s : Option I ⊕ Option I, x = letter none * ι ℤ s ∧ y = ι ℤ s * letter none) ∨
      ∃ k l : I, x = qPow (-scaledSkew i k l) * letter (some k) * letter (some l) ∧
        y = qPow (-scaledSkew i l k) * letter (some l) * letter (some k)

/-- The underlying ring of the quantum torus algebra `T_q^i` of the feed `i = (I, ε, d)`: the
associative `ℤ`-algebra with generators `X k` and `(X k)⁻¹` for `k` in `I`, together with
`q ^ (1 / D)` and `q ^ (-1 / D)`, where `D` is the least common multiple of the `d k`. Its
relations say that `X k` and `(X k)⁻¹`, and `q ^ (1 / D)` and `q ^ (-1 / D)`, are inverse to
each other, that `q ^ (1 / D)` commutes with every generator, and that
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for all `k` and `l` in `I`, where
`ε̂ k l = ε k l / d l` and `q ^ (r / D)` is the `r`-th power of `q ^ (1 / D)`, so that
`q ^ (-ε̂ k l)` is its power of exponent `-(D * ε̂ k l) = -(ε k l * (D / d l))`. It is a ring,
so a `ℤ`-algebra: the quotient of the free ring on letters `Sum.inl g` and `Sum.inr g`, for the
generator `g` (`some k` is `X k`, `none` is `q ^ (1 / D)`) and its inverse, and a negative power
of `q ^ (1 / D)` is written as a power of the letter of `q ^ (-1 / D)`. -/
def Carrier (i : Feed I) : Type _ :=
  RingQuot (Rel i)

/-- The ring structure of the quantum torus algebra: that of the quotient of the free ring. -/
instance instRing (i : Feed I) : Ring (Carrier i) :=
  RingQuot.instRing _

/-- The class in the quantum torus algebra of an element of the free ring. -/
def mk (i : Feed I) : FreeAlgebra ℤ (Option I ⊕ Option I) →+* Carrier i :=
  RingQuot.mkRingHom (Rel i)

/-- The generator `g` of the quantum torus algebra, a unit: the class of its letter, with the
class of the inverse letter as its inverse. -/
def gen (i : Feed I) (g : Option I) : (Carrier i)ˣ where
  val := mk i (letter g)
  inv := mk i (letterInv g)
  val_inv := by
    rw [← map_mul, ← map_one (mk i)]
    exact RingQuot.mkRingHom_rel (Or.inl ⟨g, Or.inl rfl, rfl⟩)
  inv_val := by
    rw [← map_mul, ← map_one (mk i)]
    exact RingQuot.mkRingHom_rel (Or.inl ⟨g, Or.inr rfl, rfl⟩)

/-- The generator `X k` of the quantum torus algebra of a feed, for `k` in `I`, as a unit: its
inverse is the generator `(X k)⁻¹`. -/
def X (i : Feed I) (k : I) : (Carrier i)ˣ :=
  gen i (some k)

/-- The generator `q ^ (1 / D)` of the quantum torus algebra of a feed, as a unit: its inverse
is the generator `q ^ (-1 / D)`, and `q ^ (r / D)` is its `r`-th power, so that `q` itself is
its `D`-th power, for the least common multiple `D` of the `d k`. -/
def qRoot (i : Feed I) : (Carrier i)ˣ :=
  gen i none

/-- In the quantum torus algebra, `q ^ (1 / D)` commutes with every `X k`. -/
theorem qRoot_commute_X (i : Feed I) (k : I) : Commute (qRoot i) (X i k) :=
  Units.ext <| (map_mul (mk i) _ _).symm.trans <|
    (RingQuot.mkRingHom_rel (r := Rel i) (Or.inr (Or.inl ⟨Sum.inl (some k), rfl, rfl⟩))).trans
      (map_mul (mk i) _ _)

/-- The commutation rule of the quantum torus algebra:
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`. -/
theorem qRoot_zpow_mul_X_mul_X (i : Feed I) (k l : I) :
    qRoot i ^ (-scaledSkew i k l) * X i k * X i l =
      qRoot i ^ (-scaledSkew i l k) * X i l * X i k := by
  refine Units.ext ?_
  have h := RingQuot.mkRingHom_rel (r := Rel i) (Or.inr (Or.inr ⟨k, l, rfl, rfl⟩))
  change mk i _ = mk i _ at h
  rw [map_mul, map_mul, map_mul, map_mul, map_qPow (mk i) (gen i none) rfl rfl,
    map_qPow (mk i) (gen i none) rfl rfl] at h
  exact h

/-- The ring homomorphism from the quantum torus algebra of a feed to a ring `B` that sends
every `X k` to `u k` and `q ^ (1 / D)` to `t`, for units `u k` and `t` of `B` satisfying the
relations: `t` commutes with every `u k` and
`t ^ (-(D * ε̂ k l)) * u k * u l = t ^ (-(D * ε̂ l k)) * u l * u k` for all `k` and `l`. -/
def lift (i : Feed I) {B : Type*} [Ring B] (u : I → Bˣ) (t : Bˣ) (ht : ∀ k, Commute t (u k))
    (hu : ∀ k l, t ^ (-scaledSkew i k l) * u k * u l = t ^ (-scaledSkew i l k) * u l * u k) :
    Carrier i →+* B :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ (Sum.elim (fun g : Option I => ((g.elim t u : Bˣ) : B))
    fun g : Option I => (((g.elim t u)⁻¹ : Bˣ) : B)) : FreeAlgebra ℤ (Option I ⊕ Option I) →+* B),
    by
      rintro x y (⟨g, rfl | rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨k, l, rfl, rfl⟩)
      · simp [letter, letterInv]
      · simp [letter, letterInv]
      · rcases s with (_ | k) | (_ | k)
        · rfl
        · simpa [letter] using congrArg Units.val (ht k).eq
        · simp [letter]
        · simpa [letter] using congrArg Units.val (ht k).inv_right.eq
      · have h := congrArg Units.val (hu k l)
        rw [map_mul, map_mul, map_mul, map_mul, map_qPow _ t (by simp [letter])
          (by simp [letterInv]), map_qPow _ t (by simp [letter]) (by simp [letterInv])]
        simpa [letter] using h⟩

/-- The involution `*` of the quantum torus algebra of the feed `i`: the ring anti-automorphism
of order two, so that `*(a * b) = (*b) * (*a)`, that fixes every `X k` and sends `q ^ (1 / D)`
to `q ^ (-1 / D)`, hence `q` to `q⁻¹`. It is given as the ring homomorphism from the algebra to
the opposite ring that sends every `X k` to `X k` and `q ^ (1 / D)` to its inverse. -/
def starHom (i : Feed I) : Carrier i →+* (Carrier i)ᵐᵒᵖ :=
  lift i (fun k => Units.opEquiv.symm (op (X i k))) (Units.opEquiv.symm (op (qRoot i)⁻¹))
    (fun k => ((qRoot_commute_X i k).inv_left.op).map Units.opEquiv.symm) fun k l => by
      rw [← map_zpow, ← map_mul, ← map_mul, ← map_zpow, ← map_mul, ← map_mul, ← op_zpow,
        ← op_mul, ← op_mul, ← op_zpow, ← op_mul, ← op_mul]
      exact congrArg (fun z => Units.opEquiv.symm (op z))
        (mul_mul_inv_zpow_of_commute (qRoot_commute_X i k) (qRoot_commute_X i l)
          (qRoot_zpow_mul_X_mul_X i k l))

end QuantumTorus

/-- The quantum torus algebra `T_q^i` of the feed `i = (I, ε, d)` with its involution `*`: the
pair of the algebra and the involution. The algebra, `QuantumTorus.Carrier i`, is the
associative `ℤ`-algebra with generators `X k` and `(X k)⁻¹` for `k` in `I`, together with
`q ^ (1 / D)` and `q ^ (-1 / D)`, for the least common multiple `D` of the `d k`, subject to the
relations that `X k` and `(X k)⁻¹`, and `q ^ (1 / D)` and `q ^ (-1 / D)`, are inverse to each
other, that `q ^ (1 / D)` commutes with every generator, and that
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for all `k` and `l`, where
`ε̂ k l = ε k l / d l`. The involution `*`, `QuantumTorus.starHom i`, is the ring
anti-automorphism of order two, so that `*(a * b) = (*b) * (*a)`, that fixes every `X k` and
sends `q ^ (1 / D)` to `q ^ (-1 / D)`, hence `q` to `q⁻¹`.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the algebra is a ring, the quotient of the free ring on letters for the generators and their inverses, as an object of `RingCat`; the involution is a ring homomorphism to the opposite ring, so `*a` is `((QuantumTorus i).2 a).unop`; that it is bijective and of order two is a property of it. -/
def QuantumTorus (i : Feed I) : (A : RingCat) × (A →+* Aᵐᵒᵖ) :=
  ⟨RingCat.of (QuantumTorus.Carrier i), QuantumTorus.starHom i⟩

end Cluster.Feed
