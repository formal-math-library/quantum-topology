import Canon.AlgebraicTopology.TQFT.TangleHypothesis.FreeStable
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic

universe u

namespace AlgebraicTopology.TQFT.TangleHypothesis.FreeStable.Sanity

/-- `ℕ × ℕ`, written multiplicatively, star = swap. -/
abbrev NN := Multiplicative (ℕ × ℕ)

local instance : StarMul NN where
  star a := Multiplicative.ofAdd (Multiplicative.toAdd a).swap
  star_involutive a := by simp
  star_mul a b := by
    apply Multiplicative.toAdd.injective
    change (Multiplicative.toAdd (a * b)).swap =
      (Multiplicative.toAdd b).swap + (Multiplicative.toAdd a).swap
    ext <;> simp [add_comm]

def gen : NN := Multiplicative.ofAdd (1, 0)

lemma star_gen : star gen = Multiplicative.ofAdd ((0, 1) : ℕ × ℕ) := rfl

lemma decomp (a : NN) :
    a = gen ^ (Multiplicative.toAdd a).1 * (star gen) ^ (Multiplicative.toAdd a).2 := by
  rw [star_gen]
  apply Multiplicative.toAdd.injective
  ext <;> simp [gen]

/-- The map `(a, b) ↦ y^a (y*)^b`. -/
def lift {N : Type u} [CommMonoid N] [StarMul N] (y : N) : NN →⋆* N where
  toFun a := y ^ (Multiplicative.toAdd a).1 * (star y) ^ (Multiplicative.toAdd a).2
  map_one' := by simp
  map_mul' a b := by
    show y ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).1 *
        (star y) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).2 =
      (y ^ (Multiplicative.toAdd a).1 * (star y) ^ (Multiplicative.toAdd a).2) *
        (y ^ (Multiplicative.toAdd b).1 * (star y) ^ (Multiplicative.toAdd b).2)
    rw [Prod.fst_add, Prod.snd_add, pow_add, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  map_star' a := by
    change y ^ (Multiplicative.toAdd a).2 * (star y) ^ (Multiplicative.toAdd a).1 = _
    rw [star_mul, star_pow, star_pow, star_star, mul_comm]

/-- `ℤ`, multiplicatively, with inversion (negation) as star. -/
def intStar : StarMul (Multiplicative ℤ) where
  star a := a⁻¹
  star_involutive := inv_inv
  star_mul a b := by rw [mul_inv_rev]

/-- `ℕ³`, multiplicatively, first two coordinates swapped. -/
def nnnStar : StarMul (Multiplicative (ℕ × ℕ × ℕ)) where
  star a := Multiplicative.ofAdd
    ((Multiplicative.toAdd a).2.1, (Multiplicative.toAdd a).1, (Multiplicative.toAdd a).2.2)
  star_involutive a := rfl
  star_mul a b := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [add_comm]

attribute [local instance] nnnStar in
/-- `(a, b, c) ↦ (a + t c, b + t c)`: for `t = 0, 1` two maps agreeing on `x`. -/
def nnnMap (t : ℕ) : Multiplicative (ℕ × ℕ × ℕ) →⋆* NN where
  toFun a := Multiplicative.ofAdd ((Multiplicative.toAdd a).1 + t * (Multiplicative.toAdd a).2.2,
    (Multiplicative.toAdd a).2.1 + t * (Multiplicative.toAdd a).2.2)
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    change (_, _) = (_, _)
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    constructor <;> ring
  map_star' a := rfl

/-- `ℕ × ℕ`, swap, `x = (1,0)` satisfies (1). -/
theorem T1 : StarMul.IsFreeStableOnObject.{0} gen := by
  refine fun N _ _ y => ⟨lift y, by simp [lift, gen], ?_⟩
  intro f hf
  ext a
  conv_lhs => rw [decomp a]
  rw [map_mul, map_pow, map_pow, map_star, hf]
  rfl

/-- Every element of the object is `x^a (x*)^b`. -/
theorem T2 (a : NN) : ∃ m n : ℕ, a = gen ^ m * (star gen) ^ n := ⟨_, _, decomp a⟩

/-- `ℕ` with the trivial involution, `x = 1` (additively): fails. -/
theorem T3 :
    ¬ @StarMul.IsFreeStableOnObject (Multiplicative ℕ) _ (starMulOfComm)
      (Multiplicative.ofAdd 1) := by
  let _ : StarMul (Multiplicative ℕ) := starMulOfComm
  intro h
  obtain ⟨f, hf, -⟩ := h NN gen
  have h1 : f (star (Multiplicative.ofAdd 1)) = star gen := by rw [map_star, hf]
  have h2 : star (Multiplicative.ofAdd (1 : ℕ)) = Multiplicative.ofAdd 1 := rfl
  rw [h2, hf, star_gen] at h1
  exact absurd (congrArg (fun a => (Multiplicative.toAdd a).1) h1) (by simp [gen])

/-- `ℤ` with negation as star, `x = 1`: fails. -/
theorem T4 :
    ¬ @StarMul.IsFreeStableOnObject (Multiplicative ℤ) _ intStar (Multiplicative.ofAdd 1) := by
  letI : StarMul (Multiplicative ℤ) := intStar
  intro h
  obtain ⟨f, hf, -⟩ := h NN gen
  have h1 := map_mul f (Multiplicative.ofAdd 1) (star (Multiplicative.ofAdd (1 : ℤ)))
  rw [map_star, hf] at h1
  have : Multiplicative.ofAdd (1 : ℤ) * star (Multiplicative.ofAdd 1) = 1 := mul_inv_cancel _
  rw [this, map_one, star_gen] at h1
  exact absurd (congrArg (fun a => (Multiplicative.toAdd a).1) h1) (by simp [gen])

/-- `ℕ³`, first two coordinates swapped, third fixed, `x = (1,0,0)`: fails. -/
theorem T5 :
    ¬ @StarMul.IsFreeStableOnObject (Multiplicative (ℕ × ℕ × ℕ)) _ nnnStar
      (Multiplicative.ofAdd (1, 0, 0)) := by
  letI : StarMul (Multiplicative (ℕ × ℕ × ℕ)) := nnnStar
  intro h
  obtain ⟨f, -, hu⟩ := h NN gen
  have h0 := hu (nnnMap 0) (by simp [nnnMap, gen])
  have h1 := hu (nnnMap 1) (by simp [nnnMap, gen])
  have := congrArg (fun g : Multiplicative (ℕ × ℕ × ℕ) →⋆* NN =>
    (Multiplicative.toAdd (g (Multiplicative.ofAdd (0, 0, 1)))).1) (h0.trans h1.symm)
  simp [nnnMap] at this

/-- The one-element monoid: fails. -/
theorem T6 : ¬ @StarMul.IsFreeStableOnObject PUnit.{1} _ starMulOfComm 1 := by
  letI : StarMul PUnit.{1} := starMulOfComm
  intro h
  obtain ⟨f, hf, -⟩ := h NN gen
  rw [map_one] at hf
  exact absurd (congrArg (fun a => (Multiplicative.toAdd a).1) hf) (by simp [gen])

end AlgebraicTopology.TQFT.TangleHypothesis.FreeStable.Sanity
