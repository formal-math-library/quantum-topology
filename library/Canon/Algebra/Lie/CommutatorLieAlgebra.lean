import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Ring.Commute

/-!
# The commutator Lie algebra of an associative algebra

An associative algebra `B` over a commutative ring `A`, with or without a unit, becomes a Lie
algebra over `A` under the bracket `⁅x, y⁆ = x * y - y * x`.  Mathlib's
`LieRing.ofAssociativeRing` and `LieAlgebra.ofAssociativeAlgebra` give this structure for
algebras with a unit; the declarations here need none.

An associative algebra without unit is given as in Mathlib: a `NonUnitalRing B` with a module
structure over `A` for which multiplication is `A`-bilinear (`IsScalarTower A B B` and
`SMulCommClass A B B`).
-/

/-- The commutator Lie ring of an associative ring `B`, with or without a unit: the additive
group of `B` with the bracket `⁅x, y⁆ = x * y - y * x`. -/
@[instance_reducible]
def commutatorLieRing (B : Type*) [NonUnitalRing B] : LieRing B where
  bracket x y := x * y - y * x
  add_lie x y z := by simp only [add_mul, mul_add]; abel
  lie_add x y z := by simp only [add_mul, mul_add]; abel
  lie_self x := by simp only [sub_self]
  leibniz_lie x y z := by simp only [mul_sub, sub_mul, mul_assoc]; abel

/-- The commutator Lie algebra `L(B)` of an associative algebra `B` over a commutative ring `A`,
where `B` need not have a unit: the `A`-module `B` with the bracket `⁅x, y⁆ = x * y - y * x`,
which is a Lie algebra over `A`.

See more: hazewinkel-formal-groups p.52
See more: cdm-vassiliev-book p.468 -/
@[instance_reducible]
def commutatorLieAlgebra (A B : Type*) [CommRing A] [NonUnitalRing B] [Module A B]
    [IsScalarTower A B B] [SMulCommClass A B B] : @LieAlgebra A B _ (commutatorLieRing B) :=
  @LieAlgebra.mk A B _ (commutatorLieRing B) _ fun t x y => by
    simp only [Bracket.bracket]
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
