import Canon.Export.CGP.TwistPower
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# Tests for powers of the full twist

The power zero is the straight row, the powers one and minus one are the twist and its inverse,
and in every braided category with a twist one more power is one more twist.
-/

namespace Export.TwistPowerTest

universe v u

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : FreeMonoidalCategory (C × Bool))

/-- No twist is the straight row. -/
theorem twistPower_zero : twistPower A 0 = RibbonDiagramB.id A :=
  rfl

/-- One twist is a twist above the straight row, and minus one the inverse twist. -/
theorem twistPower_one :
    twistPower A 1 = (RibbonDiagramB.id A).comp (RibbonDiagramB.twist A) ∧
      twistPower A (-1) = (RibbonDiagramB.id A).comp (RibbonDiagramB.twistInv A) :=
  ⟨rfl, rfl⟩

/-- One more power is one more twist, for every integer. -/
theorem eval_twistPower_succ [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (n : ℤ) :
    RibbonDiagramB.eval θ (twistPower A (n + 1)) =
      RibbonDiagramB.eval θ (twistPower A n) ≫ θ.hom.app (RibbonDiagramB.obj A) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have h : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    simp only [twistPower, h, Int.natCast_nonneg, if_true, Int.natAbs_natCast]
    rw [Function.iterate_succ_apply' _ k]
    rfl
  · rcases k with _ | k
    · simp [twistPower]
    · rcases k with _ | k
      · simp [twistPower]
      · have h : -((k + 1 + 1 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        have hk : ∀ j : ℕ, ¬ (0 ≤ -((j + 1 : ℕ) : ℤ)) := fun j => by omega
        simp only [twistPower, h, hk, if_false, Int.natAbs_neg, Int.natAbs_natCast]
        rw [Function.iterate_succ_apply' _ (k + 1)]
        simp

/-- The inverse powers cancel the powers: a twist after an inverse twist changes nothing. -/
theorem eval_twistPower_neg_one_twist [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    RibbonDiagramB.eval θ (twistPower A (-1)) ≫ θ.hom.app (RibbonDiagramB.obj A) =
      𝟙 (RibbonDiagramB.obj A) := by
  simp [twistPower]

end Export.TwistPowerTest
