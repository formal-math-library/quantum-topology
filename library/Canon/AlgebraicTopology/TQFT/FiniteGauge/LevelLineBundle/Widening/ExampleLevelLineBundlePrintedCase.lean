import Canon.AlgebraicTopology.TQFT.FiniteGauge.LevelLineBundle

open CategoryTheory

universe u

namespace LevelLineBundleTrial

/-- The gluing phase of the circle line bundle of a level is the value of the coordinate cocycle
of `ℓ.conjugationLine`, the line bundle of the level over the groupoid of `Γ` acting on itself by
conjugation. -/
theorem loopTransgression_eq_conjugationLine {Γ : Type u} [Group Γ] (ℓ : ChernSimons.Level Γ)
    (x : Γ) (g₂ g₁ : ConjAct Γ) :
    Circle.toUnits (AddCircle.toCircle (DijkgraafWitten.loopTransgression ℓ.ω x
      (ConjAct.ofConjAct g₂) (ConjAct.ofConjAct g₁))) = ℓ.conjugationLine.b x g₂ g₁ :=
  rfl

/-- Composability in `ConjGroupoid Γ` (Freed–Quinn (3.10)): a morphism `⟨x, g⟩` ends at
`g x g⁻¹`. -/
theorem conjGroupoid_target {Γ : Type u} [Group Γ] {x y : ConjGroupoid Γ} (f : x ⟶ y) :
    y.back = ConjAct.ofConjAct f.val * x.back * (ConjAct.ofConjAct f.val)⁻¹ := by
  have h : (show ConjAct Γ from f.val) • x.back = y.back := f.2
  exact h.symm.trans (ConjAct.smul_def _ _)

/-- The composite in `ConjGroupoid Γ` (Freed–Quinn (3.10)): `⟨x, g₁⟩` followed by
`⟨g₁xg₁⁻¹, g₂⟩` is `⟨x, g₂g₁⟩`. -/
theorem conjGroupoid_comp {Γ : Type u} [Group Γ] {x y z : ConjGroupoid Γ} (f : x ⟶ y)
    (g : y ⟶ z) :
    ConjAct.ofConjAct (f ≫ g).val = ConjAct.ofConjAct g.val * ConjAct.ofConjAct f.val :=
  rfl

end LevelLineBundleTrial

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
