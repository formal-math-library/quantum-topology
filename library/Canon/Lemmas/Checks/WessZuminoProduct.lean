/-
Products of elements of Wess–Zumino–Witten lines, and elements which are no products.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoLine

/-!
# Elements which are no products

The product of two elements of the lines of constant maps is one element of the line of their
product: its negative, which has the same norm, is not the product.

## Main results

* `Checks.WessZuminoProduct.IsProduct.not_neg`
* `Checks.WessZuminoProduct.exists_isProduct_not_isProduct_neg`
-/

open Bundle MulOpposite Manifold ChernSimons LieGroup FurtherNotions
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.WessZuminoProduct

open FurtherTheory FurtherTheory.WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : LieGroup.InvariantQuadraticForm I G} {W : BorderedField I G}

/-- The negative of the product of two elements which do not vanish is not their product. -/
theorem IsProduct.not_neg {γ₁ γ₂ γ : W.circles.carrier → G}
    {κ₁ : line P W.orientation W.incl γ₁} {κ₂ : line P W.orientation W.incl γ₂}
    {κ : line P W.orientation W.incl γ} (h : IsProduct P κ₁ κ₂ κ) {Γ₁ : Extension I W.IY W.incl γ₁}
    {Γ₂ : Extension I W.IY W.incl γ₂} (h₁ : κ₁.1 Γ₁ ≠ 0) (h₂ : κ₂.1 Γ₂ ≠ 0) :
    ¬ IsProduct P κ₁ κ₂ (-κ) := by
  intro h'
  obtain ⟨i⟩ := W.nonempty_index
  let Γ : Extension I W.IY W.incl γ := ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1,
    (congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2).trans h.1.symm⟩
  have e := h.2 Γ₁ Γ₂ Γ i.surface rfl
  have e' : -κ.1 Γ = _ := h'.2 Γ₁ Γ₂ Γ i.surface rfl
  have h0 : κ.1 Γ = 0 := by
    rw [← e] at e'
    exact neg_eq_self.1 e'
  rw [h0] at e
  exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero h₁ h₂) e.symm

/-- Elements of the lines of two constant maps have a product whose negative is no product of
them. -/
theorem exists_isProduct_not_isProduct_neg [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    [Fact (HasIntegralPeriods I (form P))] (a b : G) :
    ∃ (κ₁ : line P W.orientation W.incl fun _ => a) (κ₂ : line P W.orientation W.incl fun _ => b)
      (κ : line P W.orientation W.incl fun _ => a * b),
      IsProduct P κ₁ κ₂ κ ∧ ¬ IsProduct P κ₁ κ₂ (-κ) := by
  obtain ⟨i⟩ := W.nonempty_index
  obtain ⟨κ₁, h₁⟩ := exists_line_apply_eq_one P (W := W) ⟨fun _ => a, contMDiff_const, rfl⟩
  obtain ⟨κ₂, h₂⟩ := exists_line_apply_eq_one P (W := W) ⟨fun _ => b, contMDiff_const, rfl⟩
  obtain ⟨κ, h⟩ := exists_line_apply_eq_one P (W := W) ⟨fun _ => a * b, contMDiff_const, rfl⟩
  have hκ : IsProduct P κ₁ κ₂ κ := by
    refine isProduct_of_apply ⟨fun _ => a, contMDiff_const, rfl⟩
      ⟨fun _ => b, contMDiff_const, rfl⟩ ⟨fun _ => a * b, contMDiff_const, rfl⟩ i.surface rfl ?_
    rw [gaugeForm_maurerCartan_const, chainIntegral_zero, neg_zero, h, h₁, h₂]
    simp [phase]
  exact ⟨κ₁, κ₂, κ, hκ,
    IsProduct.not_neg hκ (h₁.trans_ne one_ne_zero) (h₂.trans_ne one_ne_zero)⟩

end Checks.WessZuminoProduct

end
