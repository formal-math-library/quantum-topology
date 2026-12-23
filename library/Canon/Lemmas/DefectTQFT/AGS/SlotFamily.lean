import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.Lemmas.AGS.FamilyLift
import Canon.Lemmas.DefectTQFT.AGS.HandleStep
import Canon.Lemmas.AGS.TorusFamilies

/-!
# Families of operators on one factor of a tensor power of the coend

A family of operators on the coend `F` gives one on each factor of `F ^ n`. The two loops of the
`i`-th handle act on the factor `i` by the two families of the punctured torus.

## Main definitions

* `DefectTQFT.slotFamily`: a family on `F` carried to one factor of `F ^ n`.
* `DefectTQFT.loopSlotFamily`: the families of the `2 n` loops.

## Main results

* `DefectTQFT.isHandleFamily_loopSlotFamily`: the families of the `2 n` loops form a handle family.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (F : BraidedCategory.CoendAlgebra C)

/-- The family `ψ` on `F`, carried to the factor `i` of `F ^ n` past the others. -/
def slotFamily (ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X) :
    (n : ℕ) → ℕ → ∀ V : C, V ⊗ GluingPattern.tensorPow F.X n ⟶ V ⊗ GluingPattern.tensorPow F.X n
  | 0, _, _ => 𝟙 _
  | n + 1, i, V => if i < n then AGS.extendRight F.X (slotFamily ψ n i V)
      else BraidedCategory.conjLeft (GluingPattern.tensorPow F.X n) (ψ V)

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The families of the `2 n` loops: the first loop of each handle acts by the regular family,
the second by `Ψ`. -/
def loopSlotFamily (Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X) (n m : ℕ) :
    ∀ V : C, V ⊗ GluingPattern.tensorPow F.X n ⟶ V ⊗ GluingPattern.tensorPow F.X n :=
  if m % 2 = 0 then slotFamily F (AGS.regular F) n (m / 2) else slotFamily F Ψ n (m / 2)

/-- The families of the `2 n` loops form a handle family on `F ^ n`. -/
theorem isHandleFamily_loopSlotFamily (t : ∀ V : C, V ⟶ V)
    {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X} (hΨa : _root_.AGS.IsActionFamily Ψ)
    (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X)
    {B : F.X ⊗ F.X ⟶ F.X}
    (hB : ∀ (V : C) [HasRightDual V],
      F.ι V ▷ F.X ≫ B = (α_ (Vᘁ : C) V F.X).hom ≫ dualEval V (Ψ V))
    (hT : _root_.AGS.IsFaithfulAction ((α_ F.X F.X F.X).hom ≫ F.X ◁ B ≫ F.mul))
    (ht : ∀ V : C, η_ V (Vᘁ : C) ≫ t V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C)) :
    ∀ n, _root_.AGS.IsHandleFamily F t n (loopSlotFamily F Ψ n)
  | 0 => isHandleFamily_congr (_root_.AGS.isHandleFamily_zero F t) fun i hi => absurd hi (by omega)
  | n + 1 => by
    refine isHandleFamily_congr (isHandleFamily_succ
      (isHandleFamily_loopSlotFamily t hΨa hΨ hB hT ht n) hΨa hΨ hB hT ht)
      fun m hm => funext fun V => ?_
    by_cases h : m < 2 * n
    · have h' : m / 2 < n := by omega
      by_cases he : m % 2 = 0 <;> simp [loopSlotFamily, slotFamily, h, h', he]
    · have h' : ¬ m / 2 < n := by omega
      rcases (by omega : m = 2 * n ∨ m = 2 * n + 1) with rfl | rfl
      · simp [loopSlotFamily, slotFamily]
      · simp [loopSlotFamily, slotFamily, h, h', show (2 * n + 1) % 2 = 1 by omega]

end DefectTQFT

end
