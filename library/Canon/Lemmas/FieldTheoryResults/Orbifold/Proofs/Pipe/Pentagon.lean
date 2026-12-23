/-
The pentagon of the weighted vertex of a special orbifold datum.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weights
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# The pentagon without weights

The vertex `α` with a weight on each of its two middle regions satisfies the pentagon without
any further weight.

## Main results

* `FieldTheoryResults.Orbifold.vertex_pentagon`: the pentagon of the weighted vertex.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Two weights of the second sheet before `α` are two left weights on the second line. -/
theorem sheetWeight_sheetWeight_alpha :
    ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ▷ D.T ≫ D.alpha =
      D.T ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ D.alpha := by
  have h1 : (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha = D.T ◁ D.leftWeight.hom ≫ D.alpha :=
    D.sheetWeight_comp 1 D.contraction_alpha
  rw [comp_whiskerRight, Category.assoc, h1, ← whisker_exchange_assoc, h1,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The pentagon of the weighted vertex: three vertices on one side, two with a crossing on the
other, and no weight left over. -/
theorem vertex_pentagon :
    D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
        (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫ (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫ (α_ D.T D.T D.T).inv := by
  let s := (D.sheetWeight 0).hom
  let u := (D.sheetWeight 1).hom
  let p := D.leftWeight.hom
  let a := D.alpha
  let b := (β_ D.T D.T).inv
  let i := (u ▷ D.T ≫ D.T ◁ u) ▷ D.T
  let o := (D.T ◁ s ≫ s ▷ D.T) ▷ D.T
  have hs : s ▷ D.T ≫ a = a ≫ D.T ◁ s := D.alpha_sheetWeight_first
  have hm : D.T ◁ s ≫ a = a ≫ D.T ◁ u := D.alpha_sheetWeight_second
  have hu : D.T ◁ u ≫ a = a ≫ u ▷ D.T := D.alpha_sheetWeight_third
  have hp : (u ≫ u) ▷ D.T ≫ a = D.T ◁ (p ≫ p) ≫ a := sheetWeight_sheetWeight_alpha D
  have hsu : s ≫ u = u ≫ s := D.sheetWeight_comm 0 1
  have hl : D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ b ≫ (α_ D.T D.T D.T).inv ≫
      D.vertex ▷ D.T = i ≫ (a ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ b ≫
        (α_ D.T D.T D.T).inv ≫ a ▷ D.T) ≫ o := by
    calc
      _ = (u ▷ D.T ≫ a) ▷ D.T ⊗≫ (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ b) ⊗≫
          (u ▷ D.T ≫ a ≫ s ▷ D.T) ▷ D.T := by
        simp only [SpecialOrbifoldDatum.vertex, s, u, a]; monoidal
      _ = (u ▷ D.T ≫ a) ▷ D.T ⊗≫ D.T ◁ b ⊗≫ ((s ≫ u) ▷ D.T ≫ a ≫ s ▷ D.T) ▷ D.T := by
        rw [← whisker_exchange]; monoidal
      _ = (u ▷ D.T ≫ a) ▷ D.T ⊗≫ D.T ◁ b ⊗≫ (u ▷ D.T ≫ (s ▷ D.T ≫ a) ≫ s ▷ D.T) ▷ D.T := by
        rw [hsu]; monoidal
      _ = (u ▷ D.T ≫ a) ▷ D.T ⊗≫ (D.T ◁ b ≫ u ▷ (D.T ⊗ D.T)) ⊗≫ (a ▷ D.T ≫ o) := by
        rw [hs]; simp only [o]; monoidal
      _ = (u ▷ D.T ≫ (a ≫ u ▷ D.T)) ▷ D.T ⊗≫ D.T ◁ b ⊗≫ (a ▷ D.T ≫ o) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [← hu]; simp only [i]; monoidal
  have hr : (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫ (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫
      (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫ (α_ D.T D.T D.T).inv =
      i ≫ ((α_ D.T D.T D.T).hom ≫ D.T ◁ a ≫ (α_ D.T D.T D.T).inv ≫ (a ⊗ₘ (p ≫ p)) ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ a ≫ (α_ D.T D.T D.T).inv) ≫ o := by
    calc
      _ = 𝟙 _ ⊗≫ D.T ◁ (u ▷ D.T) ⊗≫ (D.T ◁ (a ≫ s ▷ D.T) ≫ u ▷ (D.T ⊗ D.T)) ⊗≫ a ▷ D.T ⊗≫
          (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ (u ▷ D.T ≫ a ≫ s ▷ D.T)) ⊗≫ 𝟙 _ := by
        simp only [SpecialOrbifoldDatum.vertex, s, u, a]; monoidal
      _ = 𝟙 _ ⊗≫ (D.T ◁ (u ▷ D.T) ≫ u ▷ (D.T ⊗ D.T)) ⊗≫ D.T ◁ a ⊗≫
          (D.T ◁ s ≫ a) ▷ D.T ⊗≫ D.T ◁ (u ▷ D.T ≫ a ≫ s ▷ D.T) ⊗≫ s ▷ (D.T ⊗ D.T) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (f := u), ← whisker_exchange (f := s)]; monoidal
      _ = i ⊗≫ D.T ◁ a ⊗≫ a ▷ D.T ⊗≫ D.T ◁ (((u ≫ u) ▷ D.T ≫ a) ≫ s ▷ D.T) ⊗≫
          s ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
        rw [hm, whisker_exchange]; simp only [i]; monoidal
      _ = i ⊗≫ D.T ◁ a ⊗≫ a ▷ D.T ⊗≫ D.T ◁ ((D.T ◁ (p ≫ p) ≫ a) ≫ s ▷ D.T) ⊗≫
          s ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by rw [hp]
      _ = _ := by simp only [o, MonoidalCategory.tensorHom_def]; monoidal
  rw [hl, hr]
  exact congrArg (fun z => i ≫ z ≫ o) D.pentagon

end FieldTheoryResults.Orbifold

end
