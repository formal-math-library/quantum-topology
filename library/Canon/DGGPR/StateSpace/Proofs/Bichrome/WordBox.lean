import Canon.DGGPR.StateSpace.Proofs.Bichrome.Boxes
import Canon.DGGPR.StateSpace.Proofs.Bichrome.LinkedWord

/-!
# The boxes of a word

Each cycle of a word has its box, in the same place for all colours.

## Main results

* `DGGPR.exists_isBox_levelWord`, `DGGPR.exists_isBox_cycleWord`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {L R : FreeMonoidalCategory (C × Bool)}
  (cap : RibbonDiagramB C (guideRow L R) .unit)

/-- A word depends on its own boxes only. -/
theorem cycleWord_congr {c : ℕ → C}
    {b b' : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L)
      ((cyclePair (c j)).tensor L)} : ∀ (n : ℕ) (_ : ∀ j < n, b j = b' j)
    (P B : FreeMonoidalCategory (C × Bool)) (x : RibbonDiagramB.obj (blueRow F n B) ⟶ 𝟙_ C),
    cycleWord i cap b n P B x = cycleWord i cap b' n P B x
  | 0, _, _, _, _ => rfl
  | n + 1, h, P, B, x => congrArg₂ RibbonDiagramB.comp
      (congrArg (levelWord i L R P B (c n)) (h n n.lt_succ_self))
      (cycleWord_congr n (fun j hj => h j (hj.trans n.lt_succ_self)) _ _ x)

theorem exists_isBox_levelWord (P B : FreeMonoidalCategory (C × Bool)) (X : C) :
    ∃ H, IsBox (levelWord i L R P B X) (1 / 2) (1 / 4) (1 / 8) (1 / 8) H := by
  have key : ∀ {X Y X' Y' : FreeMonoidalCategory (C × Bool)}
      {K : RibbonDiagramB C X Y → RibbonDiagramB C X' Y'} {H : Figure C} {a s h r a' s' h' r' : ℝ},
      IsBox K a s h r H → a = a' → s = s' → h = h' → r = r' → IsBox K a' s' h' r' H := by
    rintro X Y X' Y' K H a s h r _ _ _ _ hK rfl rfl rfl rfl
    exact hK
  exact ⟨_, key ((((isBox_id (FreeMonoidalCategory.unit.tensor L)
    ((cyclePair X).tensor L)).tensor_left _).tensor_right _).comp_left _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The box of a cycle** in a word. -/
theorem exists_isBox_cycleWord {m : ℕ} : ∀ n : ℕ, m < n → ∃ a s h r : ℝ,
    ∀ (c : ℕ → C) (b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L)
        ((cyclePair (c j)).tensor L)) (P B : FreeMonoidalCategory (C × Bool))
      (x : RibbonDiagramB.obj (blueRow F n B) ⟶ 𝟙_ C),
      ∃ H, IsBox (fun b' => cycleWord i cap (Function.update b m b') n P B x) a s h r H
  | 0, h => absurd h m.not_lt_zero
  | n + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hm | rfl
    · obtain ⟨a, s, h, r, hb⟩ := exists_isBox_cycleWord n hm
      refine ⟨0 + 1 * a, 1 * s, 1 / 2 + 1 / 2 * h, 1 / 2 * r, fun c b P B x => ?_⟩
      obtain ⟨H, hH⟩ := hb c b (P.tensor (cyclePair (c n))) (B.tensor (.of (F, true))) x
      have e : (fun b' => cycleWord i cap (Function.update b m b') (n + 1) P B x) = fun b' =>
          (levelWord i L R P B (c n) (b n)).comp (cycleWord i cap (Function.update b m b') n
            (P.tensor (cyclePair (c n))) (B.tensor (.of (F, true))) x) := funext fun b' =>
        congrArg₂ RibbonDiagramB.comp (congrArg (levelWord i L R P B (c n))
          (Function.update_of_ne hm.ne' b' b)) rfl
      exact ⟨_, e ▸ hH.comp_right _⟩
    · refine ⟨0 + 1 * (1 / 2), 1 * (1 / 4), 0 + 1 / 2 * (1 / 8), 1 / 2 * (1 / 8),
        fun c b P B x => ?_⟩
      obtain ⟨H, hH⟩ := exists_isBox_levelWord i (L := L) (R := R) P B (c m)
      have e : (fun b' => cycleWord i cap (Function.update b m b') (m + 1) P B x) = fun b' =>
          (levelWord i L R P B (c m) b').comp (cycleWord i cap b m
            (P.tensor (cyclePair (c m))) (B.tensor (.of (F, true))) x) := funext fun b' =>
        congrArg₂ RibbonDiagramB.comp (congrArg (levelWord i L R P B (c m))
          (Function.update_self m b' b))
          (cycleWord_congr i cap m (fun j hj => Function.update_of_ne hj.ne b' b) _ _ x)
      exact ⟨_, e ▸ hH.comp_left _⟩

end DGGPR

end
