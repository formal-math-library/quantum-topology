import Canon.Lemmas.ComplementaryLemmas.TwoCategory.VerticalIdentities

/-!
# The two corners of a square

In `[1] ⊛ [n]` a path is given by the column in which it goes down. In `[1] ⊛ [1]` there are two
paths from the first to the last object: right then down, and down then right. There is one
2-morphism from the first to the second, and none back.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace ComplementaryLemmas.TwoCategory.GraySimplex

variable {m n p q : SimplexCategory}

/-- A simplex of `[m] ⊛ [n]` is given by its objects and the columns in which its paths cross the
cuts that separate the first object from the last one. -/
theorem ext_cut {s t : GraySimplex m n p q} (hr : s.row = t.row) (hc : s.col = t.col)
    (h : ∀ l c, c.toOrderHom (s.row.toOrderHom 0) = 0 →
      c.toOrderHom (s.row.toOrderHom (Fin.last p.len)) = 1 → s.height l c = t.height l c) :
    s = t := by
  refine GraySimplex.ext hr hc (funext fun l => funext fun c => ?_)
  rcases Fin.exists_fin_two.1 ⟨c.toOrderHom (s.row.toOrderHom 0), rfl⟩ with h₀ | h₀
  · rcases Fin.exists_fin_two.1 ⟨c.toOrderHom (s.row.toOrderHom (Fin.last p.len)), rfl⟩ with h₁ | h₁
    · rw [(s.le_col_last l c).antisymm (s.le_height l c _ h₁),
        (t.le_col_last l c).antisymm (t.le_height l c _ (hr ▸ h₁)), hc]
    · exact h l c h₀ h₁
  · rw [(s.height_le l c _ h₀).antisymm (s.col_zero_le l c),
      (t.height_le l c _ (hr ▸ h₀)).antisymm (t.col_zero_le l c), hc]

theorem height_eq_of_col {s : GraySimplex m n p q}
    (h : s.col.toOrderHom 0 = s.col.toOrderHom (Fin.last p.len)) (l : Fin (q.len + 1))
    (c : m ⟶ ⦋1⦌) : s.height l c = s.col.toOrderHom 0 :=
  ((s.le_col_last l c).trans h.ge).antisymm (s.col_zero_le l c)

/-- A string of paths in `[1] ⊛ [n]` that go down in the columns `g`. -/
def ofHeight (r : p ⟶ ⦋1⦌) (c : p ⟶ n) (g : Fin (q.len + 1) → Fin (n.len + 1)) (hg : Antitone g)
    (h₀ : ∀ l, c.toOrderHom 0 ≤ g l) (h₁ : ∀ l, g l ≤ c.toOrderHom (Fin.last p.len))
    (h₂ : ∀ l a, r.toOrderHom a = 0 → c.toOrderHom a ≤ g l)
    (h₃ : ∀ l a, r.toOrderHom a = 1 → g l ≤ c.toOrderHom a) : GraySimplex ⦋1⦌ n p q where
  row := r
  col := c
  height l k := if k.toOrderHom 0 = 1 then c.toOrderHom 0 else
    if k.toOrderHom 1 = 0 then c.toOrderHom (Fin.last p.len) else g l
  height_mono l k k' h := by
    dsimp only
    split_ifs with h₄ h₅ h₆ h₅ h₆ h₇ h₇ h₈
    · exact le_rfl
    · exact c.toOrderHom.monotone (Fin.zero_le _)
    · exact h₀ l
    · exact absurd ((Fin.le_last _).antisymm (h₆.ge.trans (h 0))) h₄
    · exact le_rfl
    · exact absurd ((h 1).trans h₅.le |>.antisymm (Fin.zero_le _)) h₇
    · exact absurd ((Fin.le_last _).antisymm (h₇.ge.trans (h 0))) h₄
    · exact h₁ l
    · exact le_rfl
  height_anti k l l' h := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hg h
  col_zero_le l k := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact c.toOrderHom.monotone (Fin.zero_le _)
    · exact h₀ l
  le_col_last l k := by
    dsimp only
    split_ifs
    · exact c.toOrderHom.monotone (Fin.zero_le _)
    · exact le_rfl
    · exact h₁ l
  height_le l k a h := by
    dsimp only
    split_ifs with h₄ h₅
    · exact c.toOrderHom.monotone (Fin.zero_le _)
    · exact absurd (h.ge.trans ((k.toOrderHom.monotone (Fin.le_last _)).trans h₅.le)) (by decide)
    · refine h₃ l a ?_
      rcases Fin.exists_fin_two.1 ⟨r.toOrderHom a, rfl⟩ with h₆ | h₆
      · exact absurd (h₆ ▸ h) h₄
      · exact h₆
  le_height l k a h := by
    dsimp only
    split_ifs with h₄ h₅
    · exact absurd (h₄.ge.trans ((k.toOrderHom.monotone (Fin.zero_le _)).trans h.le)) (by decide)
    · exact c.toOrderHom.monotone (Fin.le_last _)
    · refine h₂ l a ?_
      rcases Fin.exists_fin_two.1 ⟨r.toOrderHom a, rfl⟩ with h₆ | h₆
      · exact h₆
      · exact absurd (h₆ ▸ h) h₅

/-- The path in `[1] ⊛ [1]` that goes right and then down. -/
def rightDown : GraySimplex ⦋1⦌ ⦋1⦌ ⦋2⦌ ⦋0⦌ :=
  ofHeight (SimplexCategory.σ 0) (SimplexCategory.σ 1) (fun _ => 1) (fun _ _ _ => le_rfl)
    (by decide) (by decide) (by decide) (by decide)

/-- The path in `[1] ⊛ [1]` that goes down and then right. -/
def downRight : GraySimplex ⦋1⦌ ⦋1⦌ ⦋2⦌ ⦋0⦌ :=
  ofHeight (SimplexCategory.σ 1) (SimplexCategory.σ 0) (fun _ => 0) (fun _ _ _ => le_rfl)
    (by decide) (by decide) (by decide) (by decide)

/-- The 2-morphism in `[1] ⊛ [1]` from the first path to the second. -/
def corner : GraySimplex ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌ :=
  ofHeight (𝟙 _) (𝟙 _) ![1, 0] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem rightDown_restrict_two :
    rightDown.restrict (SimplexCategory.δ 2) =
      (chain ⦋0⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · exact absurd (h₀.symm.trans h₁) (by decide)

theorem downRight_restrict_zero :
    downRight.restrict (SimplexCategory.δ 0) =
      (chain ⦋0⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · exact absurd (h₀.symm.trans h₁) (by decide)

theorem rightDown_restrict_zero :
    rightDown.restrict (SimplexCategory.δ 0) =
      (vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · exact (height_eq_of_col (s := rightDown.restrict (SimplexCategory.δ 0)) rfl l c).trans
      (height_eq_of_col (s := (vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) rfl l c).symm

theorem downRight_restrict_two :
    downRight.restrict (SimplexCategory.δ 2) =
      (vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · exact (height_eq_of_col (s := downRight.restrict (SimplexCategory.δ 2)) rfl l c).trans
      (height_eq_of_col (s := (vertical ⦋1⦌ ⦋0⦌ 1 0).map (𝟙 _)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) rfl l c).symm

theorem corner_reindex_one :
    corner.reindex (SimplexCategory.δ 1) = rightDown.restrict (SimplexCategory.δ 1) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · obtain rfl : c = 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      fin_cases a
      · exact h₀
      · exact h₁
    fin_cases l
    rfl

theorem corner_reindex_zero :
    corner.reindex (SimplexCategory.δ 0) = downRight.restrict (SimplexCategory.δ 1) := by
  refine ext_cut ?_ ?_ fun l c h₀ h₁ => ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · obtain rfl : c = 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      fin_cases a
      · exact h₀
      · exact h₁
    fin_cases l
    rfl

end ComplementaryLemmas.TwoCategory.GraySimplex
