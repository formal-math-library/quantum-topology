import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Squares
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquareSides

/-!
# Tests for the squares in an (∞,2)-category

* `bijective_col`, `bijective_row`: `[0] ⊛ [n]` and `[n] ⊛ [0]` are `[n]`.
* `eq_or_eq`, `exists_cell`, `not_exists_cell`: in `[1] ⊛ [1]` there are two 1-morphisms from the
  first object to the last one, and a 2-morphism from one to the other but none back.
* `bijective_squareValue`: the squares without vertical 1-morphisms are the strings of 1-morphisms.
-/

namespace ComplementaryLemmas.TwoCategory.SquaresTests

universe u

open CategoryTheory Opposite Simplicial GraySimplex

variable {n p q : SimplexCategory}

/-- `[0] ⊛ [n]` is `[n]`. -/
theorem bijective_col : Function.Bijective fun s : GraySimplex ⦋0⦌ n p q => s.col :=
  ⟨fun _ _ h => ext_zero h, fun f => ⟨((chain ⦋0⦌ n).restrict f).reindex
    (SimplexCategory.const q ⦋0⦌ 0), Category.comp_id f⟩⟩

/-- `[n] ⊛ [0]` is `[n]`. -/
theorem bijective_row : Function.Bijective fun s : GraySimplex n ⦋0⦌ p q => s.row := by
  refine ⟨fun s t h => GraySimplex.ext h ?_ (funext fun _ => funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _), fun f => ⟨⟨f, SimplexCategory.const p ⦋0⦌ 0,
      fun _ _ => 0, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl,
      fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩, rfl⟩⟩
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

theorem ext_one {s t : GraySimplex ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋0⦌} (hr : s.row = 𝟙 _) (hr' : t.row = 𝟙 _)
    (hc : s.col = t.col) (h : s.height 0 (𝟙 _) = t.height 0 (𝟙 _)) : s = t := by
  refine ext_cut (hr.trans hr'.symm) hc fun l c h₀ h₁ => ?_
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : c = 𝟙 _ := by
    rw [hr] at h₀ h₁
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
    · exact h₀
    · exact h₁
  exact h

theorem one_row (s : GraySimplex ⦋1⦌ ⦋1⦌ ⦋2⦌ ⦋0⦌) (h₀ : s.row.toOrderHom 0 = 0)
    (h₂ : s.row.toOrderHom 2 = 1) : (s.restrict (SimplexCategory.δ 1)).row = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
  · exact h₀
  · exact h₂

/-- In `[1] ⊛ [1]` there are two 1-morphisms from the first object to the last one. -/
theorem eq_or_eq (s : GraySimplex ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋0⦌) (hr : s.row = 𝟙 _) (hc : s.col = 𝟙 _) :
    s = rightDown.restrict (SimplexCategory.δ 1) ∨
      s = downRight.restrict (SimplexCategory.δ 1) := by
  have hc' (t : GraySimplex ⦋1⦌ ⦋1⦌ ⦋2⦌ ⦋0⦌) (h₀ : t.col.toOrderHom 0 = 0)
      (h₂ : t.col.toOrderHom 2 = 1) : s.col = (t.restrict (SimplexCategory.δ 1)).col := by
    refine hc.trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
    · exact h₀.symm
    · exact h₂.symm
  rcases Fin.exists_fin_two.1 ⟨s.height 0 (𝟙 _), rfl⟩ with h | h
  · exact .inr (ext_one hr (one_row downRight rfl rfl) (hc' downRight rfl rfl) (h.trans rfl))
  · exact .inl (ext_one hr (one_row rightDown rfl rfl) (hc' rightDown rfl rfl) (h.trans rfl))

/-- There is a 2-morphism from the first to the second. -/
theorem exists_cell : ∃ e : GraySimplex ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌,
    e.reindex (SimplexCategory.δ 1) = rightDown.restrict (SimplexCategory.δ 1) ∧
      e.reindex (SimplexCategory.δ 0) = downRight.restrict (SimplexCategory.δ 1) :=
  ⟨corner, corner_reindex_one, corner_reindex_zero⟩

/-- There is no 2-morphism from the second to the first. -/
theorem not_exists_cell : ¬∃ e : GraySimplex ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌,
    e.reindex (SimplexCategory.δ 1) = downRight.restrict (SimplexCategory.δ 1) ∧
      e.reindex (SimplexCategory.δ 0) = rightDown.restrict (SimplexCategory.δ 1) := by
  rintro ⟨e, h₁, h₀⟩
  have h : e.height 1 (𝟙 _) ≤ e.height 0 (𝟙 _) := e.height_anti (𝟙 _) (Fin.zero_le _)
  have h₁' : e.height 0 (𝟙 _) = 0 := congrArg (fun s => s.height 0 (𝟙 _)) h₁
  have h₀' : e.height 1 (𝟙 _) = 1 := congrArg (fun s => s.height 0 (𝟙 _)) h₀
  rw [h₁', h₀'] at h
  exact absurd h (by decide)

/-- The squares without vertical 1-morphisms are the strings of 1-morphisms. -/
theorem bijective_squareValue (S : SimplicialObject SSet.{u}) :
    Function.Bijective ((squareValue S (chain ⦋0⦌ n)).app (op ⦋0⦌)) := by
  refine ⟨fun x y h => ?_, fun x => ⟨gridSquare S (k := n) OrderHom.snd x,
    (squareValue_gridSquare S OrderHom.snd x (chain ⦋0⦌ n)).trans ?_⟩⟩
  · refine SSet.yonedaEquiv.symm.injective (squares_hom_ext_zero S ?_)
    exact (SSet.yonedaEquiv_symm_comp x _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
      (SSet.yonedaEquiv_symm_comp y _).symm)
  · rw [show gridIndex OrderHom.snd (chain ⦋0⦌ n).row (chain ⦋0⦌ n).col = 𝟙 n from rfl, op_id,
      S.map_id]
    rfl

end ComplementaryLemmas.TwoCategory.SquaresTests
