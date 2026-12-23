import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.AlgebraicTopology.Quasicategory.Operad.Module.Widening.FurtherChecks4


open CategoryTheory OperadModuleFurtherChecks2

namespace OperadModuleCheckRmFibre

theorem map_get_filterMap_finIdxOf? {α : Type} [BEq α] [LawfulBEq α] (S L : List α)
    (p : α → Bool) (hp : ∀ a, p a = true ↔ a ∈ S) :
    (L.filterMap S.finIdxOf?).map S.get = L.filter p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : S.finIdxOf? a with
    | none =>
      have ha : a ∉ S := List.finIdxOf?_eq_none_iff.1 h
      rw [if_neg fun hq => ha ((hp a).1 hq)]
      exact ih
    | some k =>
      have hk : S.get k = a := (List.finIdxOf?_eq_some_iff.1 h).1
      have hmem : a ∈ S := hk ▸ List.get_mem S k
      rw [if_pos ((hp a).2 hmem), List.map_cons, ih, hk]

theorem prFibre_rmIsoLM_map {x x' : LM} {y y' : RM} (f : x ⟶ x') (b : y ⟶ y')
    (k' : Fin (BM.pr x' (rmIsoLM.obj y')).n) :
    (BM.prFibre f (rmIsoLM.map b) k').map BM.prPoint =
      (f.toAss.fibre (BM.prPoint k').1 ×ˢ b.toAss.fibre (BM.prPoint k').2).filter
        (· ∈ BM.prSupport x (rmIsoLM.obj y)) := by
  have key : ∀ B : List (Fin (rmIsoLM.obj y).n),
      ((f.toAss.fibre (BM.prPoint k').1 ×ˢ B.reverse.reverse).filterMap
          (BM.prIndex x (rmIsoLM.obj y))).map BM.prPoint =
        (f.toAss.fibre (BM.prPoint k').1 ×ˢ B).filter
          (· ∈ BM.prSupport x (rmIsoLM.obj y)) := by
    intro B
    rw [List.reverse_reverse]
    exact map_get_filterMap_finIdxOf? (BM.prSupport x (rmIsoLM.obj y)) _ _
      fun _ => decide_eq_true_iff
  unfold BM.prFibre
  exact key (b.toAss.fibre (BM.prPoint k').2)

end OperadModuleCheckRmFibre
