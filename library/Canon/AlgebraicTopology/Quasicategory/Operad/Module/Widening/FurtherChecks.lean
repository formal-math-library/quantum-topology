import Canon.AlgebraicTopology.Quasicategory.Operad.Module

namespace CategoryTheory

/-- The chain condition of `BM^⊗` (module `Canon.AlgebraicTopology.Quasicategory.Operad.Module`):
`BM.chain a l = some b` iff the pairs `(a, a), l₁, …, lₘ, (b, b)` link up, each `c₊` equal to the
next `c₋`.
See more: Lurie, Higher Algebra, Notation 4.3.1.5.
Catalogue: qt-def-the-category-bm-tensor-concretely. -/
theorem BM.chain_eq_some_iff (a b : Fin 2) (l : List (Fin 2 × Fin 2)) :
    BM.chain a l = some b ↔ List.IsChain (fun p q => p.2 = q.1) ((a, a) :: l ++ [(b, b)]) := by
  induction l generalizing a with
  | nil => simp [BM.chain]
  | cons p l ih =>
    have key : List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1) (p :: (l ++ [(b, b)])) ↔
        List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1) ((p.2, p.2) :: (l ++ [(b, b)])) := by
      simp only [List.isChain_cons]
    have ih' := ih p.2
    simp only [List.cons_append] at ih' ⊢
    rw [List.isChain_cons_cons, key, ← ih']
    simp only [BM.chain, List.foldlM_cons]
    by_cases ha : a = p.1 <;> simp [ha]

/-- The chain condition of `BM^⊗` (module `Canon.AlgebraicTopology.Quasicategory.Operad.Module`),
as lists: `BM.chain a l = some b` iff `a, c₊(i₁), …, c₊(iₘ)` is `c₋(i₁), …, c₋(iₘ), b`.
See more: Lurie, Higher Algebra, Notation 4.3.1.5.
Catalogue: qt-def-the-category-bm-tensor-concretely. -/
theorem BM.chain_eq_some_iff_map (a b : Fin 2) (l : List (Fin 2 × Fin 2)) :
    BM.chain a l = some b ↔ a :: l.map _root_.Prod.snd = l.map _root_.Prod.fst ++ [b] := by
  induction l generalizing a with
  | nil => simp [BM.chain]
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, List.cons.injEq, ← ih]
    simp only [BM.chain, List.foldlM_cons]
    by_cases ha : a = p.1 <;> simp [ha]

end CategoryTheory
