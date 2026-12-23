import Canon.AlgebraicTopology.Quasicategory.Operad.Module

namespace CategoryTheory

/-- The chain field of `BM.Hom` on the fibre over `j`, as lists: it holds iff
`c′₋(j), c₊(i₁), …, c₊(iₘ)` is `c₋(i₁), …, c₋(iₘ), c′₊(j)`, that is iff `c′₋(j) = c₋(i₁)`,
`c₊(iₖ) = c₋(iₖ₊₁)` for `k < m` and `c₊(iₘ) = c′₊(j)`; for an empty fibre iff
`c′₋(j) = c′₊(j)`.
See more: Lurie, Higher Algebra, Notation 4.3.1.5(2).
Catalogue: qt-def-the-category-bm-tensor-concretely. -/
theorem BM.Hom.chain_iff {x y : BM} (α : Ass.Hom x.n y.n) (j : Fin y.n) :
    BM.chain (y.lo j) ((α.fibre j).map fun i => (x.lo i, x.hi i)) = some (y.hi j) ↔
      y.lo j :: (α.fibre j).map x.hi = (α.fibre j).map x.lo ++ [y.hi j] := by
  have key : ∀ (a b : Fin 2) (l : List (Fin 2 × Fin 2)),
      BM.chain a l = some b ↔ a :: l.map _root_.Prod.snd = l.map _root_.Prod.fst ++ [b] := by
    intro a b l
    induction l generalizing a with
    | nil => simp [BM.chain]
    | cons p l ih =>
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons.injEq, ← ih]
      simp only [BM.chain, List.foldlM_cons]
      by_cases ha : a = p.1 <;> simp [ha]
  rw [key]
  simp only [List.map_map, Function.comp_def]

/-- The chain field of `BM.Hom` on the fibre over `j`, as a linked chain: it holds iff the pairs
`(c′₋(j), c′₋(j)), (c₋(i₁), c₊(i₁)), …, (c₋(iₘ), c₊(iₘ)), (c′₊(j), c′₊(j))` link up, each
second entry equal to the next first entry.
See more: Lurie, Higher Algebra, Notation 4.3.1.5(2).
Catalogue: qt-def-the-category-bm-tensor-concretely. -/
theorem BM.Hom.chain_iff_isChain {x y : BM} (α : Ass.Hom x.n y.n) (j : Fin y.n) :
    BM.chain (y.lo j) ((α.fibre j).map fun i => (x.lo i, x.hi i)) = some (y.hi j) ↔
      List.IsChain (fun p q => p.2 = q.1)
        ((y.lo j, y.lo j) :: (α.fibre j).map (fun i => (x.lo i, x.hi i)) ++
          [(y.hi j, y.hi j)]) := by
  have key : ∀ (a b : Fin 2) (l : List (Fin 2 × Fin 2)),
      BM.chain a l = some b ↔
        List.IsChain (fun p q => p.2 = q.1) ((a, a) :: l ++ [(b, b)]) := by
    intro a b l
    induction l generalizing a with
    | nil => simp [BM.chain]
    | cons p l ih =>
      have hp : List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1) (p :: (l ++ [(b, b)])) ↔
          List.IsChain (fun p q : Fin 2 × Fin 2 => p.2 = q.1)
            ((p.2, p.2) :: (l ++ [(b, b)])) := by
        simp only [List.isChain_cons]
      have ih' := ih p.2
      simp only [List.cons_append] at ih' ⊢
      rw [List.isChain_cons_cons, hp, ← ih']
      simp only [BM.chain, List.foldlM_cons]
      by_cases ha : a = p.1 <;> simp [ha]
  exact key _ _ _

end CategoryTheory
