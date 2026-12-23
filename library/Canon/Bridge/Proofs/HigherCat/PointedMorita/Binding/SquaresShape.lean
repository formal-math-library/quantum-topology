import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldShape

/-!
# The lower sets of the binding squares

The binding squares and their pastings are cut out by the vertices whose coordinates have sum at
most `0` or at most `1`. These lower sets pull back to sets of the same kind along intervals, to
those of an edge along the map forgetting the middle of a pasting, and the rows of a pasting are
collapses of edges.

## Main definitions and results

* `Canon.FoldGrid.upTo`
* `Canon.FoldGrid.pullLower_upTo_of_interval`, `Canon.FoldGrid.pullLower_upTo_one_skip`
-/

open CategoryTheory

namespace Canon.FoldGrid

variable {k k' k'' : MultiSimplex 2}

/-- The vertices whose coordinates have sum at most `r`. -/
def upTo (k : MultiSimplex 2) (r : ℕ) : LowerSet (∀ i, Fin ((k i).len + 1)) where
  carrier := {x | ∑ i, (x i : ℕ) ≤ r}
  lower' x _ hle hx :=
    le_trans (show _ ≤ ∑ i, (x i : ℕ) from Finset.sum_le_sum fun i _ ↦ Fin.le_def.1 (hle i))
      (show ∑ i, (x i : ℕ) ≤ r from hx)

theorem mem_upTo {r : ℕ} {x : ∀ i, Fin ((k i).len + 1)} :
    x ∈ upTo k r ↔ ∑ i, (x i : ℕ) ≤ r :=
  Iff.rfl

theorem mem_pullLower {U : LowerSet (∀ i, Fin ((k i).len + 1))} {g : k' ⟶ k}
    {x : ∀ i, Fin ((k' i).len + 1)} :
    x ∈ pullLower U g ↔ (fun i ↦ (g i).toOrderHom (x i)) ∈ U :=
  Iff.rfl

theorem pullLower_bot (g : k' ⟶ k) : pullLower (⊥ : LowerSet (∀ i, Fin ((k i).len + 1))) g = ⊥ :=
  rfl

theorem pullLower_top (g : k' ⟶ k) : pullLower (⊤ : LowerSet (∀ i, Fin ((k i).len + 1))) g = ⊤ :=
  rfl

/-- When the bound reaches all vertices the set is everything. -/
theorem upTo_eq_top {r : ℕ} (h : ∑ i, (k i).len ≤ r) : upTo k r = ⊤ :=
  SetLike.ext fun x ↦ iff_of_true
    ((Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).2).trans h) (Set.mem_univ x)

/-- Along an interval the bound drops by the sum of the starting vertex. -/
theorem pullLower_upTo_of_interval (g : k' ⟶ k) (a : Fin 2 → ℕ)
    (hg : ∀ i x, ((g i).toOrderHom x : ℕ) = a i + x) {r : ℕ} (hr : ∑ i, a i ≤ r) :
    pullLower (upTo k r) g = upTo k' (r - ∑ i, a i) :=
  SetLike.ext fun x ↦ by
    simp only [mem_pullLower, mem_upTo, Fin.sum_univ_two, hg] at hr ⊢
    omega

/-- An interval which starts beyond the bound misses the set. -/
theorem pullLower_upTo_eq_bot (g : k' ⟶ k) {r : ℕ}
    (hg : r < ∑ i, ((g i).toOrderHom 0 : ℕ)) : pullLower (upTo k r) g = ⊥ :=
  SetLike.ext fun x ↦ iff_of_false
    (fun hx ↦ absurd (hg.trans_le (Finset.sum_le_sum fun i _ ↦
      Fin.le_def.1 ((g i).toOrderHom.monotone (Fin.zero_le (x i))))) (not_lt.2 hx))
    (Set.notMem_empty x)

/-- Forgetting the middle of a pasting leaves the edge across it, repeated. -/
theorem pullLower_upTo_one_skip (g : k' ⟶ k) (h : k' ⟶ k'') (d e : Fin 2) (hde : d ≠ e)
    (hgd : ∀ x, ((g d).toOrderHom x : ℕ) = 2 * x) (hge : ∀ x, ((g e).toOrderHom x : ℕ) = x)
    (he : (k' e).len ≤ 1) (hhd : ∀ x, ((h d).toOrderHom x : ℕ) = x) (he'' : (k'' e).len = 0) :
    pullLower (upTo k 1) g = pullLower (upTo k'' 0) h := by
  refine SetLike.ext fun x ↦ ?_
  have h₁ := (x e).2
  have h₂ := ((h e).toOrderHom (x e)).2
  have h₃ := hhd (x d)
  have h₄ := hgd (x d)
  have h₅ := hge (x e)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 := by omega
  all_goals simp only [mem_pullLower, mem_upTo, Fin.sum_univ_two]; omega

/-- A row of a pasting is an edge with one of its steps repeated: the first step at the first
row, the second at the last. -/
theorem pullLower_upTo_row (g : k' ⟶ k) (h : k' ⟶ k'') (d e : Fin 2) (hde : d ≠ e)
    (he' : (k' e).len = 0) (hgd : ∀ x, ((g d).toOrderHom x : ℕ) = x) (a : ℕ)
    (hge : ∀ x, ((g e).toOrderHom x : ℕ) = a)
    (hhd : ∀ x, (((h d).toOrderHom x : ℕ) = 0 ↔ (x : ℕ) + a ≤ 1)) (he'' : (k'' e).len = 0) :
    pullLower (upTo k 1) g = pullLower (upTo k'' 0) h := by
  refine SetLike.ext fun x ↦ ?_
  have h₂ := ((h e).toOrderHom (x e)).2
  have h₃ := hhd (x d)
  have h₄ := hgd (x d)
  have h₅ := hge (x e)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 := by omega
  all_goals simp only [mem_pullLower, mem_upTo, Fin.sum_univ_two]; omega

end Canon.FoldGrid
