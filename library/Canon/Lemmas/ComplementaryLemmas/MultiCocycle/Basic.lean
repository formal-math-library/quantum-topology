import Canon.Lemmas.SSet.CocycleSpace

/-!
# Cocycles in several pairs of vertices

An `n`-fold cocycle on a set of vertices is a function of `n` pairs of vertices that is additive in
every pair. The `n`-fold cocycles on the vertices of the standard simplices form a simplicial set,
a model of an Eilenberg–MacLane space in which the cup product is a product of functions. The values
at the pairs of successive vertices of the `n`-simplices form an ordinary `n`-cocycle.

## Main definitions

* `ComplementaryLemmas.MultiCocycle`: the group of `n`-fold cocycles.
* `ComplementaryLemmas.MultiCocycle.space`: the simplicial set.
* `ComplementaryLemmas.MultiCocycle.toCocycleSpace`: the map to the ordinary cocycles.
-/

universe u

open CategoryTheory Function Simplicial

namespace ComplementaryLemmas

/-- The `n`-fold cocycles: the functions of `n` pairs of vertices that are additive in every
pair. -/
def MultiCocycle (A : Type u) [AddCommGroup A] (V : Type) (n : ℕ) :
    AddSubgroup ((Fin n → V × V) → A) where
  carrier := {c | ∀ (i : Fin n) (p : Fin n → V × V) (x y z : V),
    c (update p i (x, z)) = c (update p i (x, y)) + c (update p i (y, z))}
  zero_mem' _ _ _ _ _ := (add_zero 0).symm
  add_mem' hc hd i p x y z := by
    simp only [Pi.add_apply, hc i p x y z, hd i p x y z]
    abel
  neg_mem' hc i p x y z := by
    simp only [Pi.neg_apply, hc i p x y z, neg_add]

namespace MultiCocycle

variable {A : Type u} [AddCommGroup A] {V W : Type} {n : ℕ}

/-- The pullback of an `n`-fold cocycle along a map of vertices. -/
def pull (f : V → W) : MultiCocycle A W n →+ MultiCocycle A V n where
  toFun c := ⟨fun p => c.1 (Prod.map f f ∘ p), fun i p x y z => by
    simp only [comp_update]
    exact c.2 i _ _ _ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (A n) in
/-- The simplicial set of `n`-fold cocycles on the vertices of the standard simplices. -/
def space : SSet.{u} where
  obj k := MultiCocycle A (Fin (k.unop.len + 1)) n
  map θ := TypeCat.ofHom (pull θ.unop.toOrderHom)

instance (k : SimplexCategoryᵒᵖ) : AddCommGroup ((space A n).obj k) :=
  inferInstanceAs (AddCommGroup (MultiCocycle A (Fin (k.unop.len + 1)) n))

/-- The value of an `n`-fold cocycle at the pairs of successive vertices. -/
def steps (c : MultiCocycle A (Fin (n + 1)) n) : A :=
  c.1 fun i => (i.castSucc, i.succ)

/-- The pairs of successive vertices, all but one. -/
def edges (l : Fin (n + 1)) (i : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  ((l.succAbove i).castSucc, (l.succAbove i).succ)

/-- The value of a face at the pairs of successive vertices: either the first or the last pair is
left out, or two pairs are joined. -/
theorem steps_pull_succAbove (c : MultiCocycle A (Fin (n + 2)) n) (j : Fin (n + 2)) :
    steps (pull j.succAbove c) = (Fin.snoc (fun l => c.1 (edges l)) 0 : Fin (n + 2) → A) j +
      (Fin.cons 0 (fun l => c.1 (edges l)) : Fin (n + 2) → A) j := by
  change c.1 (fun i => (j.succAbove i.castSucc, j.succAbove i.succ)) = _
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
  · rw [Fin.cons_zero, add_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc]
    rfl
  rw [Fin.cons_succ]
  rcases Fin.eq_castSucc_or_eq_last l with ⟨l, rfl⟩ | rfl
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    have h := c.2 l (edges l.succ) l.castSucc.castSucc l.succ.castSucc l.succ.succ
    refine Eq.trans (congrArg c.1 (funext fun i => ?_)) (h.trans (congrArg₂ (c.1 · + c.1 ·)
      (funext fun i => ?_) (funext fun i => ?_)))
    all_goals
      have hv (a : Fin (n + 2)) (b : Fin (n + 1)) :
          (a.succAbove b : ℕ) = if (b : ℕ) < a then (b : ℕ) else b + 1 := by
        rw [Fin.succAbove]
        split_ifs <;> simp_all [Fin.lt_def]
      have hv' (a : Fin (n + 1)) (b : Fin n) :
          (a.succAbove b : ℕ) = if (b : ℕ) < a then (b : ℕ) else b + 1 := by
        rw [Fin.succAbove]
        split_ifs <;> simp_all [Fin.lt_def]
      rw [update_apply]
      split_ifs with hi <;> ext <;>
        simp only [edges, hv, hv', Fin.val_castSucc, Fin.val_succ] <;> grind
  · rw [Fin.succ_last, Fin.snoc_last, zero_add]
    refine congrArg c.1 (funext fun i => ?_)
    simp [edges]

/-- The alternating sum of the values of the faces at the pairs of successive vertices vanishes. -/
theorem sum_steps (c : MultiCocycle A (Fin (n + 2)) n) :
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • steps (pull j.succAbove c) = 0 := by
  simp only [steps_pull_succAbove, smul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := n + 1)]
  simp [pow_succ]

/-- The values at the pairs of successive vertices form a cocycle. -/
theorem coboundary_steps :
    SSet.coboundary (X := space A n) (fun c : (space A n) _⦋n⦌ => steps c) = 0 :=
  funext fun c => sum_steps c

variable (A n) in
/-- The map from the `n`-fold cocycles to the ordinary ones, which takes the values at the pairs of
successive vertices. -/
def toCocycleSpace : space A n ⟶ SSet.cocycleSpace A n :=
  SSet.cocycleSpace.lift (fun c => steps c) coboundary_steps

end MultiCocycle

end ComplementaryLemmas
