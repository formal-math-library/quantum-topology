import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.HigherCat.SegalFunctor

/-!
# The cells of a circle

Joining the ends of the interval `[n]` gives a circle with `n + 1` cells, the closing cell `0` and
the cells `1, …, n` of the interval in their order.  A map of intervals sends each cell of its
target to the cell of its source that covers it.  The cells that a cell covers follow each other on
the circle, so they are ordered, and this gives a functor to the category `Assoc` of finite sets and
maps with ordered fibres.

## Main definitions

* `SimplexCategory.circleFunctor`: the functor of cells of circles.
-/

open CategoryTheory Opposite HigherCat

namespace SimplexCategory.Circle

variable {l m n : ℕ}

/-- On the way around a circle from the vertex `s` on, the cell `c` comes before the cell `c'`. -/
def Before (s c c' : ℕ) : Prop :=
  (s < c ∧ c' ≤ s) ∨ (c < c' ∧ (s < c' → s < c))

/-- The cells of a circle in the order in which they come from the vertex `s` on. -/
def cellsFrom (s : Fin (n + 1)) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter (s < ·) ++ (List.finRange (n + 1)).filter (· ≤ s)

/-- All cells are listed. -/
theorem mem_cellsFrom (s c : Fin (n + 1)) : c ∈ cellsFrom s := by
  simpa [cellsFrom] using lt_or_ge s c

/-- The cells are listed in their order. -/
theorem pairwise_cellsFrom (s : Fin (n + 1)) :
    (cellsFrom s).Pairwise fun c c' : Fin (n + 1) => Before s c c' := by
  have hlt := (List.sortedLT_finRange (n + 1)).pairwise
  refine List.pairwise_append.2 ⟨?_, ?_, fun c hc c' hc' => Or.inl ?_⟩
  · exact (List.Pairwise.and_mem.1 (hlt.filter _)).imp fun ⟨hc, _, h⟩ =>
      Or.inr ⟨h, fun _ => by simpa using hc⟩
  · exact (List.Pairwise.and_mem.1 (hlt.filter _)).imp fun ⟨_, hc', h⟩ =>
      Or.inr ⟨h, fun h' => absurd h' (by simpa using hc')⟩
  · exact ⟨by simpa using hc, by simpa using hc'⟩

theorem not_before_of_before {s c c' : ℕ} (h : Before s c c') : ¬ Before s c' c := by
  unfold Before at *
  omega

/-- No cell is listed twice. -/
theorem nodup_cellsFrom (s : Fin (n + 1)) : (cellsFrom s).Nodup :=
  List.nodup_iff_pairwise_ne.2 ((pairwise_cellsFrom s).imp fun {c c'} h (he : c = c') =>
    not_before_of_before h (he ▸ h))

theorem card_lt_mono (α : Fin (m + 1) →o Fin (n + 1)) {c c' : Fin (n + 1)} (h : c ≤ c') :
    (Finset.univ.filter fun i => α i < c).card ≤ (Finset.univ.filter fun i => α i < c').card :=
  Finset.card_le_card fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le h⟩

/-- The covering cell, as a natural number. -/
theorem val_cutIndex (α : Fin (m + 1) →o Fin (n + 1)) (c : Fin (n + 1)) :
    ((Finset.univ.filter fun i => α i < c).card ≤ m ∧
        (cutIndex α c : ℕ) = (Finset.univ.filter fun i => α i < c).card) ∨
      ((Finset.univ.filter fun i => α i < c).card = m + 1 ∧ (cutIndex α c : ℕ) = 0) := by
  have h : (Finset.univ.filter fun i => α i < c).card ≤ m + 1 := by
    simpa using Finset.card_filter_le Finset.univ fun i => α i < c
  change (_ ∧ _ % (m + 1) = _) ∨ (_ ∧ _ % (m + 1) = 0)
  rcases h.lt_or_eq with h | h
  · exact Or.inl ⟨Nat.lt_succ_iff.1 h, Nat.mod_eq_of_lt h⟩
  · exact Or.inr ⟨h, by rw [h, Nat.mod_self]⟩

/-- Two cells come in the order of the cells that cover them, and for one covering cell in the order
from the last vertex on. -/
theorem before_of_cutIndex {b : Fin (m + 1)} (α : Fin (m + 1) →o Fin (n + 1))
    {c c' : Fin (n + 1)} (h : Before b (cutIndex α c) (cutIndex α c') ∨
      (cutIndex α c = cutIndex α c' ∧ Before (α (Fin.last m)) c c')) : Before (α b) c c' := by
  have h₁ := lt_iff_val_lt_card α c b
  have h₂ := lt_iff_val_lt_card α c' b
  have h₃ := lt_iff_val_lt_card α c (Fin.last m)
  have h₄ := lt_iff_val_lt_card α c' (Fin.last m)
  have h₅ := val_cutIndex α c
  have h₆ := val_cutIndex α c'
  have h₇ : c ≤ c' → _ := card_lt_mono α
  have h₈ : c' ≤ c → _ := card_lt_mono α
  have hb := b.2
  rw [Fin.ext_iff] at h
  rw [Fin.lt_def] at h₁ h₂ h₃ h₄
  rw [Fin.le_def] at h₇ h₈
  rw [Fin.val_last] at h₃ h₄
  unfold Before at *
  omega

/-- The map of cells of circles given by a map of intervals: a cell goes to the one that covers it,
and the cells with the same image are ordered as they follow each other on the circle. -/
def map (α : Fin (m + 1) →o Fin (n + 1)) : Ass.Hom (n + 1) (m + 1) where
  toFinPointed := FinPointed.ofPartial fun c => some (cutIndex α c)
  fibre j := (cellsFrom (α (Fin.last m))).filter fun c => cutIndex α c = j
  nodup j := (nodup_cellsFrom _).filter _
  mem_fibre c j := by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => congrArg some h.2, fun h => ⟨mem_cellsFrom _ _, Option.some_injective _ h⟩⟩

/-- A map of cells that has the same values as the one of `α`, and the same orders, is that one. -/
theorem map_eq {α : Fin (m + 1) →o Fin (n + 1)} {f : Ass.Hom (n + 1) (m + 1)}
    (h : ∀ c : Fin (n + 1), f.toFinPointed.hom.toFun (some c) = some (cutIndex α c))
    (h' : ∀ j, (f.fibre j).Pairwise fun c c' : Fin (n + 1) =>
      Before (α (Fin.last m)) c c') : map α = f := by
  have ht : (map α).toFinPointed = f.toFinPointed :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      cases o with
      | none => exact f.toFinPointed.hom.map_point.symm
      | some c => exact (h c).symm))
  refine Ass.Hom.ext ht (funext fun j => List.Perm.eq_of_pairwise
    (fun a b _ _ h h' => absurd h' (not_before_of_before h)) ((pairwise_cellsFrom _).filter _)
    (h' j) ((List.perm_ext_iff_of_nodup ((map α).nodup j) (f.nodup j)).2 fun c => ?_))
  rw [(map α).mem_fibre, f.mem_fibre, ht]

end SimplexCategory.Circle

namespace SimplexCategory

open Circle

/-- The functor that sends an interval `[n]` to the `n + 1` cells of the circle made from it by
joining its ends. -/
def circleFunctor : SimplexCategoryᵒᵖ ⥤ Assoc where
  obj a := show Assoc from a.unop.len + 1
  map f := Circle.map f.unop.toOrderHom
  map_id a := map_eq (fun c => congrArg some (cutIndex_id c).symm) fun _ =>
    List.pairwise_singleton _ _
  map_comp {a b c} f g := map_eq
    (fun k => congrArg some (cutIndex_comp g.unop.toOrderHom f.unop.toOrderHom k).symm) fun j => by
      refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
      · refine (List.Pairwise.and_mem.1 ((pairwise_cellsFrom _).filter _)).imp
          fun ⟨hc, hc', h⟩ => before_of_cutIndex f.unop.toOrderHom (Or.inr ⟨?_, h⟩)
        rw [List.mem_filter, decide_eq_true_iff] at hc hc'
        exact hc.2.trans hc'.2.symm
      · refine ((pairwise_cellsFrom _).filter _).imp fun h c hc c' hc' =>
          before_of_cutIndex f.unop.toOrderHom (Or.inl ?_)
        have hc := (List.mem_filter.1 hc).2
        have hc' := (List.mem_filter.1 hc').2
        rw [decide_eq_true_iff] at hc hc'
        rwa [hc, hc']

end SimplexCategory
