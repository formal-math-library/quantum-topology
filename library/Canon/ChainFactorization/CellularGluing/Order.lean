/-
The order in which the boundaries of two cells are glued.
-/
import Canon.ChainFactorization.CellularGluing
import Mathlib.Tactic.Eqns

/-!
# The order of gluing

Two cells are glued along their closed boundaries first, then the open boundaries become nodes.  The
other order gives the same terms with the same exponents: an outgoing open boundary has no slots and
the degree of a node.

## Main definitions

* `ChainFactorization.CellList.joinOpen`: the unglued pair with the open boundaries made nodes.
* `ChainFactorization.CellList.lowerItem`: forget the glued boundary.

## Main results

* `Supplements.CellularGluing.glueTerms_eq_joinOpen`: the open boundaries may be glued first.
-/

universe u

variable {L : Type u}

namespace ChainFactorization.CellList

variable {α β γ : OpenClosedBoundary L}

/-- An outgoing open boundary of the first cell becomes an edge from the slot of the matching
incoming boundary of the second, whose item is dropped. -/
def joinOpen (g : List (PairItem α β γ)) : List (PairItem α β γ) :=
  g.filterMap fun x =>
    match x with
    | .openIn (.inr _) _ => none
    | .openOut (.inr o) b =>
      match (g.filterMap CellItem.openInIndex).lookup (.inr o) with
      | some a => some (.edge a b)
      | none => some x
    | x => some x

/-- Forget the glued boundary. -/
def lowerItem : PairItem α β γ →
    Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc w)
  | .annulus (.inl c) w => some (.annulus c w)
  | .edge a b => some (.edge a b)
  | .closedIn (.inl c) a => some (.closedIn c a)
  | .openIn (.inl o) a => some (.openIn o a)
  | .openOut (.inl o) a => some (.openOut o a)
  | _ => none

end ChainFactorization.CellList

namespace Supplements.CellularGluing

open ChainFactorization CellList CellItem

variable {α β γ : OpenClosedBoundary L}

/-- What becomes of an item when the open boundaries become nodes, the slots of the incoming ones
being read from the table `T`. -/
def joinItem (T : List ((Fin α.numOpen ⊕ Fin β.numOpen) × ℕ)) :
    PairItem α β γ → Option (PairItem α β γ)
  | .openIn (.inr _) _ => none
  | .openOut (.inr o) b =>
    match T.lookup (.inr o) with
    | some a => some (.edge a b)
    | none => some (.openOut (.inr o) b)
  | x => some x

theorem joinOpen_eq (g : List (PairItem α β γ)) :
    joinOpen g = g.filterMap (joinItem (g.filterMap openInIndex)) := by
  refine List.filterMap_congr fun x _ => ?_
  rcases x with _ | _ | _ | _ | _ | (_ | _) | (_ | _) <;> rfl

section Item

variable (T : List ((Fin α.numOpen ⊕ Fin β.numOpen) × ℕ))

/-- Joining drops or changes only items without slots or closed boundary, and keeps the degree. -/
theorem joinItem_cases (x : PairItem α β γ) : joinItem T x = some x ∨
    (x.word = [] ∧ x.annulusIndex = none ∧ x.closedInIndex = none) ∧
      ((joinItem T x = none ∧ ∀ d, x.degree d = 0) ∨ ∃ y, joinItem T x = some y ∧ y.word = [] ∧
        y.annulusIndex = none ∧ y.closedInIndex = none ∧ ∀ d, y.degree d = x.degree d) := by
  rcases x with _ | _ | _ | _ | _ | (_ | _) | (_ | o)
  iterate 6 exact .inl rfl
  · exact .inr ⟨⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ => by
      simp [CellItem.degree, cellDim, detCount]⟩⟩
  · exact .inl rfl
  · rw [joinItem]
    split
    · exact .inr ⟨⟨rfl, rfl, rfl⟩, .inr ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
    · exact .inl rfl

theorem joinItem_modifyWord (f : List (ℕ × Option L) → List (ℕ × Option L)) (x : PairItem α β γ) :
    joinItem T (x.modifyWord f) = (joinItem T x).map (modifyWord f) := by
  rcases x with _ | _ | _ | _ | _ | (_ | _) | (_ | o)
  iterate 8 rfl
  simp only [modifyWord, joinItem]
  split <;> rfl

theorem insertAfter_joinItem (d : ℤ) (s : ℕ) (B : List (ℕ × Option L))
    (g : List (PairItem α β γ)) : insertAfter d s B (g.filterMap (joinItem T)) =
      ((insertAfter d s B g).1, (insertAfter d s B g).2.filterMap (joinItem T)) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rcases joinItem_cases T x with h | ⟨⟨hw, -⟩, ⟨h, hd⟩ | ⟨y, h, hy, -, -, hd⟩⟩
    · rw [List.filterMap_cons_some h, insertAfter, insertAfter]
      split
      · rw [List.filterMap_cons_some (by rw [joinItem_modifyWord, h]; rfl)]
      · simp [ih, h]
    · rw [List.filterMap_cons_none h, ih]
      simp [insertAfter, hw, hd, h]
    · rw [List.filterMap_cons_some h]
      simp [insertAfter, hw, hy, hd, h, ih]

theorem foldr_insertAfter_joinItem (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    (g : List (PairItem α β γ)) :
    blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (e, g.filterMap (joinItem T)) =
      Prod.map id (List.filterMap (joinItem T))
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih => simp [ih, insertAfter_joinItem]

theorem sum_degree_joinItem (d : ℤ) (g : List (PairItem α β γ)) :
    ((g.filterMap (joinItem T)).map (CellItem.degree d)).sum = (g.map (CellItem.degree d)).sum := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rcases joinItem_cases T x with h | ⟨-, ⟨h, hd⟩ | ⟨y, h, -, -, -, hd⟩⟩
    · simp [h, ih]
    · simp [h, ih, hd]
    · simp [h, ih, hd]

/-- Joining leaves the annulus of a closed boundary in its place. -/
theorem takeWhile_joinItem (c : Fin β.numClosed) (g : List (PairItem α β γ)) :
    let p : PairItem α β γ → Bool := fun x => x.annulusIndex != some (.inr c)
    (g.filterMap (joinItem T)).takeWhile p = (g.takeWhile p).filterMap (joinItem T) ∧
      (g.filterMap (joinItem T)).drop ((g.takeWhile p).filterMap (joinItem T)).length =
        (g.drop (g.takeWhile p).length).filterMap (joinItem T) ∧
      (g.drop (g.takeWhile p).length = [] ∨
        ∃ i w post, g.drop (g.takeWhile p).length = .annulus i w :: post) := by
  intro p
  induction g with
  | nil => exact ⟨rfl, rfl, .inl rfl⟩
  | cons x g ih =>
    cases hp : p x
    · have hx : ∃ i w, x = .annulus i w := by
        rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, rfl⟩ | cases hp
      obtain ⟨i, w, rfl⟩ := hx
      simp [hp, joinItem]
    · rcases joinItem_cases T x with h | ⟨⟨-, hx, -⟩, ⟨h, -⟩ | ⟨y, h, -, hy, -, -⟩⟩
      · simpa [List.takeWhile_cons, hp, h] using ih
      · simpa [List.takeWhile_cons, hp, h] using ih
      · have : p y = true := by rw [← hp]; simp only [p, hx, hy]
        simpa [List.takeWhile_cons, hp, h, this] using ih

/-- Joining commutes with dropping closed boundaries and changing words. -/
theorem map_filter_joinItem {q : PairItem α β γ → Bool}
    (hq : ∀ x, closedInIndex x = none → q x = true)
    (f : List (ℕ × Option L) → List (ℕ × Option L)) (g : List (PairItem α β γ)) :
    ((g.filterMap (joinItem T)).filter q).map (modifyWord f) =
      ((g.filter q).map (modifyWord f)).filterMap (joinItem T) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rcases joinItem_cases T x with h | ⟨⟨-, -, hx⟩, ⟨h, -⟩ | ⟨y, h, -, -, hy, -⟩⟩
    · cases hx : q x
      · simpa [h, hx] using ih
      · simp [h, hx, ih, joinItem_modifyWord]
    · simp [h, hq x hx, ih, joinItem_modifyWord]
    · simp [h, hq x hx, hq y hy, ih, joinItem_modifyWord]

theorem glueClosed_joinItem (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ)) :
    glueClosed d g₀ c (Prod.map id (List.filterMap (joinItem T)) t) =
      (glueClosed d g₀ c t).map (Prod.map id (List.filterMap (joinItem T))) := by
  obtain ⟨h₁, h₂, h₃⟩ := takeWhile_joinItem T c t.2
  unfold glueClosed
  simp only [Prod.map_snd, Prod.map_fst, id, h₁, h₂]
  cases (g₀.filterMap closedInIndex).lookup (.inr c) with
  | none => rfl
  | some s =>
    rcases h₃ with h₃ | ⟨i, _ | ⟨first, rest⟩, post, h₃⟩
    · rw [h₃]
      rfl
    · rw [h₃]
      rfl
    · rw [h₃, List.filterMap_cons_some (by rfl)]
      simp only [List.map_map]
      refine List.map_congr_left fun pieces _ => ?_
      simp only [Function.comp_apply, Prod.map, id, sum_degree_joinItem, ← List.filterMap_append,
        foldr_insertAfter_joinItem]
      rw [← map_filter_joinItem T fun x hx => by rw [hx]; rfl]

end Item

theorem glueItem_eq (g₀ : List (PairItem α β γ)) (x : PairItem α β γ) :
    glueItem g₀ x = (joinItem (g₀.filterMap openInIndex) x).bind lowerItem := by
  rcases x with _ | _ | (_ | _) | _ | (_ | _) | (_ | _) | (_ | o)
  iterate 10 rfl
  rw [glueItem, joinItem]
  cases (g₀.filterMap openInIndex).lookup (.inr o) <;> rfl

/-- **The open boundaries may be glued first.** -/
theorem glueTerms_eq_joinOpen (d : ℤ) (l : CellList α β) (r : CellList β γ) :
    glueTerms d l r =
      ((List.finRange β.numClosed).foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c))
        [(0, joinOpen (pairList l r))]).map fun t => (t.1, t.2.filterMap lowerItem) := by
  set f := Prod.map (id : ℤ → ℤ)
    (List.filterMap (joinItem ((pairList l r).filterMap openInIndex))) with hf
  have key (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))) :
      cs.foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c)) (ts.map f) =
        (cs.foldl (fun ts c => ts.flatMap (glueClosed d (pairList l r) c)) ts).map f := by
    induction cs generalizing ts with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl_cons, List.foldl_cons, ← ih, List.flatMap_map, List.map_flatMap]
      simp only [hf, glueClosed_joinItem]
  have h := key (List.finRange β.numClosed) [(0, pairList l r)]
  rw [List.map_singleton, hf, Prod.map, ← joinOpen_eq] at h
  dsimp only [id] at h
  rw [h, List.map_map]
  exact List.map_congr_left fun t _ => by simp [List.filterMap_filterMap, glueItem_eq]

attribute [eqns glueTerms_eq_joinOpen] ChainFactorization.CellList.glueTerms

end Supplements.CellularGluing
