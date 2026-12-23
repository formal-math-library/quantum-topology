/-
Rows of vertices on decorated spheres and the order of their points on the walls.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Basic

/-!
# Rows on decorated spheres and their words on the walls

Two rows of vertices with the same ends are a circle on a decorated sphere.  Along every wall one
meets points of the rows, one after the other.

## Main definitions

* `DefectTQFT.RTDefect.IsAhead S M p q`: along a wall one comes from `p` to `q`.
* `DefectTQFT.RTDefect.HasWords S M f N`: walls with the same label have the same words.
* `DefectTQFT.RTDefect.IsRowed S left right row X`: two rows with strands at their points.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Words

variable {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (M : Set ℕ)

/-- In the direction of the wall one comes from the mark `p` to the mark `q`, past no other one. -/
def IsAhead (p q : ℕ) : Prop :=
  ∃ l, IsArc S M (p :: l ++ [q]) ∧ (p :: l ++ [q]).IsChain fun u v => IsInward S v u

/-- The list of marks `l` belongs to a closed wall. -/
def IsClosedWord (l : List ℕ) : Prop :=
  ∃ p ∈ l.head?, ∃ q ∈ l.getLast?, IsAhead S M q p

/-- The lists `N` consist of the marks in the walls, each of all marks in one wall, in their order.
Two walls with the same label have the same values of `f`, in the same order, if both are closed and
if both end at points of lines. -/
structure HasWords {α : Type*} (f : ℕ → α) (N : Set (List ℕ)) : Prop where
  nodup : ∀ l ∈ N, l.Nodup
  mem_iff : ∀ q, (∃ l ∈ N, q ∈ l) ↔ q ∈ M ∧ ∃ w, S.label {q} = some ⟨2, w⟩
  eq_of_mem : ∀ l ∈ N, ∀ l' ∈ N, ∀ q ∈ l, q ∈ l' → l = l'
  isChain : ∀ l ∈ N, l.IsChain (IsAhead S M)
  /-- A wall that is not closed begins and ends at points of lines. -/
  exists_line : ∀ l ∈ N, ¬ IsClosedWord S M l → (∀ p ∈ l.head?, ∃ a x, S.label {a} = some ⟨1, x⟩ ∧
    IsAhead S M a p) ∧ ∀ q ∈ l.getLast?, ∃ a x, S.label {a} = some ⟨1, x⟩ ∧ IsAhead S M q a
  /-- From a point of a line one comes along every wall to a mark in the wall. -/
  exists_isArc : ∀ a x u, S.label {a} = some ⟨1, x⟩ → IsWallEdge S a u →
    ∃ l q w, IsArc S M (l ++ [q]) ∧ [a, u] <+: l ++ [q] ∧ S.label {q} = some ⟨2, w⟩
  map_eq : ∀ l ∈ N, ∀ l' ∈ N, ∀ w, (∀ q ∈ l, S.label {q} = some ⟨2, w⟩) →
    (∀ q ∈ l', S.label {q} = some ⟨2, w⟩) → (IsClosedWord S M l ↔ IsClosedWord S M l') →
      l.map f = l'.map f

end Words

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}

/-- The upper row `row true` and the lower row `row false` of vertices are a circle with the ends
`left` and `right`.  At their vertices `v` in walls and on lines the strands `X v` end, with tangent
vectors along the rows. -/
structure IsRowed (S : StratifiedComplex (HigherLabel P E) 1) (left right : ℕ)
    (row : Bool → List ℕ) (X : ℕ → StrandLabel P E I) : Prop where
  isDefectSphere : IsDefectSphere (higherData P E).adjacency (i := 0) S
  nodup : (left :: right :: (row false ++ row true)).Nodup
  label_ends : ∀ v ∈ [left, right], ∃ c, S.label {v} = some ⟨3, c⟩
  isChain : ∀ b, (left :: row b ++ [right]).IsChain fun u v => ∃ c, S.label {u, v} = some ⟨3, c⟩
  isTangentOf : ∀ b p v, [p, v] <:+: row b ++ [right] → (∀ c, S.label {p} ≠ some ⟨3, c⟩) →
    IsTangentOf S (X p) (if b then 1 else -1) p v
  /-- All points of lines are in the rows. -/
  mem_row : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ row (decide (S.orient {v} = 1))
  /-- The points in the rows meet all walls. -/
  exists_mem : ∀ u w, IsWallEdge S u w → ∃ p b, p ∈ row b ∧ (∀ c, S.label {p} ≠ some ⟨3, c⟩) ∧
    Relation.ReflTransGen (IsWallEdge S) u p

/-- The points of lines and walls in two rows. -/
def rowMarks {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (row : Bool → List ℕ) : Set ℕ :=
  {v | (∃ b, v ∈ row b) ∧ ∀ c, S.label {v} ≠ some ⟨3, c⟩}

end DefectTQFT.RTDefect

end
