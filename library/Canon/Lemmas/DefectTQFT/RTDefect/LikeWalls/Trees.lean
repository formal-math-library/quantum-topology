/-
Two trees on a decorated sphere and the rows around them.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Words

/-!
# Two trees on a decorated sphere and the rows around them

A tree `A` on a decorated sphere meets every wall in one point and no line.  With the points of
lines as further leaves it is a tree `B`.  The lower row runs around `B` and the upper row around
`A`, inside the lower one.  The points of lines lie between them, and each of them is put into the
row of its sign.

## Main definitions

* `DefectTQFT.RTDefect.IsWallStep S u v`: neighbouring points in a wall.
* `DefectTQFT.RTDefect.IsTreePair S I A B`: the two trees.
* `DefectTQFT.RTDefect.HasRoom S A B a x y t`: room for the rows.
* `DefectTQFT.RTDefect.lowerRow`, `DefectTQFT.RTDefect.upperRow`: the rows.
* `DefectTQFT.RTDefect.AreRings S I A B a x y t S₁ c l S₂ d u`: the triangulations with the rows.
* `DefectTQFT.RTDefect.HasStrands S e m X`: the strands at the new vertices on walls.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

/-- Neighbouring points in a wall, none of them on a line. -/
def IsWallStep {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (u v : ℕ) : Prop :=
  IsWallEdge S u v ∧ (∃ w, S.label {u} = some ⟨2, w⟩) ∧ ∃ w, S.label {v} = some ⟨2, w⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The tree `A` meets every wall in one point, and `B` is `A` with all points of lines as leaves,
in the direction of their tangent vectors. -/
structure IsTreePair (S : StratifiedComplex (HigherLabel P E) 1) (I : Finset ι) (A B : List ℕ) :
    Prop where
  isDefectSphere : IsDefectSphere (higherData P E).adjacency (i := 0) S
  mem_regions : ∀ i, i ∈ I ↔ ∃ s, S.label s = some ⟨3, i⟩
  left : IsInducedTree S A
  right : IsInducedTree S B
  mem_iff : ∀ v, v ∈ B ↔ v ∈ A ∨ ∃ x, S.label {v} = some ⟨1, x⟩
  notMem : ∀ v ∈ A, ∀ x, S.label {v} ≠ some ⟨1, x⟩
  not_isWallEdge : ∀ u ∈ B, ∀ v ∈ B, ¬ IsWallEdge S u v
  exists_mem : ∀ u w, S.label {u} = some ⟨2, w⟩ →
    ∃ z ∈ A, Relation.ReflTransGen (IsWallStep S) u z
  eq_of_mem : ∀ z ∈ A, ∀ z' ∈ A, (∃ w, S.label {z} = some ⟨2, w⟩) →
    Relation.ReflTransGen (IsWallStep S) z z' → z = z'
  exists_region : ∃ a ∈ A, ∃ c, S.label {a} = some ⟨3, c⟩
  exists_leaf : ∀ p x, S.label {p} = some ⟨1, x⟩ → ∃ a ∈ A, (∃ c, S.label {a} = some ⟨3, c⟩) ∧
    (∀ b ∈ B, b ≠ p → ({p, b} ∈ S.faces ↔ b = a)) ∧ ∀ h : loopRegions x.region ⊆ I,
      IsTangentOf S (.inl ⟨x, h⟩ : StrandLabel P E I) (S.orient {p}) p a

/-- There is room for rows around the trees: from the edge to the tree on, a point `p` of a line has
two neighbours before all walls, the second one is `t p`, and at the vertex `a` of `A` there are two
neighbouring edges to `x` and `y` in a region, which do not lead to `B`. -/
structure HasRoom (S : StratifiedComplex (HigherLabel P E) 1) (A B : List ℕ) (a x y : ℕ)
    (t : ℕ → ℕ) : Prop where
  exists_isTri : ∀ p x, S.label {p} = some ⟨1, x⟩ → ∀ a ∈ A, {p, a} ∈ S.faces →
    ∃ z, IsTri S 1 p a z ∧ IsTri S 1 p z (t p) ∧ (∃ c, S.label {p, z} = some ⟨3, c⟩) ∧
      ∃ c, S.label {p, t p} = some ⟨3, c⟩
  mem_left : a ∈ A
  notMem_right : x ∉ B ∧ y ∉ B
  isTri : IsTri S 1 a x y
  exists_region_left : ∃ c, S.label {a, x} = some ⟨3, c⟩
  exists_region_right : ∃ c, S.label {a, y} = some ⟨3, c⟩

open Classical in
/-- The vertices `l e` on the edges `c` around a tree, and negative points of lines before the edges
to their neighbours `t`. -/
def lowerRow (S : StratifiedComplex (HigherLabel P E) 1) (t : ℕ → ℕ) (c : List (ℕ × ℕ))
    (l : ℕ × ℕ → ℕ) : List ℕ :=
  c.flatMap fun e => if (∃ x, S.label {e.1} = some ⟨1, x⟩) ∧ S.orient {e.1} ≠ 1 ∧ e.2 = t e.1 then
    [e.1, l e] else [l e]

open Classical in
/-- The vertices `u e` on the edges `d` around a tree, and positive points of lines before the edges
that lead to them. -/
def upperRow (S : StratifiedComplex (HigherLabel P E) 1) (d : List (ℕ × ℕ)) (u : ℕ × ℕ → ℕ) :
    List ℕ :=
  d.flatMap fun e => if (∃ x, S.label {e.2} = some ⟨1, x⟩) ∧ S.orient {e.2} = 1 then
    [e.2, u e] else [u e]

/-- Around the larger tree the edges `c` are cut at the vertices `l`, and then around the smaller
one the edges `d` at the vertices `u`.  The first and the last edges are at `a`. -/
structure AreRings (S : StratifiedComplex (HigherLabel P E) 1) (I : Finset ι) (A B : List ℕ)
    (a x y : ℕ) (t : ℕ → ℕ) (S₁ : StratifiedComplex (HigherLabel P E) 1) (c : List (ℕ × ℕ))
    (l : ℕ × ℕ → ℕ) (S₂ : StratifiedComplex (HigherLabel P E) 1) (d : List (ℕ × ℕ))
    (u : ℕ × ℕ → ℕ) : Prop extends IsTreePair S I A B, HasRoom S A B a x y t where
  lower_contour : IsContour S B ((a, y) :: c ++ [(a, x)])
  lower : IsRing S S₁ ((a, y) :: c ++ [(a, x)]) l
  upper_contour : IsContour S₁ A ((a, l (a, y)) :: d ++ [(a, l (a, x))])
  upper : IsRing S₁ S₂ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u

open Classical in
/-- The strands `X` at the vertices `m e` that cut the edges `e` around a tree, if these lie in
walls.  The sign is `1` if the wall runs into the tree. -/
def HasStrands {I : Finset ι} (S : StratifiedComplex (HigherLabel P E) 1) (c : List (ℕ × ℕ))
    (m : ℕ × ℕ → ℕ) (X : ℕ → StrandLabel P E I) : Prop :=
  ∀ e ∈ c, ∀ w, S.label {e.1, e.2} = some ⟨2, w⟩ →
    ∃ h h', X (m e) = .inr (⟨w, h, h'⟩, if IsInward S e.1 e.2 then 1 else -1)

end DefectTQFT.RTDefect

end
