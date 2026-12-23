/-
Trees on decorated spheres and the circles around them.
-/
import Canon.Lemmas.Supplements.RTDefect.Shortcuts

/-!
# Trees on decorated spheres and the circles around them

The edges that leave an induced tree of a triangulated sphere form one cycle around the tree.  If
they are cut, the new vertices are a circle of edges in the regions.  It meets the walls exactly at
the edges in walls that leave the tree.

## Main definitions

* `DefectTQFT.RTDefect.IsInducedTree S T`: induced trees.
* `DefectTQFT.RTDefect.IsContour S T c`: the edges `c` around a tree.
* `DefectTQFT.RTDefect.IsRing S S' c m`: the edges `c` are cut at the vertices `m`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Trees

variable {L : Fin 4 → Type u} (S : StratifiedComplex L 1)

/-- The vertices `T` form an induced tree: it grows from one vertex, leaf by leaf. -/
inductive IsInducedTree : List ℕ → Prop
  | single {v : ℕ} (hv : v ∈ S.vertices) : IsInducedTree [v]
  | cons {w a : ℕ} {T : List ℕ} (h : IsInducedTree T) (hw : w ∉ T) (ha : a ∈ T)
      (haw : {a, w} ∈ S.faces) (hu : ∀ b ∈ T, {b, w} ∈ S.faces → b = a) : IsInducedTree (w :: T)

/-- Two edges in one triangle, one after the other on a way around their first ends, which are on
the left. -/
def IsNext (e e' : ℕ × ℕ) : Prop :=
  e.1 = e'.1 ∧ IsTri S 1 e.1 e.2 e'.2 ∨ e.2 = e'.2 ∧ IsTri S 1 e.1 e.2 e'.1

/-- The edges `c` from `T` to other vertices, in their order around `T`. -/
structure IsContour (T : List ℕ) (c : List (ℕ × ℕ)) : Prop where
  nodup : c.Nodup
  mem_iff : ∀ e, e ∈ c ↔ e.1 ∈ T ∧ e.2 ∉ T ∧ {e.1, e.2} ∈ S.faces
  chain : Cycle.Chain (IsNext S) (c : Cycle (ℕ × ℕ))

end Trees

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The complex `S'` is `S` with the edges `c` cut at the vertices `m`, one after the other. -/
structure IsRing (S S' : StratifiedComplex (HigherLabel P E) 1) (c : List (ℕ × ℕ))
    (m : ℕ × ℕ → ℕ) : Prop where
  /-- No other edges are cut. -/
  isEdgeCut : Relation.ReflTransGen (IsEdgeCut {s | ∀ e ∈ c, s ≠ {e.1, e.2}}) S S'
  notMem : ∀ e ∈ c, m e ∉ S.vertices
  injOn : Set.InjOn m {e | e ∈ c}
  mem_vertices_iff : ∀ v, v ∈ S'.vertices ↔ v ∈ S.vertices ∨ ∃ e ∈ c, m e = v
  /-- The edges of `c` are no edges any more. -/
  notMem_faces : ∀ e ∈ c, {e.1, e.2} ∉ S'.faces
  /-- The other edges between old vertices remain, and there are no new ones. -/
  label_pair : ∀ u ∈ S.vertices, ∀ v ∈ S.vertices, (∀ e ∈ c, ({u, v} : Finset ℕ) ≠ {e.1, e.2}) →
    S'.label {u, v} = S.label {u, v}
  /-- The two halves of an edge. -/
  label_new : ∀ e ∈ c, S'.label {m e} = S.label {e.1, e.2} ∧
    S'.label {e.1, m e} = S.label {e.1, e.2} ∧ S'.label {m e, e.2} = S.label {e.1, e.2}
  /-- If it lies in a wall, they have its direction. -/
  isInward_iff : ∀ e ∈ c, IsWallEdge S e.1 e.2 → (IsInward S' (m e) e.1 ↔ IsInward S e.2 e.1) ∧
    (IsInward S' (m e) e.2 ↔ IsInward S e.1 e.2)
  isWallEdge_iff : ∀ e ∈ c, ∀ u, IsWallEdge S' (m e) u ↔
    (u = e.1 ∨ u = e.2) ∧ IsWallEdge S e.1 e.2
  /-- The new vertices on neighbouring edges are joined. -/
  triangle_mem : ∀ e e', [e, e'] <:+: c →
    {m e, m e', e'.1} ∈ S'.faces ∧ {m e, m e', e'.2} ∈ S'.faces
  exists_region : ∀ e e', [e, e'] <:+: c → (∃ r, S'.label {m e, m e'} = some ⟨3, r⟩) ∧
    (e.1 = e'.1 → ∃ r, S'.label {m e, e'.2} = some ⟨3, r⟩)
  /-- At a new vertex in a wall the edge to the next one points to the side of the wall on which one
  meets the first end of the edge before the second one. -/
  exists_isStar : ∀ e e', [e, e'] <:+: c → IsWallEdge S e.1 e.2 →
    ∃ l, IsStar S' (m e) (m e' :: l) ∧ onWalls S' (m e) l = [e.1, e.2]
  /-- The last new vertex and the first one. -/
  isTri : ∀ e ∈ c.head?, ∀ e' ∈ c.getLast?, e.1 = e'.1 → IsTri S 1 e.1 e'.2 e.2 →
    IsTri S' 1 e.1 (m e') (m e)
  /-- Tangent vectors along the edges that are cut. -/
  isTangentOf : ∀ (I : Finset ι) (X : StrandLabel P E I) (ε : ℤˣ), ∀ e ∈ c,
    (IsTangentOf S X ε e.1 e.2 → IsTangentOf S' X ε e.1 (m e)) ∧
      (IsTangentOf S X ε e.2 e.1 → IsTangentOf S' X ε e.2 (m e))
  /-- The other tangent vectors. -/
  isTangentOf_of_ne : ∀ (I : Finset ι) (X : StrandLabel P E I) (ε : ℤˣ) (p v : ℕ),
    (∀ e ∈ c, ({p, v} : Finset ℕ) ≠ {e.1, e.2}) → IsTangentOf S X ε p v → IsTangentOf S' X ε p v

end DefectTQFT.RTDefect

end
