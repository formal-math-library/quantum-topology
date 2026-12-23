/-
Fans of vertices of triangulated surfaces.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic

/-!
# Fans

A fan at a vertex of a triangulated surface carries the neighbours of the vertex to points of the
plane around the origin in such a way that the linear extension embeds the open star of the vertex.

## Main definitions

* `DefectTQFT.StratifiedComplex.fanMap`: the linear extension.
* `DefectTQFT.StratifiedComplex.IsFan`: fans.
* `DefectTQFT.StratifiedComplex.IsWallFace`, `DefectTQFT.StratifiedComplex.HasFullWalls`: the graph
  of the points and walls, and its fullness.
-/

open Topology

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} (S : StratifiedComplex L 1)

/-- The linear extension of a map of the vertices to the plane. -/
noncomputable def fanMap (z : ℕ → ℂ) (x : S.Space) : ℂ :=
  ∑ w ∈ S.vertexFinset, (x.1 w : ℂ) * z w

/-- The points `z w` of the plane are a fan at the vertex `v`: the linear extension embeds the open
star of `v` with `v` at the origin, preserving the orientation of the triangles. -/
structure IsFan (v : ℕ) (z : ℕ → ℂ) : Prop where
  apply_self : z v = 0
  isOpenEmbedding : IsOpenEmbedding fun x : {x : S.Space // 0 < x.1 v} => S.fanMap z x.1
  orient_mul_im_pos : ∀ a b, a < b → (S.link v).IsTop {a, b} →
    0 < (((S.link v).orient {a, b} : ℤ) : ℝ) * (starRingEnd ℂ (z a) * z b).im

/-- The simplex lies in a wall or is a point: its index is at most two. -/
def IsWallFace (s : Finset ℕ) : Prop :=
  ∃ y, S.label s = some y ∧ (y.1 : ℕ) ≤ 2

/-- The walls and points are a full subcomplex: a simplex whose vertices are in walls or points lies
in a wall. -/
def HasFullWalls : Prop :=
  ∀ s ∈ S.faces, (∀ v ∈ s, S.IsWallFace {v}) → S.IsWallFace s

end DefectTQFT.StratifiedComplex
