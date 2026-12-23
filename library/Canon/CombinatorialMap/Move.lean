import Canon.CombinatorialMap.Basic

/-!
# Elementary moves between cell decompositions of a surface

Two cell decompositions of a closed oriented surface are joined by a finite chain of two
elementary moves and their inverses. The move M1 erases a vertex of valency two and makes one
edge of the two edges that met there. The move M2 erases an edge that has two different faces on
its two sides and makes one face of them. Neither changes the surface.

For combinatorial maps a move is a relation between a map `M` with darts `D` and a map `M'`
with darts `D'`, with a function `ι : D' → D` that names each dart of `M'` as the dart of `M`
that it was before the move.

## Main definitions

* `CombinatorialMapB.IsEdgeErasure M M' ι d`: `M'` is `M` with the edge of the dart `d` erased.
* `CombinatorialMapB.IsVertexErasure M M' ι d`: `M'` is `M` with the vertex of the dart `d`
  erased.
-/

universe u

namespace CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']

/-- The move M2 between cell decompositions of a surface, for combinatorial maps: `M'` is the
map `M` with the edge of the dart `d` erased, and `ι` sends each dart of `M'` to the dart of `M`
that it is.

The erased edge is regular, that is, its two ends are at two different vertices, and it has two
different faces on its two sides. The darts of `M'` are the darts of `M` other than `d` and
`flip d`. The two ends of an edge of `M'` are the two ends of that edge in `M`. The next dart of
`M'` around a vertex is the next dart of `M` around that vertex that is not erased: the first
of `rot x`, `rot (rot x)`, … outside the erased edge. Each end of the erased edge keeps a dart,
so that no vertex is erased with the edge. The two faces at the erased edge become one face of
`M'`, and the other cells are as in `M`.

See more: kirillov-string-net-turaev-viro p.12 ; kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: a map is drawn on the surface, so the move is the relation between the two maps and ι the identification of their darts; as in Balsam and Kirillov, the erased edge is regular, so a loop is never erased. -/
structure IsEdgeErasure (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) (d : D) : Prop where
  vert_ne : M.vert d ≠ M.vert (M.flip d)
  face_ne : M.face d ≠ M.face (M.flip d)
  injective : Function.Injective ι
  range_eq : Set.range ι = {d, M.flip d}ᶜ
  flip_apply : ∀ x, ι (M'.flip x) = M.flip (ι x)
  rot_apply : ∀ x, ∃ n : ℕ, ι (M'.rot x) = M.rot^[n + 1] (ι x) ∧
    ∀ m < n, M.rot^[m + 1] (ι x) ∈ ({d, M.flip d} : Set D)

/-- The move M1 between cell decompositions of a surface, for combinatorial maps: `M'` is the
map `M` with the vertex of the dart `d` erased, and `ι` sends each dart of `M'` to the dart of
`M` that it is.

The erased vertex has valency two: its darts are `d` and `rot d`, two darts, and they belong
to two different edges. The darts of `M'` are the darts of `M` other than these two. The
other ends `flip d` and `flip (rot d)` of the two edges are the two ends of one edge of `M'`,
and every other edge of `M'` has the two ends that it has in `M`. The next dart of `M'` around
a vertex is the next dart of `M`. The faces are as in `M`, each with two sides made one where
it met the erased vertex.

See more: kirillov-string-net-turaev-viro p.12 ; kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: a map is drawn on the surface, so the move is the relation between the two maps and ι the identification of their darts. The two faces at the erased vertex may be one face. -/
structure IsVertexErasure (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) (d : D) : Prop where
  rot_rot : M.rot (M.rot d) = d
  rot_ne : M.rot d ≠ d
  rot_ne_flip : M.rot d ≠ M.flip d
  injective : Function.Injective ι
  range_eq : Set.range ι = {d, M.rot d}ᶜ
  rot_apply : ∀ x, ι (M'.rot x) = M.rot (ι x)
  flip_apply : ∀ x, ι x ≠ M.flip d → ι x ≠ M.flip (M.rot d) → ι (M'.flip x) = M.flip (ι x)
  flip_apply_flip : ∀ x, ι x = M.flip d → ι (M'.flip x) = M.flip (M.rot d)

end CombinatorialMapB
