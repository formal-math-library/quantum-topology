/-
Ideal triangulations of fundamental shadow link complements that split the regular octahedra.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Topology.Knot.FundamentalShadowLink
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Octahedral splittings

With its edges removed, each of the two truncated tetrahedra of a block of a fundamental shadow
link is a regular ideal octahedron: its ideal vertices are the six strands, its faces the four
truncation triangles and the four hexagons.  A diagonal joining two opposite ideal vertices cuts
it into four ideal tetrahedra of angles `π/2, π/4, π/4`.

## Main definitions

* `FundamentalShadowLink.IsOctahedralSplitting`: such triangulations with their shapes.
-/

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g) {M : Type*} [TopologicalSpace M]

/-- The three strands at a corner of the truncated tetrahedron. -/
def strandsAt (i : Fin 4) : Finset (Fin 6) :=
  (Finset.univ.erase i).image (strandBetween i)

/-- The layer beyond the truncation triangle at an end, as in `FundamentalShadowLink.Glued`. -/
def layerAcross (e : Fin g × Fin 4) (l : Bool) : Bool :=
  if Equiv.Perm.sign (D.gluing e) = 1 then !l else l

/-- The equator of the octahedron cut along the diagonal `d`, `d + 3`, in cyclic order. -/
def equator (d : Fin 6) : Fin 4 → Fin 6 :=
  ![d + 1, d + 2, d + 4, d + 5]

/-- The shape of a tetrahedron with right angle at its edges with parameter `z` (`j = 0`),
`1/(1 - z)` (`j = 1`) or `1 - 1/z` (`j = 2`) and angles `π/4` at the others. -/
def rightAngleShape : Fin 3 → ℂ :=
  ![Complex.I, 1 + Complex.I, (1 + Complex.I) / 2]

/-- The triangulation `T` **splits every octahedron into four ideal tetrahedra around a diagonal**
and `z` are their shapes.  For every choice of the diagonals there is such a triangulation, only one
up to isomorphism, and it triangulates the complement of the link, by
`FundamentalShadowLink.exists_isOctahedralSplitting`.  The shapes are those of a complete hyperbolic
structure of finite volume on this complement
(`FundamentalShadowLink.exists_developingHolonomy_of_isOctahedralSplitting`).  All vertices are
ideal and the numberings of the vertices give one orientation.  The four tetrahedra `(v, l, k)` of
the layer `l` of the block `v` have as vertices the ends `d`, `d + 3` of the diagonal and two
neighbours on the equator; across a side that contains the diagonal is the next tetrahedron of the
octahedron, across a hexagon the other layer of the block, across a truncation triangle the block at
the other end; and the diagonal has parameter `i`, the other edges angle `π/4`.

See more: costantino-6j-hyperbolic-volume p.6
Convention: the numbering of the vertices of every tetrahedron, hence the pair of edges with parameter `z`, is free; the shapes are those of positively oriented regular octahedra, `i`, `1 + i` or `(1 + i)/2` as the parameter of the diagonal is `z`, `1/(1 - z)` or `1 - 1/z`. -/
def IsOctahedralSplitting (T : TuraevViro.GluedTetrahedra M) (z : T.Tet → ℂ) : Prop :=
  T.IsOrientedIdeal ∧ ∃ (octa : T.Tet ≃ (Fin g × Bool) × Fin 4) (d : Fin g × Bool → Fin 3)
    (vert : T.Tet → Fin 4 → Fin 6),
    ∀ t, Function.Injective (vert t) ∧
      let v := (octa t).1.1
      let l := (octa t).1.2
      let p : Fin 6 := Fin.castLE (by decide) (d (v, l))
      let k := (octa t).2
      Finset.univ.image (vert t) = {p, p + 3, equator p k, equator p (k + 1)} ∧
      (∀ a b (hab : a ≠ b), vert t a = p → vert t b = p + 3 →
        z t = rightAngleShape
          (TuraevViro.TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩)) ∧
      ∀ a,
        let t' := (T.neighbourSide t a).1
        let s := (Finset.univ.erase a).image (vert t)
        (vert t a ≠ p → vert t a ≠ p + 3 → (octa t').1 = (v, l) ∧
          ∀ b ≠ a, vert t' (T.gluingPerm t a b) = vert t b) ∧
        ((vert t a = p ∨ vert t a = p + 3) →
          (∀ i, s = strandsAt i →
            (octa t').1 = ((D.partner (v, i)).1, D.layerAcross (v, i) l) ∧
            ∀ b ≠ a, ∀ c ≠ i, vert t b = strandBetween i c →
              vert t' (T.gluingPerm t a b) =
                strandBetween (D.partner (v, i)).2 (D.gluing (v, i) c)) ∧
          ((∀ i, s ≠ strandsAt i) → (octa t').1 = (v, !l) ∧
            ∀ b ≠ a, vert t' (T.gluingPerm t a b) = vert t b))

end FundamentalShadowLink

end
