/-
Flattenings of glued tetrahedra.
-/
import Canon.RingTheory.KTheory.StrongFlattening

/-!
# Flattenings of glued tetrahedra

A flattening of an oriented ordered gluing with shapes of its tetrahedra chooses a flattening of
each shape such that the log-parameters around every edge add up to zero and the parities along
every closed normal path do. A strong flattening also has log-parameter zero along every closed
normal path in the link of a vertex.

## Main definitions

* `FurtherNotions.linkLogParam`: the log-parameter along a closed normal path in the link of a vertex.
* `FurtherNotions.IsFlattening`: flattenings of a gluing.
-/

noncomputable section

open FlattenedBloch

namespace FurtherNotions

/-- The log-parameter along a closed normal path `γ` in the link of a vertex of the gluing `K`,
oriented by the signs `ε`: the log-parameters of the tetrahedron edges passed are added, each with
the sign of its tetrahedron, and with `+` if the edge is on the left of the path as seen from the
vertex, `-` if it is on the right. With the tetrahedra placed in space, an edge counts with +
exactly if it is passed counterclockwise as viewed from the vertex:
`FurtherNotions.linkLogParam_eq_sum_sign`. A passage that returns by its entry triangle counts `0`. The
strong flattenings are the flattenings for which it vanishes along all these paths:
`GluingFlatteningSanity.isStrongFlattening_iff`.

See more: neumann-extended-bloch-group p.13
Convention: total: for passages that form no closed normal path in the star of a vertex it is the same sum; the corner `a k` at the vertex is given with each passage, as `K` may identify vertices of one tetrahedron. -/
def linkLogParam (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (F : Fin K.numTet → Flattening) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4) : ℂ :=
  ∑ k, OrderedGluing.cornerSign (ε (γ k).1) (a k) (γ k).2.1 (γ k).2.2 • ε (γ k).1 •
    (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2)

open Classical in
/-- The flattenings `F` of the tetrahedra of the gluing `K`, oriented by the signs `ε`, are a
**flattening of** `K` for the shapes `z`: they flatten these shapes, the log-parameter around each
edge of `K` is zero, and the parity along each closed normal path of `K` is zero. They are the
flattenings of these shapes with parity zero along every closed normal path in the glued space and
log-parameter zero along every one that just encircles an edge: `Checks.isFlattening_iff`.

See more: neumann-extended-bloch-group p.13 ; neumann-extended-bloch-group p.45
Convention: the two conditions at the cusps on the second page are not part of it; the shapes are given, on the first page by a labelling and a point at infinity, on the second by ideal simplices; a normal path leaves each tetrahedron by another triangle than it entered by. -/
def IsFlattening (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (z : Fin K.numTet → PreBloch.Shape)
    (F : Fin K.numTet → Flattening) : Prop :=
  K.IsOrientation ε ∧
  (∀ t, (F t).z = z t) ∧
  (∀ e : Fin K.numTet × Fin 4 × Fin 4, e.2.1 < e.2.2 →
    ∑ e' with K.EdgeGlued e e', ε e'.1 • (F e'.1).edgeParam e'.2.1 e'.2.2 = 0) ∧
  ∀ (m : ℕ) (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
    (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0

end FurtherNotions

end
