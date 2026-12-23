/-
Strong flattenings of 3-cycles labelled by elements of `PSL(2, ℂ)`.
-/
import Canon.RingTheory.KTheory.StrongFlattening
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Strong flattenings of labelled 3-cycles

Elements of `PSL(2, ℂ)` at the vertices of the tetrahedra of an ordered 3-cycle send a point `z` of
the sphere at infinity to the vertices of ideal tetrahedra.  Flattenings of these are a strong
flattening of the labelled cycle when their parities add up to zero along every closed normal path
and their log-parameters along every such path in the star of a vertex.

The shapes here come from the labels.  `FlattenedBloch.IsStrongFlattening` has the same conditions
for shapes of any origin.

## Main definitions

* `FurtherNotions.LabelledCycle`: ordered 3-cycles with labels in `PSL(2, ℂ)`.
* `FurtherNotions.LabelledCycle.idealVertex`: the vertices at infinity of its tetrahedra.
* `FurtherNotions.LabelledCycle.IsStrongFlattening`: strong flattenings.
-/

noncomputable section

open FlattenedBloch
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace FurtherNotions

/-- A **labelled 3-cycle**: an ordered gluing of tetrahedra with one of its orientations and an
element of `PSL(2, ℂ)` at each vertex of each tetrahedron.  The labels of a tetrahedron are four
different elements and matter only up to a common factor on the left: this is how the labels which
two tetrahedra give to a common triangle differ.

See more: neumann-extended-bloch-group p.10 -/
structure LabelledCycle extends OrderedGluing where
  /-- The sign of a tetrahedron, `1` when the order of its vertices gives the orientation. -/
  sign : Fin numTet → ℤ
  /-- The signs are those of an orientation. -/
  isOrientation : toOrderedGluing.IsOrientation sign
  /-- The labels at the vertices of the tetrahedra. -/
  label : Fin numTet → Fin 4 → PSL(2, ℂ)
  /-- The labels of a tetrahedron are different. -/
  label_injective : ∀ t, Function.Injective (label t)
  /-- The two tetrahedra at a triangle label it alike up to a factor on the left. -/
  exists_mul_label : ∀ f : Fin numTet × Fin 4, ∃ g : PSL(2, ℂ), ∀ k : Fin 3,
    g * label f.1 (f.2.succAbove k) = label (partner f).1 ((partner f).2.succAbove k)

namespace LabelledCycle

/-- The points `g₀ z`, `g₁ z`, `g₂ z`, `g₃ z` of the sphere at infinity to which the labels `gᵢ` of
the tetrahedron `t` send the point `z`. -/
def idealVertex (K : LabelledCycle) (z : ℙ ℂ (Fin 2 → ℂ)) (t : Fin K.numTet) (i : Fin 4) :
    OnePoint ℂ :=
  (OnePoint.equivProjectivization ℂ).symm (K.label t i • z)

open Classical in
/-- A **strong flattening of a labelled 3-cycle**, read at a point `z` at infinity which the labels
of each tetrahedron send to four different points.  The `k`-th passage `(t k, π k)` of a closed
normal path runs through the tetrahedron `t k` from the face opposite to the vertex `π k 2` to the
one opposite to `π k 3` and passes the edge between these two faces, from `π k 0` to `π k 1`.

See more: neumann-extended-bloch-group p.13
Convention: a normal path leaves each tetrahedron by another face than the one by which it entered, so that it passes an edge there; if it could turn back, passing none, some path would have parity one whatever the flattenings. -/
structure IsStrongFlattening (K : LabelledCycle) (z : ℙ ℂ (Fin 2 → ℂ))
    (F : Fin K.numTet → Flattening) : Prop where
  /-- The flattening of each tetrahedron is one of the cross-ratio of its vertices. -/
  shape_eq (t : Fin K.numTet) :
    ∃ h : Function.Injective (K.idealVertex z t), (F t).z = PreBloch.shape (K.idealVertex z t) h
  /-- The parity along every closed normal path is zero. -/
  parity_eq_zero {m : ℕ} (t : Fin m → Fin K.numTet) (π : Fin m → Equiv.Perm (Fin 4))
    (h : K.IsNormalPath fun k => (t k, π k 2, π k 3)) :
    ∑ k, (F (t k)).edgeParity (π k 0) (π k 1) = 0
  /-- The log-parameter around every edge is zero. -/
  edge_eq_zero (e : Fin K.numTet × Fin 4 × Fin 4) (h : e.2.1 < e.2.2) :
    ∑ e' with K.EdgeGlued e e', K.sign e'.1 • (F e'.1).edgeParam e'.2.1 e'.2.2 = 0
  /-- The log-parameter along every closed normal path in the star of a vertex is zero.  In the path
  this vertex is `π k 0`, and the edge passed counts with a further sign, `1` if it lies on the left
  as seen from the vertex and `-1` if on the right. -/
  star_eq_zero {m : ℕ} (t : Fin m → Fin K.numTet) (π : Fin m → Equiv.Perm (Fin 4))
    (h : K.IsLinkCurve (fun k => (t k, π k 2, π k 3)) fun k => π k 0) :
    ∑ k, (K.sign (t k) * Equiv.Perm.sign (π k)) • K.sign (t k) •
      (F (t k)).edgeParam (π k 0) (π k 1) = 0

end LabelledCycle

end FurtherNotions

end
