import Canon.Bordism.Basic
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.SignedChain
import Canon.Manifold.FundamentalCycle
import Canon.Triangulation.Simplex

/-!
# Ordered triangulations of closed oriented manifolds and of bordisms

A triangulation numbers its vertices, so it is a triangulation with a total order.  For an
oriented manifold it comes with the signs that compare the vertex order of each top simplex with
the orientation.  A triangulation of a bordism restricts to given ordered triangulations of the
two ends, which it meets through maps of vertices that keep the order.

## Main definitions

* `DefectTQFT.OrderedTriangulation`: a triangulation with total order of a closed oriented
  manifold.
* `DefectTQFT.BordismTriangulation`: a triangulation with total order of a bordism that restricts
  to given ones of the source and of the target.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ}

/-- A triangulation with total order of the closed oriented `m`-manifold `X`: a triangulation, whose
vertices are numbered and so totally ordered, that is smooth on each closed simplex, with the sign
of each top simplex, `1` exactly when the order of its vertices agrees with the orientation of `X`:
when the edge vectors from its first vertex to the others, in this order, are a positive basis of
the tangent spaces of `X`
(`DefectTQFT.OrderedTriangulation.exists_edgeBasis_sign_eq_one_iff`).  The structure says it by
asking that the signed sum of the ordered top simplices is a fundamental cycle.  So the sign of a
top simplex is that of the basis of its edge vectors from the first vertex:
`TriangulationB.IsOfClass.sign_eq_of_frame`.  The signs are no further data: a triangulation of
class `C¹` with numbered vertices has exactly one such family
(`DefectTQFT.OrderedTriangulation.existsUnique_toTriangulation_eq_iff`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.41
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
Convention: smooth triangulations are taken as in Munkres, Def. 8.3, which is stated for every class C^r, r ≥ 1, with an extension and injective differential on each closed simplex; the class is r = 1, so every C^∞ triangulation is one; the order is that of the numbers of the vertices. -/
structure OrderedTriangulation (X : BordismB.ClosedOrientedManifold m) where
  /-- The triangulation, with numbered vertices. -/
  toTriangulation : TriangulationB X.carrier
  /-- The triangulation is of class `C¹` on each closed simplex. -/
  isOfClass : toTriangulation.IsOfClass (𝓡 m) 1
  /-- The sign of each top simplex. -/
  sign : toTriangulation.Simplex m → ℤˣ
  /-- The signs are those of the orientation. -/
  isFundamentalCycle :
    Manifold.IsFundamentalCycle X.orientation (toTriangulation.signedChain sign)

/-- A triangulation with total order of the bordism `W` that restricts to the ordered triangulations
`τ₁` of its source and `τ₂` of its target: the vertices of `τ₁` and of `τ₂` are vertices of it, in
the same order, their simplices are simplices of it, and at the boundary its homeomorphism is that
of `τ₁` or `τ₂` followed by the collar at height zero. The signs compare the order of the vertices
with the orientation of `W` as they do for `τ₁` and `τ₂`
(`DefectTQFT.BordismTriangulation.sign_eq_one_iff_edgeBasis`). For all `τ₁` and `τ₂` there is one
(`DefectTQFT.exists_bordismTriangulation`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.49
Convention: smoothness as in Munkres, Def. 8.3, in class C¹ as for the ends, so every C^∞ triangulation extending those of the ends is one; vertices of the two ends need only keep their own order. -/
structure BordismTriangulation {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y)
    (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y) where
  /-- The triangulation, with numbered vertices. -/
  toTriangulation : TriangulationB W.carrier
  /-- The triangulation is of class `C¹` on each closed simplex. -/
  isOfClass : toTriangulation.IsOfClass (𝓡∂ (m + 1)) 1
  /-- The sign of each top simplex. -/
  sign : toTriangulation.Simplex (m + 1) → ℤˣ
  /-- The signs are those of the orientation. -/
  isFundamentalCycle :
    Manifold.IsFundamentalCycle W.orientation (toTriangulation.signedChain sign)
  /-- The vertices of the source. -/
  inVertex : Fin τ₁.toTriangulation.numVertices → Fin toTriangulation.numVertices
  /-- The vertices of the target. -/
  outVertex : Fin τ₂.toTriangulation.numVertices → Fin toTriangulation.numVertices
  /-- The order of the source is kept. -/
  strictMono_inVertex : StrictMono inVertex
  /-- The order of the target is kept. -/
  strictMono_outVertex : StrictMono outVertex
  /-- The simplices of the source are simplices of the bordism. -/
  inVertex_mem : ∀ s ∈ τ₁.toTriangulation.faces, s.image inVertex ∈ toTriangulation.faces
  /-- The simplices of the target are simplices of the bordism. -/
  outVertex_mem : ∀ s ∈ τ₂.toTriangulation.faces, s.image outVertex ∈ toTriangulation.faces
  /-- At the incoming boundary the triangulation is that of the source. -/
  inVertex_apply : ∀ (y : τ₁.toTriangulation.complex.stdRealization)
    (y' : toTriangulation.complex.stdRealization) (t : EuclideanHalfSpace 1), t.1 0 = 0 →
    (∀ v, (y' : Fin toTriangulation.numVertices → ℝ) (inVertex v) =
      (y : Fin τ₁.toTriangulation.numVertices → ℝ) v) →
    toTriangulation.toHomeomorph y' = W.inCollar (t, τ₁.toTriangulation.toHomeomorph y)
  /-- At the outgoing boundary the triangulation is that of the target. -/
  outVertex_apply : ∀ (y : τ₂.toTriangulation.complex.stdRealization)
    (y' : toTriangulation.complex.stdRealization) (t : EuclideanHalfSpace 1), t.1 0 = 0 →
    (∀ v, (y' : Fin toTriangulation.numVertices → ℝ) (outVertex v) =
      (y : Fin τ₂.toTriangulation.numVertices → ℝ) v) →
    toTriangulation.toHomeomorph y' = W.outCollar (t, τ₂.toTriangulation.toHomeomorph y)

end DefectTQFT
