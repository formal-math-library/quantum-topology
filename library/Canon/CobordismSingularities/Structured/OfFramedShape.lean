import Canon.CobordismSingularities.Structured.Bord

/-!
# The structured shape of a framed shape

A framed shape is a structured one: a set of labels is a space with the discrete topology, with
the trivial bundle of its rank.  The frame-free form of a link keeps of each point and vector the
parts in `ℝ^∞`, the radial component and the frame of the stratum beneath; the wall along a
stratum is the product of the stratum with the link, embedded in complementary coordinates, as
`SingularityShape.coneGraph` has it.

## Main definitions

* `CobordismSingularities.StratumBundle.ofLabels r L`: the trivial bundle over labels `L`.
* `CobordismSingularities.productPoint k i`: the point and vector of a wall that is a product.
* `CobordismSingularities.SingularityShape.toStructured X`: the structured shape of a framed one.
* `CobordismSingularities.SingularityShape.productWalls`: the walls of a framed bordism.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

/-- The trivial bundle of rank `r` over a set of labels with the discrete topology, with the inner
product of `ℝ^r`. -/
noncomputable abbrev StratumBundle.ofLabels (r : ℕ) (L : Type) : StratumBundle r where
  Base := WithDiscreteTopology L
  Fiber := Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin r))

/-- The point and body vector of the product of a point and vector `s` of a stratum of
codimension `i + 1` with a point and vector `e` of a link: `e` moved among the coordinates that
are free at the stratum, plus `s`. -/
noncomputable def productPoint (k i : ℕ) (s e : PointVector) : PointVector :=
  (linkEmb k i e.1 + s.1, linkEmb k i e.2 + s.2)

namespace SingularityShape

variable {n k : ℕ} (X : SingularityShape n k)

/-- The structured shape of a framed shape: discrete spaces of labels, trivial bundles, the image
of a radial component `b` and a vector `v` at a point and vector of a link that of the vector of
the link with box component `linkDirection n i b v`, and inside the links the product walls. -/
noncomputable def toStructured : StructuredShape n k :=
  ⟨fun j => StratumBundle.ofLabels (n - (j : ℕ)) (X.Label j),
    fun i j => {q | ∃ z ∈ X.link i q.1.2.2.proj.ofTopology j, (z.1.1.1, z.1.2.1) = q.1.1 ∧
      z.1.2.2 = linkDirection n i q.1.2.1 q.1.2.2.snd ∧ z.2 = q.2},
    fun i i' j => {w | ∃ zS ∈ X.link i w.1.1.1.ofTopology i'.succ,
      (zS.1.1.1, zS.1.2.1) = w.1.1.2 ∧
      ∃ zE ∈ X.link (i'.castLE i.isLt.le) zS.2.proj.ofTopology j, (zE.1.1.1, zE.1.2.1) = w.1.2 ∧
        w.2 = productPoint i i' w.1.1.2 w.1.2}⟩

/-- The identifications of the walls of a bordism of a framed shape: the products of the strata
with the links. -/
noncomputable def productWalls {l m : ℕ} (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) : Set (WallGraph n l) :=
  (fun p : FamilyVector n l × PointVector =>
      (p, productPoint k i (p.1.1.1, p.1.2.1) p.2)) '' X.toStructured.wallDomain i j (G i.succ β)

end SingularityShape

end CobordismSingularities
