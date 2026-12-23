import Canon.CobordismSingularities.Structured.Smoothing
import Canon.CobordismSingularities.Structured.Suspension

/-!
# The graphs of a product of a bordism with smoothed fibres

For a datum `X` of length `k + 1` let `d = n - (k + 1)`.  A family of bordisms of dimension
`d + 1` in the last `d + 1` directions and a smoothing of the fibres over a family of frames of
the bundle of the greatest codimension give graphs in `ℝ^∞ × ℝ^n`: a point is a point of the
bordism at the slots plus a moved point of the fibre, over the time `1/2` of the first `k`
directions.  With a free boundary, framed by the frames, the boundary gives the new stratum and
the moved fibres give the identifications of its wall.

That these graphs form bordisms with singularities is proved in
`Canon.Lemmas.CobordismSingularities.Structured.Product`; the maps that they give are in
`Canon.CobordismSingularities.Structured.Product`.

## Main definitions

* `CobordismSingularities.productVector`: a vector of a bordism plus a moved vector of a fibre.
* `CobordismSingularities.productIntervals`: the intervals of a product.
* `CobordismSingularities.StructuredSingularityDatum.productStrata`, `.productWalls`: the product
  with a bordism without boundary.
* `CobordismSingularities.StructuredSingularityDatum.productBdryStrata`, `.productBdryWalls`: the
  product with a bordism with free boundary.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n k l : ℕ}

/-- Times in the last directions completed by the value `c` in the first `k`. -/
def lastTimes (n k : ℕ) (c : ℝ) (t : Fin (n - (k + 1) + 1) → ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < k then c else t ⟨(i : ℕ) - k, by omega⟩

/-- A vector `q` of a family of bordisms in the last directions, put in place by `slot`, plus a
vector `p` of a fibre: at the time `1/2` of the first `k` directions, with no component there. -/
noncomputable def productVector (slot : (ℕ → ℝ) → ℕ → ℝ)
    (q : FamilyVector (n - (k + 1) + 1) l) (p : PointVector) : FamilyVector n l :=
  ((slot q.1.1 + p.1, (lastTimes n k (1 / 2) q.1.2.1, q.1.2.2)),
    (slot q.2.1 + p.2, lastTimes n k 0 q.2.2))

/-- The intervals of a product: selected along `φ` from those of a link in the first `k`
directions, those of the bordism in the others. -/
noncomputable def productIntervals (h : k + (n - (k + 1) + 1) = n) {c : Fin n → SimplexCategory}
    (φ : c ⟶ morphismIndex n k)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h p)).len l) (i : Fin n) :
    IntSimplex (c i).len l :=
  if hi : (i : ℕ) < k then (StructuredSingularityDatum.linkIntervalsOver n k l i).reindex (φ i).toOrderHom
  else (I ⟨(i : ℕ) - k, by omega⟩).reindex
    (eqToHom (congrArg c (Fin.ext (show (i : ℕ) = k + ((i : ℕ) - k) by omega) :
      i = lastDirection h ⟨(i : ℕ) - k, by omega⟩))).toOrderHom

/-- The first vectors of a framing and the last component, along the radial direction. -/
noncomputable def splitLast {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (v (Fin.last d), WithLp.toLp 2 fun p => v p.castSucc)

namespace StructuredSingularityDatum

/-- For a datum of length `k + 1` the first `k` directions and the last `d + 1`,
`d = n - (k + 1)`, are all of them. -/
theorem length_eq (X : StructuredSingularityDatum n (k + 1)) : k + (n - (k + 1) + 1) = n := by
  have := X.length_le
  omega

variable (X : StructuredSingularityDatum n (k + 1)) {L : Type} {m : ℕ}
  (α : ExtSimplex l → X.TopFrame) (S : SmoothingGraph k l)

/-- The stratum `j` of the product of a framed family `G` with the fibres along `α`, the family
put in place by `slot` and the moved fibres by `lift`: a vector of the family with framing
components `v` and `b`, the last, and a vector of a fibre have the value that the fibre gives at
the radial component `b` and the vector of frame coordinates `v`. -/
def productStratum (slot lift : (ℕ → ℝ) → ℕ → ℝ)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) : Set (X.below.toStructuredShape.Graph j l) :=
  {z | ∃ zN ∈ G, ∃ e p : PointVector, ((zN.1.1.2.2, e), p) ∈ S j ∧
    z.1 = productVector slot zN.1 (lift p.1, lift p.2) ∧
    ((e, ((splitLast zN.2.snd).1, (⟨(α zN.1.1.2.2).proj,
      (α zN.1.1.2.2).basis.repr.symm (splitLast zN.2.snd).2⟩ : X.topBundle.Total))), z.2) ∈
        X.link (Fin.last k) j}

/-- The identification of the wall of codimension `i + 1 ≤ k` with the stratum `j` of the links in
the product: the one inside the fibres, moved. -/
def productWall (slot lift : (ℕ → ℝ) → ℕ → ℝ) (G : Set (FamilyVector (n - (k + 1) + 1) l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set (WallGraph n l) :=
  {w | ∃ q ∈ G, ∃ eS pS e p : PointVector, ((q.1.2.2, eS), pS) ∈ S i.succ ∧
    ((((α q.1.2.2).proj, eS), w.1.2), e) ∈ X.linkWall (Fin.last k) i j ∧
    ((q.1.2.2, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
    w.1.1 = productVector slot q (lift pS.1, lift pS.2) ∧
    w.2 = (slot q.1.1 + lift p.1, slot q.2.1 + lift p.2)}

/-- The strata of the product of an `m`-tuple of framed families with the fibres along `α`. -/
def productStrata
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (j : Fin (k + 1)) (β : Fin m) : Set (X.below.toStructuredShape.Graph j l) :=
  X.productStratum α S (bodySlotEmb k) id (G β) j

/-- The identifications of the walls of the product. -/
def productWalls
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) : Set (WallGraph n l) :=
  X.productWall α S (bodySlotEmb k) id ((fun z => z.1) '' G β) i j

variable {L₁ : Type}

/-- The stratum of the greatest codimension of a product with free boundary: the free boundary
`H`, framed by the frames. -/
def productTop
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L₁ (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    Set (X.toStructuredShape.Graph (Fin.last (k + 1)) l) :=
  {z | ∃ zS ∈ H, z.1 = productVector (wallSlotEmb k) zS.1 0 ∧
    z.2 = (⟨(α zS.1.1.2.2).proj, (α zS.1.1.2.2).basis.repr.symm zS.2.snd⟩ : X.topBundle.Total)}

/-- The identification of the wall along the free boundary with the stratum `j` of the fibres. -/
def productTopWall (H : Set (FamilyVector (n - (k + 1) + 1) l)) (j : Fin (k + 1)) :
    Set (WallGraph n l) :=
  {w | ∃ q ∈ H, ∃ p : PointVector, ((q.1.2.2, w.1.2), p) ∈ S j ∧
    w.1.1 = productVector (wallSlotEmb k) q 0 ∧
    w.2 = (wallSlotEmb k q.1.1 + shiftInf 0 p.1, wallSlotEmb k q.2.1 + shiftInf 0 p.2)}

/-- The strata of the product of an `m`-tuple of manifolds with free boundary with the fibres
along `α`: the strata of the fibres times the manifolds `G`, and the boundaries `H`. -/
def productBdryStrata
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (H : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L₁ (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    ∀ j : Fin (k + 2), Fin m → Set (X.toStructuredShape.Graph j l) :=
  Fin.lastCases (fun β => X.productTop α (H β)) fun j β =>
    X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G β) j

/-- The identifications of the walls of the product with free boundary. -/
def productBdryWalls
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l))
    (H : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L₁ (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l)) :
    ∀ (i : Fin (k + 1)) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l) :=
  Fin.lastCases (fun j β => productTopWall S ((fun z => z.1) '' H β) j) fun i j β =>
    X.productWall α S (wallSlotEmb k) (shiftInf 0) ((fun z => z.1) '' G β) i j

end StructuredSingularityDatum

end CobordismSingularities
