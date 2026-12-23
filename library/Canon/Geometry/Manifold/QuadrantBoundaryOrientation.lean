import Canon.Geometry.Manifold.Corners
import Canon.Geometry.Manifold.Bordism.Cobordism

/-!
# The boundary orientation of a manifold with corners

The orientation that an oriented manifold with corners, charted over a quadrant, induces along a
map to its boundary.

## Main definitions

* `TangentOrientation.IsQuadrantBoundaryOrientation`: the orientations of the source of the map are
  the boundary orientations, an outward vector last.
-/

/-- For a map `ι` of an `m`-manifold `X` to the boundary of an oriented manifold with corners `V`
of dimension `m + 1`, the orientations `τ` of `X` are those induced on the boundary, an outward
vector last: a frame `e` of `X` is positive if and only if its image, completed by an outward
vector as the last entry, is positive.  A vector at a point of `V` is outward when none of the
coordinates that vanish at the point grows along it and one of them decreases. -/
def TangentOrientation.IsQuadrantBoundaryOrientation {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {m : ℕ} (I : ModelWithCorners ℝ E H) {V X : Type*}
    [TopologicalSpace V] [ChartedSpace (EuclideanQuadrant (m + 1)) V]
    [IsManifold (modelWithCornersEuclideanQuadrant (m + 1)) 1 V] [TopologicalSpace X]
    [ChartedSpace H X]
    (o : TangentOrientation (modelWithCornersEuclideanQuadrant (m + 1)) V (m + 1)) (ι : X → V)
    (τ : ∀ x : X, Orientation ℝ (TangentSpace I x) (Fin m)) : Prop :=
  ∀ x (c : Module.Basis (Fin (m + 1)) ℝ
    (TangentSpace (modelWithCornersEuclideanQuadrant (m + 1)) (ι x)))
    (e : Module.Basis (Fin m) ℝ (TangentSpace I x)),
    (∀ i, c i.castSucc = mfderiv I (modelWithCornersEuclideanQuadrant (m + 1)) ι x (e i)) →
      (∀ i, WithLp.ofLp (chartAt (EuclideanQuadrant (m + 1)) (ι x) (ι x)).val i = 0 →
        WithLp.ofLp (c (Fin.last m)) i ≤ 0) →
      (∃ i, WithLp.ofLp (chartAt (EuclideanQuadrant (m + 1)) (ι x) (ι x)).val i = 0 ∧
        WithLp.ofLp (c (Fin.last m)) i < 0) →
        (c.orientation = o.toFun (ι x) ↔ e.orientation = τ x)
