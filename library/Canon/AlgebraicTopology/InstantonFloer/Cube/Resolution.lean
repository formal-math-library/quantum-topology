/-
The cube of resolutions of disjoint balls in an oriented 3-manifold and its edge cobordisms.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.AlgebraicTopology.InstantonFloer.Singular.Gauge
import Canon.AlgebraicTopology.InstantonFloer.Singular.Reduced
import Canon.Knot.SaddleCobordism
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Manifold.ConeAnglePiMetric
import Canon.Manifold.OrientedManifold

/-!
# The cube of resolutions

The links of a cube of resolutions are subsets of an oriented 3-manifold, and the balls are named,
so that the cobordisms between the links, their completions and the metrics on them can refer to
them.  The conditions on links and balls are those of `Knot.IsCubeOfResolutions` and of
`Knot.IsEdgeCobordism`, which are stated for parametrized links.

The three pairs of arcs of a ball are numbered as in Figure 6 of Kronheimer and Mrowka.  The third
of a turn that takes the picture `j` to the picture `j - 1` is right-handed for the axis that
points from the vertex to the centre, so it is clockwise for an eye outside the ball.  This is
the sense for which the twisted rectangle between the pictures `2` and `1` makes a right-handed
quarter turn and the one between `1` and `0` a left-handed one (p.96), and for which `0` and `1`
are the 0- and the 1-smoothing of the crossing `2` (p.110).  For the axis that points out of the
ball the numbers `0` and `1` would be exchanged.

## Main definitions

* `InstantonFloer.CubeOfResolutions M N`: `N` balls in `M` and the links of their cube.
* `InstantonFloer.CubeOfResolutions.linkAt`: the link at a point of `ℤ^N`.
* `InstantonFloer.CubeSaddleData C`: a saddle in every ball for every index, fitting smoothly
  onto the links.
* `InstantonFloer.CubeSaddleData.edgeSurface`: the cobordism of an edge of the cube.
* `InstantonFloer.SaddleCobordism`: the elementary skein cobordism with an orbifold metric.
* `InstantonFloer.CompletedEdgeMetric`: the completion of an edge cobordism with its metric.
* `InstantonFloer.CoherentMetrics`: coherent orbifold metrics on the cube.
* `InstantonFloer.CubeMetrics`: the completions of all edges, with orbifold charts.
-/

open Set CategoryTheory
open scoped Manifold ContDiff

local notation "E³" => EuclideanSpace ℝ (Fin 3)

namespace InstantonFloer

/-- The `ℓ¹` norm `|v|₁ = Σᵢ |vᵢ|` on `ℤ^N` (`|v|∞` is Mathlib's sup norm `‖v‖`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.1, unnumbered.
Catalogue: qt-not-coordinatewise-product-partial-order-sup-and-norms. -/
def l1Norm {N : ℕ} (v : Fin N → ℤ) : ℤ := ∑ i, |v i|

/-- The signs of the orientation of a closed oriented 3-manifold change with the sign of the
determinant of the change of coordinates. -/
theorem OrientedThreeManifold.eventually_sign_mul_det_pos (M : OrientedThreeManifold) (x₀ : M.Y) :
    ∀ᶠ x in nhds x₀, 0 < ((M.orientation.sign x : ℤ) : ℝ) * ((M.orientation.sign x₀ : ℤ) : ℝ) *
      (tangentCoordChange (𝓡 3) x x₀ x).det := by
  filter_upwards [M.orientation.eventually_coherent x₀,
    (chartAt E³ x₀).open_source.mem_nhds (mem_chart_source E³ x₀)] with x hx hxs
  have h := Manifold.det_tangentCoordChange_mul_det (I := 𝓡 3) (mem_chart_source E³ x) hxs
  rw [Units.val_mul, Int.cast_mul] at hx
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det] at h
  rw [ContinuousLinearMap.det]
  set a := LinearMap.det (tangentCoordChange (𝓡 3) x₀ x x : E³ →ₗ[ℝ] E³)
  set b := LinearMap.det (tangentCoordChange (𝓡 3) x x₀ x : E³ →ₗ[ℝ] E³)
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one h
  nlinarith [mul_self_pos.2 hb, mul_pos hx (mul_self_pos.2 hb)]

/-- The orientation given by chart signs as an orientation of the tangent spaces: at a point of
sign `1` it is the standard orientation of `ℝ³`, read in the preferred chart, and at a point of
sign `-1` the opposite one. -/
noncomputable def OrientedThreeManifold.tangentOrientation (M : OrientedThreeManifold) :
    Manifold.Orientation (𝓡 3) M.Y :=
  (Manifold.Orientation.exists_of_sign
    (show Orientation ℝ E³ (Fin (Module.finrank ℝ E³)) from
      (Manifold.Orientation.euclidean 3).toFun (0 : E³))
    (fun y => ((M.orientation.sign y : ℤ) : ℝ)) M.eventually_sign_mul_det_pos).choose

/-- A closed connected oriented 3-manifold as an oriented manifold. -/
noncomputable abbrev OrientedThreeManifold.toOrientedManifold (M : OrientedThreeManifold) :
    Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := M.Y
  secondCountableTopology :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.Y
  orientation := M.tangentOrientation

noncomputable instance : Coe OrientedThreeManifold (Manifold.OrientedManifold.{0} (𝓡 3)) :=
  ⟨OrientedThreeManifold.toOrientedManifold⟩

/-- A cube of resolutions in the oriented 3-manifold `M` with `N` balls: a link `link v` for
every `v` in `(ℤ/3)^N` and `N` balls, the images of the closed unit ball of `ℝ³` under the maps
`ball i`.  These maps are oriented coordinate balls, no two of the closed balls meet, outside
their union all the links are one set, and in the ball `i` the link `link v` is the pair of arcs
with the number `v i` of three pairs `T i 2`, `T i 1`, `T i 0`, each isotopic in the ball, with
the sphere fixed, to its picture `Knot.skeinPicture`: two opposite edges of the tetrahedron
`Knot.tetraVertex`, in the three possible ways.  The third of a turn about any vertex that is
right-handed for the axis from the vertex to the centre, clockwise seen from outside the ball,
carries the picture `j` to the picture `j - 1`; so the twisted rectangle between the pictures `2`
and `1` makes a right-handed quarter turn, as on p.96 of the source, and `0` is the 0-smoothing of
the crossing `2`, as on p.110.  These are the conditions of `Knot.IsCubeOfResolutionsWith`; every
`link v` is asked to be the image of a `Knot.Link`, a smooth link with finitely many components,
whose parametrization plays no part.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.78
Convention: right-handed third of a turn about a corner: for the axis from that corner to the centre, clockwise seen from outside, as the quarter turns of p.96 and the smoothings of p.110 require; isotopic: fixing the sphere; round ball: oriented coordinate ball; `M` any oriented 3-manifold, `N = 0` allowed. -/
structure CubeOfResolutions (M : Manifold.OrientedManifold.{0} (𝓡 3)) (N : ℕ) where
  /-- The link `K_v`. -/
  link : (Fin N → ZMod 3) → Set M.carrier
  /-- The parametrization of the ball `Bᵢ`. -/
  ball : Fin N → E³ → M.carrier
  /-- The links are smooth links and form a cube of resolutions attached to the balls. -/
  isCube : ∃ (n : (Fin N → ZMod 3) → ℕ) (K : ∀ v, Knot.Link (𝓡 3) M.carrier (n v)),
    (∀ v, (K v).carrier = link v) ∧ Knot.IsCubeOfResolutionsWith M.orientation K ball

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {N : ℕ}

/-- Every link of a cube of resolutions is a union of finitely many disjoint smoothly embedded
circles. -/
theorem CubeOfResolutions.isSmoothLink (C : CubeOfResolutions M N) (v : Fin N → ZMod 3) :
    IsSmoothLink (C.link v) := by
  obtain ⟨n, K, hK, -⟩ := C.isCube
  exact ⟨n v, (K v).toCircle, (K v).isSmoothEmbedding_toCircle,
    (K v).pairwise_disjoint_range_toCircle,
    (K v).carrier_eq_iUnion_range_toCircle.symm.trans (hK v)⟩

/-- The link `K_v` of a point `v` of `ℤ^N`: the family continued with period `3` in every
coordinate, so that `K_v` is the link at the residues of the coordinates of `v` modulo `3`.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.78
Convention: numbering of the pictures as for `CubeOfResolutions`: the third of a turn that is right-handed for the axis from a corner to the centre, clockwise seen from outside, takes `j` to `j - 1` (forced by p.96); `M` any oriented 3-manifold. -/
def CubeOfResolutions.linkAt (C : CubeOfResolutions M N) (v : Fin N → ℤ) : Set M.carrier :=
  C.link fun i => (v i : ZMod 3)

/-- The surface in `M × [0, 1]`, height last, put together from the sets `piece i j`: in every
ball `Bᵢ` with `v i = u i + 1` the image of `piece i (v i)`, and outside these balls the product
of `link v` with `[0, 1]`. -/
def CubeOfResolutions.pieceSurface (C : CubeOfResolutions M N)
    (piece : Fin N → ZMod 3 → Set (E³ × ℝ)) (v u : Fin N → ZMod 3) : Set (M.carrier × ℝ) :=
  (C.link v \ ⋃ i ∈ {i | v i = u i + 1}, C.ball i '' Metric.closedBall 0 1) ×ˢ Icc (0 : ℝ) 1 ∪
    ⋃ i ∈ {i | v i = u i + 1}, Prod.map (C.ball i) id '' piece i (v i)

/-- The saddles from which the edge cobordisms of a cube of resolutions are made: for every ball
`Bᵢ` and every index `j` modulo `3` a copy `piece i j` of the saddle cobordism `S_{j,j-1}`
between the pairs of arcs `j` and `j - 1`, drawn in the closed unit ball times `[0, 1]`, height
last.  It is required that for all `v`, `u` with every `v i` equal to `u i` or `u i + 1` the set
put together from the pieces in the balls with `v i = u i + 1` and the product outside them is
an edge cobordism from `link v` to `link u` (`Knot.IsEdgeCobordism`).  So the set is a smooth
surface transverse to the two ends, its ends are the two links, and each piece is, up to a
height-preserving homeomorphism of the ball that fixes the sphere, the graph
`Knot.saddlePicture j` of a function with one saddle point on the twisted rectangle.  Of a piece
only its image in a ball enters the surfaces.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.78
Convention: the saddle is chosen once for each ball and index, up to such a homeomorphism; height last; `M` any oriented 3-manifold; pictures numbered as on p.96: `j` to `j-1` by a third of a turn clockwise seen from outside (axis corner to centre), the rectangle from 2 to 1 a right-handed quarter turn. -/
structure CubeSaddleData (C : CubeOfResolutions M N) where
  /-- The saddle `S_{j,j-1}` in the ball `Bᵢ`. -/
  piece : Fin N → ZMod 3 → Set (E³ × ℝ)
  /-- The surfaces put together from the saddles are edge cobordisms. -/
  isEdge : ∀ v u : Fin N → ZMod 3, (∀ i, v i = u i ∨ v i = u i + 1) →
    ∃ (n : (Fin N → ZMod 3) → ℕ) (K : ∀ w, Knot.Link (𝓡 3) M.carrier (n w)),
      (∀ w, (K w).carrier = C.link w) ∧
        Knot.IsEdgeCobordism M.orientation K C.ball v u (C.pieceSurface piece v u)

/-- The edge cobordism `S_vu` in `[0, 1] × Y` from `K_v` at the time `0` to `K_u` at the time
`1`, for points `v ≥ u` of `ℤ^N` with `|v - u|∞ ≤ 1`: the saddle `S_{vᵢ,uᵢ}` over each ball
`Bᵢ` with `v i = u i + 1`, indices modulo `3`, and the product `[0, 1] × K_v` elsewhere; so
`S_vv` is `[0, 1] × K_v`.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.78
Convention: time first; a coordinate counts as `v i = u i + 1` when this holds modulo `3`, which on the domain `v ≥ u`, `|v - u|∞ ≤ 1` is the equation in `ℤ`; off this domain the value is the same formula and is not a cobordism of the source. -/
def CubeSaddleData.edgeSurface {C : CubeOfResolutions M N} (D : CubeSaddleData C)
    (v u : Fin N → ℤ) : Set (ℝ × M.carrier) :=
  Prod.swap ⁻¹' C.pieceSurface D.piece (fun i => (v i : ZMod 3)) (fun i => (u i : ZMod 3))

/-! ### Orbifold metrics -/

/-- The surface in `ℝ × Y` made from a surface `S` over the times `[0, 1]` by continuing it with
the half-cylinders `(-∞, 0] × K₁` and `[1, ∞) × K₀`. -/
def cylindricalCompletion {Y : Type} (S : Set (ℝ × Y)) (K₁ K₀ : Set Y) : Set (ℝ × Y) :=
  Iic 0 ×ˢ K₁ ∪ S ∪ Ici 1 ×ˢ K₀

variable (M) in
/-- A field of bilinear forms on the tangent spaces of the 3-manifold `M`. -/
abbrev SliceForm : Type := ∀ y : M.carrier, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ

variable (M) in
/-- A field of bilinear forms on the tangent spaces of `ℝ × M`. -/
abbrev CylinderForm : Type := ∀ x : ℝ × M.carrier, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ]
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x →L[ℝ] ℝ

/-- The cylindrical form `dt² + h` on `ℝ × M` of a form `h` on `M`. -/
noncomputable def cylinderForm (h : SliceForm M) : CylinderForm M := fun x =>
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E³)
      (ContinuousLinearMap.fst ℝ ℝ E³) +
    (show E³ →L[ℝ] E³ →L[ℝ] ℝ from h x.2).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E³)
      (ContinuousLinearMap.snd ℝ ℝ E³)

/-- The elementary skein cobordism `S_{i,i-1}` of an unoriented skein triple, for an integer `i`,
with an orbifold metric on it.  The triple is a cube of resolutions with one ball `B`, continued
with period `3`.  The surface is an edge cobordism in `[0, 1] × M` from `K_i` to `K_{i-1}`: the
product outside `B` and, in `B`, a copy of the graph of a function with one saddle point on the
twisted rectangle.  On the surface the time is a Morse function with one critical point, a saddle
at the time `1/2`: near it the time is `1/2 + a² - b²` in smooth parameters, and through every
other point a curve in the surface moves in time with non-zero speed.  The metric has cone angle
`π` along the surface, it is `dt² + ǧ` on collars of the two ends and, at all times, outside `B`,
where `ǧ` has cone angle `π` along the link.

The metric is given on all of `ℝ × M`: before the first collar and after the second it is continued
as a cylinder, with singular set the surface continued by half-cylinders; the restriction to
`[0, 1] × M` is the metric of the source.  On `M` outside `B` the two end
metrics are one, `ǧ`, the first of them.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.77
See more: kronheimer-mrowka-unknot-detector p.78
Convention: `M` any oriented 3-manifold, closed or not; for closed `M` the data over `[0, 1] × M` are the source's; time first; collars make the surface a product; pictures as on p.96: `i` to `i-1` by a third of a turn clockwise seen from outside, the rectangle from 2 to 1 a right-handed quarter turn. -/
structure SaddleCobordism (C : CubeOfResolutions M 1) (i : ℤ) where
  /-- The surface `S_{i,i-1}` in `[0, 1] × M`. -/
  surface : Set (ℝ × M.carrier)
  /-- The metric at the end `{0} × M`. -/
  left : SliceForm M
  /-- The metric at the end `{1} × M`. -/
  right : SliceForm M
  /-- The metric on the cylinder. -/
  metric : CylinderForm M
  /-- The surface is the edge cobordism of the saddle from `K_i` to `K_{i-1}`. -/
  isSaddle : ∃ (n : (Fin 1 → ZMod 3) → ℕ) (K : ∀ w, Knot.Link (𝓡 3) M.carrier (n w)),
    (∀ w, (K w).carrier = C.link w) ∧
      Knot.IsEdgeCobordism M.orientation K C.ball (fun _ => (i : ZMod 3))
        (fun _ => ((i - 1 : ℤ) : ZMod 3)) (Prod.swap ⁻¹' surface)
  /-- The time on the surface has one critical point, non-degenerate of index `1`, at `1/2`. -/
  morse : ∃ p ∈ surface, p.1 = 1 / 2 ∧
    (∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × M.carrier), IsOpen W ∧ 0 ∈ W ∧ ψ 0 = p ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ W ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ 0) ∧
      ∀ q ∈ W, ψ q ∈ surface ∧ (ψ q).1 = 1 / 2 + q.1 ^ 2 - q.2 ^ 2) ∧
    ∀ x ∈ cylindricalCompletion surface (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1), x ≠ p →
      ∃ γ : ℝ → ℝ × M.carrier, γ 0 = x ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ 0 ∧
        (∀ᶠ r in nhds 0,
          γ r ∈ cylindricalCompletion surface (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1)) ∧
        deriv (fun r => (γ r).1) 0 ≠ 0
  /-- The first end metric has cone angle `π` along `K_i`. -/
  left_isCone : Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i) left
  /-- The second end metric has cone angle `π` along `K_{i-1}`. -/
  right_isCone : Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i - 1) right
  /-- The metric has cone angle `π` along the surface. -/
  metric_isCone : Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3))
    (cylindricalCompletion surface (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1)) metric
  /-- The metric is cylindrical near the two ends and beyond them. -/
  collar : ∃ ε > 0, ∀ x, (x.1 ≤ ε → metric x = cylinderForm left x) ∧
    (1 - ε ≤ x.1 → metric x = cylinderForm right x)
  /-- Outside the ball the metric is the product of one metric with the line. -/
  product_off : ∀ x, x.2 ∉ C.ball 0 '' Metric.closedBall 0 1 → metric x = cylinderForm left x

/-- The cylindrical completion of the edge cobordism of a singular 1-simplex `(v, u)`, with its
orbifold metric.  The manifold is `ℝ × M` and the surface is `S_vu` with the half-cylinders
`(-∞, 0] × K_v` and `[1, ∞) × K_u` glued on.  The metric has cone angle `π` along this surface.
Over the times `t ≤ 0` and `t ≥ 1` it is the cylinder of the metrics of the two ends, so these
are singular along `K_v` and `K_u`; over `[0, 1]` it is the metric of the cobordism.  Outside
`[0, 1]` times the balls with `v i ≠ u i` it is a product metric, so over a point of `M` outside
these balls it is at all times the cylinder of the first end metric.

See more: kronheimer-mrowka-unknot-detector p.81
See more: kronheimer-mrowka-unknot-detector p.82
See more: kronheimer-mrowka-unknot-detector p.81
Convention: `M` any oriented 3-manifold; domain `v ≥ u`, `|v - u|∞ ≤ 1`, elsewhere no cobordism of the source; the given metric on `[0,1] × M` is the restriction of this one; cube numbered as on p.96: `j` to `j-1` by a third of a turn clockwise seen from outside (right-handed, axis corner to centre). -/
structure CompletedEdgeMetric {C : CubeOfResolutions M N} (D : CubeSaddleData C)
    (v u : Fin N → ℤ) where
  /-- The metric of the incoming end. -/
  left : SliceForm M
  /-- The metric of the outgoing end. -/
  right : SliceForm M
  /-- The completed metric `ǧ_vu(0)`. -/
  metric : CylinderForm M
  /-- The completed metric has cone angle `π` along the completed surface. -/
  metric_isCone : Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3))
    (cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u)) metric
  /-- The incoming half-cylinder. -/
  metric_of_nonpos : ∀ x, x.1 ≤ 0 → metric x = cylinderForm left x
  /-- The outgoing half-cylinder. -/
  metric_of_one_le : ∀ x, 1 ≤ x.1 → metric x = cylinderForm right x
  /-- Outside the balls with `v i ≠ u i` the metric is a product at all times. -/
  product_off : ∀ x, x.2 ∉ ⋃ i ∈ {i | v i ≠ u i}, C.ball i '' Metric.closedBall 0 1 →
    metric x = cylinderForm left x

/-- A coherent family of orbifold metrics for the cube: for every point `v` of `ℤ^N` a metric on
`M` with cone angle `π` along `K_v`, and for every 1-simplex `(v, u)` a metric with cone angle `π`
along `S_vu`.  Off the union `B` of the balls the metrics of the vertices are one metric, and on
the ball `Bᵢ` the metric of `v` depends on `i` and `v i` modulo `3` only.  The metric of an edge
is the cylinder of the metrics of its vertices near the two ends and is the product over the
complement of `B`; over `[0, 1] × Bᵢ` it depends on `i` and the residues of `v i`, `u i` only,
and for `v i = u i` this standard metric of a product cobordism is the product one.  The edge
metrics are recorded in completed form, as `InstantonFloer.CompletedEdgeMetric`.

See more: kronheimer-mrowka-unknot-detector p.79
See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.79
Convention: equal, not only isometric, off the balls; ball metrics may depend on the residues of `(v i, u i)`; product standard in an unchanged ball; `M` any oriented 3-manifold; cube numbered as on p.96: `j` to `j-1` by a third of a turn clockwise seen from outside (right-handed, axis corner to centre). -/
structure CoherentMetrics {C : CubeOfResolutions M N} (D : CubeSaddleData C) where
  /-- The metric `ǧ_v`. -/
  vertex : (Fin N → ℤ) → SliceForm M
  /-- The metric `ǧ_v` has cone angle `π` along `K_v`. -/
  vertex_isCone : ∀ v, Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt v) (vertex v)
  /-- Off the balls all the metrics of the vertices are one metric. -/
  vertex_off : ∀ v u y, y ∉ ⋃ i, C.ball i '' Metric.closedBall 0 1 → vertex v y = vertex u y
  /-- On the ball `Bᵢ` the metric of a vertex depends only on `i` and the residue of `v i`. -/
  vertex_ball : ∀ v u i y, y ∈ C.ball i '' Metric.closedBall 0 1 →
    (v i : ZMod 3) = u i → vertex v y = vertex u y
  /-- The metric `ǧ_vu` of a 1-simplex. -/
  edge : ∀ v u : Fin N → ℤ, u < v → ‖v - u‖ ≤ 1 → CompletedEdgeMetric D v u
  /-- The ends of an edge carry the metrics of its vertices. -/
  edge_ends : ∀ v u h h', (edge v u h h').left = vertex v ∧ (edge v u h h').right = vertex u
  /-- Near the two ends the metric of an edge is a product. -/
  edge_collar : ∀ v u h h', ∃ ε > 0, ∀ x,
    (x.1 ≤ ε → (edge v u h h').metric x = cylinderForm (vertex v) x) ∧
      (1 - ε ≤ x.1 → (edge v u h h').metric x = cylinderForm (vertex u) x)
  /-- Over `[0, 1] × Bᵢ` the metric of an edge depends only on `i` and the two residues. -/
  edge_ball : ∀ v u v' u' h h₁ h' h₁' i (x : ℝ × M.carrier), x.1 ∈ Icc 0 1 →
    x.2 ∈ C.ball i '' Metric.closedBall 0 1 → (v i : ZMod 3) = v' i → (u i : ZMod 3) = u' i →
    (edge v u h h₁).metric x = (edge v' u' h' h₁').metric x

/-- The cylindrical completions of all singular 1-simplices `(v, u)` of the cube, `v = u` included,
each with its orbifold metric, the half-cylinders carrying one metric `ǧ_v` for each vertex, and
for `v ≠ u` an atlas of orbifold charts of it.  The completion
of one simplex is a `InstantonFloer.CompletedEdgeMetric`; its charts are smooth maps from `ℂ × ℂ`,
two to one off the surface, and the forms they carry are the pullbacks of the completed metric.

See more: kronheimer-mrowka-unknot-detector p.81
See more: kronheimer-mrowka-unknot-detector p.82
See more: kronheimer-mrowka-unknot-detector p.81
Convention: the completion of each singular 1-simplex, for all at once; one metric `ǧ_v` at a vertex; charts express the cone angle `π` along the surface (`v ≠ u`); `M` any oriented 3-manifold; cube numbered as on p.96: `j` to `j-1` by a third of a turn clockwise seen from outside (axis corner to centre). -/
structure CubeMetrics {C : CubeOfResolutions M N} (D : CubeSaddleData C) where
  /-- The metric `ǧ_v` of a vertex. -/
  vertex : (Fin N → ℤ) → SliceForm M
  /-- The completed metric of a singular 1-simplex. -/
  completed : ∀ v u : Fin N → ℤ, u ≤ v → ‖v - u‖ ≤ 1 → CompletedEdgeMetric D v u
  /-- The half-cylinders of a simplex are those of the metrics of its vertices. -/
  completed_ends : ∀ v u h h',
    (completed v u h h').left = vertex v ∧ (completed v u h h').right = vertex u
  /-- Orbifold charts and their forms for the completed surface. -/
  orbifold : ∀ v u : Fin N → ℤ, u < v → ‖v - u‖ ≤ 1 → ConeAngleOrbifold (ℝ × M.carrier)
    (cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u))
  /-- The charts are smooth. -/
  contMDiff_chart : ∀ v u h h' x,
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ((orbifold v u h h').chart x)
  /-- The form of a chart is the pullback of the completed metric. -/
  metric_chart : ∀ v u h h' x (q : ℂ × ℂ), q.2 ≠ 0 → ∀ a b : ℂ × ℂ,
    (orbifold v u h h').metric x q a b =
      (completed v u h.le h').metric ((orbifold v u h h').chart x q)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((orbifold v u h h').chart x) q a)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((orbifold v u h h').chart x) q b)

/-- A curve `ω` disjoint from the balls with `(Y, K_v, ω)` in `wink` (non-integral) for every `v`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.1, unnumbered.
Catalogue: qt-con-the-instanton-chain-group-c-y-kv-at-a-cube-vertex. -/
structure CubeCurve (C : CubeOfResolutions M N) where
  curve : Set M.carrier
  disjoint : ∀ i, Disjoint curve (C.ball i '' Metric.closedBall 0 1)
  isLinkCurve : ∀ v, IsLinkCurve (C.link v) curve

variable {I : SingularFloerData} {X : OrientedThreeManifold}

/-- `(Y, K_v, P_v)` with `P_v` the bundle data of `J` twisted along `ω`;
`C^ω(Y, K_v) = FloerChainGroup (I.Λ _)` with the differential of `I.floer`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.1, unnumbered.
Catalogue: qt-con-the-instanton-chain-group-c-y-kv-at-a-cube-vertex. -/
def CubeCurve.singularLink {C : CubeOfResolutions X N} (J : SingularInstantonFunctorW I)
    (γ : CubeCurve C) (v : Fin N → ℤ) : SingularLink :=
  ⟨⟨X, C.linkAt v, C.isSmoothLink _⟩,
    J.bundleData ⟨⟨X, C.linkAt v, C.isSmoothLink _⟩, γ.curve, γ.isLinkCurve _⟩, J.isStandard _,
    J.nonIntegral _⟩

end InstantonFloer
