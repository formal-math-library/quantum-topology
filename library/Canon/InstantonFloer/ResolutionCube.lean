/-
The cube of resolutions of a link diagram in singular instanton homology: the unlinks of the
smoothings with their data, the cobordisms between them, and the differential of the cube.
-/
import Canon.Diagram.ResolutionCube
import Canon.InstantonFloer.CobordismMap
import Canon.InstantonFloer.Natural.TamePerturbation
import Canon.Knot.Cobordism
import Canon.Knot.SaddleCobordism
import Canon.Lemmas.InstantonFloer.CubeExample.Surface
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.Knot.EdgeCobordismComponents
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Algebra.DirectSum.Basic

/-!
# The cube of resolutions in singular instanton homology

Let `D` be a diagram with `N` crossings of a link in `ℝ³ ⊂ S³`.  Kronheimer and Mrowka's spectral
sequence from Khovanov cohomology starts from the `2^N` smoothings `K_v` of `D`, one for each
vertex `v` of the cube `{0, 1}^N`, and from the cobordisms `S_vu` from `K_v` to `K_u`, one for
each pair of vertices `v ≥ u`: a saddle at every crossing where `v` is `1` and `u` is `0`, and a
product elsewhere.  All the links `K_v` are directed by a checkerboard colouring of the diagram,
so that the cobordisms are oriented surfaces.  The first page of the spectral sequence is the sum
of the unreduced groups `I♯(K_v)`, and its differential is the sum of the maps of the edges of
the cube, where `v` is `u` with one coordinate raised from `0` to `1`, with signs.

To form the groups and the maps one needs, for every vertex, a Hopf link in a ball away from the
balls of the crossings, auxiliary data and a vector field tangent to `K_v♯` in the direction of
`K_v`, and, for every pair `v ≥ u`, data on the cobordism and an almost complex structure for
which the surface is a complex curve.  The choices are made ball by ball: the metrics are products
outside the balls where `v` and `u` differ, and for `w ≥ v ≥ u` the cobordism from `K_w` to `K_u`,
with its almost complex structure, is the one from `K_w` to `K_v` followed by the one from `K_v`
to `K_u`, up to a shift in time of the second one inside its balls.  So the I-orientations respect
composition.  This file collects all of these in one structure.

## Main definitions

* `SingularInstanton.hopfSurface`: the surface in `ℝ × S³` of a cobordism of links of `ℝ³`,
  with the cylinder over the Hopf link of a ball.
* `SingularInstanton.IsDirectedAlong`: a vector field on the 3-sphere points along a link, the
  way the link runs.
* `SingularInstanton.IsOrientedAsComplexCurve`: a surface in `ℝ³ × ℝ` carries the orientation
  of a complex curve of a field of endomorphisms on `ℝ × S³`.
* `SingularInstanton.vertexIndex`, `SingularInstanton.IsDirectedCube`: the smoothings of a
  diagram at the vertices of the cube, directed by a checkerboard colouring.
* `SingularInstanton.crossingBalls`: the images in the 3-sphere of some of the balls of `ℝ³`.
* `SingularInstanton.crossingArcs`, `SingularInstanton.crossingSaddle`: the smooth pairs of arcs and
  saddles in the unit ball that the balls of the crossings carry to the links and the cobordisms.
* `SingularInstanton.concatenate`, `SingularInstanton.IsCompositeAlong`: fields on `ℝ × S³`
  followed one by the other in time, and composites in which the second one is shifted back
  over a set of points of the sphere.
* `SingularInstanton.IsProductNearEnds`: a metric on `ℝ × S³` is a product near `t ≤ 0` and
  near `t ≥ 1`.
* `SingularInstanton.ResolutionCubeData P o`: the cube of resolutions of the diagram with the
  oriented code `(P, o)` with all the data that the instanton groups and maps need.
* `SingularInstanton.cubeDifferential`: the differential of a cube of groups with edge maps.
* `SingularInstanton.ResolutionCubeData.firstDifferential`: the differential
  `d₁ = ∑ (-1)^{δ̃(v, u)} I♯(S_vu)` on the sum of the groups `I♯(K_v)`.
-/

open scoped Manifold Quaternion
open Metric

noncomputable section

namespace SingularInstanton

/-- The surface in `ℝ × S³` of a cobordism `T` of links of `ℝ³`, a subset of `ℝ³ × ℝ`, together
with the cylinder over the Hopf link of the ball `B`: the pairs `(t, q)` of a time and a unit
quaternion such that `q` is the image under the inverse stereographic projection of a point `x`
with `(x, t)` in `T`, or `q` lies on one of the two circles `θ ↦ B (cos θ / 4, sin θ / 4, 0)` and
`θ ↦ B ((1 + cos θ) / 4, 0, sin θ / 4)` of the Hopf link. -/
def hopfSurface (T : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Set (ℝ × ℍ[ℝ]) :=
  {p | (∃ x, (x, p.1) ∈ T ∧ p.2 = toQuaternion (Knot.stereoInv x)) ∨
    ∃ θ : ℝ, p.2 = toQuaternion (B (ballCircle θ)) ∨
      p.2 = toQuaternion (B (ballDisk (Complex.exp (θ * Complex.I))))}

/-- The vector field with the values `F` on the quaternions is directed along the link `L` of the
3-sphere of unit quaternions: at every point of `L` its value is a positive multiple of the
velocity of `L` there.  So the field is tangent to `L` and points the way `L` runs. -/
def IsDirectedAlong {m : ℕ} (F : ℍ[ℝ] → ℍ[ℝ])
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∀ (i : Fin m) (t : ℝ), ∃ c : ℝ, 0 < c ∧
    F (toQuaternion (L i t)) =
      c • toQuaternion (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t)

/-- The set `T` of points `(x, t)` of `ℝ³ × ℝ` is a surface whose orientation by the coframe `cof`
is that of a complex curve of the field `J` of endomorphisms of the tangent spaces of `ℝ × S³`:
when `Ψ` is a parametrization of a piece of `T` on which `cof` is positive, followed by inverse
stereographic projection, `J` carries the velocity `∂₁Ψ` to a combination `r ∂₁Ψ + s ∂₂Ψ` with
`s > 0`.  So the tangent planes of the image in `ℝ × S³` are invariant and the pairs
`(w, J w)` of their vectors are positive for the orientation of `T`.  Tangent vectors of
`ℝ × S³` are written in the frame as in `SingularInstanton.liftVector`, with last coordinate
`0`. -/
def IsOrientedAsComplexCurve (T : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (cof : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (J : Gram4) : Prop :=
  ∀ V φ, Knot.IsPositiveChart T cof V φ → ∀ a ∈ V,
    let Ψ : ℝ × ℝ → ℝ × ℍ[ℝ] × ℂ := fun b => ((φ b).2, toQuaternion (Knot.stereoInv (φ b).1), 0)
    ∃ (c : Fin 4 → ℝ) (r s : ℝ), 0 < s ∧
      fderiv ℝ Ψ a (1, 0) = liftVector (Ψ a).2.1 c 0 ∧
      fderiv ℝ Ψ a (r, s) = liftVector (Ψ a).2.1 ((J (Ψ a).1 (Ψ a).2.1).mulVec c) 0

/-- The index in `(ℤ/3)^N` of a vertex `v` of the cube `{0, 1}^N`: the coordinates `0` and `1`
stand for the two smoothings, and none of them for the crossing itself, whose index is `2`. -/
abbrev vertexIndex {N : ℕ} (v : Fin N → Fin 2) : Fin N → ZMod 3 := fun k => ((v k : ℕ) : ZMod 3)

/-- The links `link v` with the balls `chart i` are the smoothings of the diagram with the oriented
code `(P, o)`, directed by a checkerboard colouring: they form the cube of resolutions of the
diagram, and away from the crossings those without crossings run as the boundary of the black
regions. -/
def IsDirectedCube (P : Diagram.PD) (o : P.Orientation) {n : (Fin P.numCrossings → ZMod 3) → ℕ}
    (link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (chart : Fin P.numCrossings → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Diagram.IsCheckerboardOriented P o link chart

/-- The images in the 3-sphere of unit quaternions, under the inverse stereographic projection,
of the closed balls `φ i (closedBall 0 1)` of `ℝ³` for the indices `i` in the set `s`. -/
def crossingBalls {N : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (s : Set (Fin N)) : Set ℍ[ℝ] :=
  ⋃ i ∈ s, (fun p => toQuaternion (Knot.stereoInv (φ i p))) '' closedBall 0 1

/-- The smooth pair of arcs with the number `j` in the closed unit ball of `ℝ³`: a crossing for
`j = 2`, its 0-smoothing for `j = 0` and its 1-smoothing for `j = 1`.  It joins the vertices of the
tetrahedron `Knot.tetraVertex` as the pair of edges `Knot.skeinPicture j` does, to which it is
isotopic in the ball, and near the sphere it runs along the rays through the vertices.  It is given
by two equations, those of `SingularInstanton.crossingSaddle` at the time `0`. -/
def crossingArcs (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖p‖ ≤ 1 ∧ InstantonFloer.CubeExample.turnEquation j (0, p) = 0}

/-- The smooth saddle in the closed unit ball of `ℝ³` times `ℝ` from the pair of arcs `j` to the
pair of arcs `j - 1`: the surface over all times that is the product of the first pair up to the
time `1/8` and of the second one from the time `7/8` on.  In between it is given by two equations;
there it is the model `Knot.saddlePicture j` up to an isotopy of the ball, and the product of the
rays through the vertices near the sphere.  The same equations hold at the ends, so that the three
pieces form one smooth surface. -/
def crossingSaddle (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | if x.2 ≤ 1 / 8 then x.1 ∈ crossingArcs j
    else if 7 / 8 ≤ x.2 then x.1 ∈ crossingArcs (j - 1)
    else ‖x.1‖ ≤ 1 ∧ InstantonFloer.CubeExample.turnEquation j (x.2, x.1) = 0}

/-- The field `F₁` on `ℝ × S³` followed in time by the field `F₂`: it is `F₁` up to the time `1`,
and `F₂`, delayed by one unit of time, afterwards. -/
def concatenate {α : Type*} (F₁ F₂ : ℝ → ℍ[ℝ] → α) (t : ℝ) (x : ℍ[ℝ]) : α :=
  if t ≤ 1 then F₁ t x else F₂ (t - 1) x

/-- The field `F` is the composite of `F₁` and `F₂`, with `F₂` shifted back by one unit of time
over the set `B`: at a time `t` and a point `x` of `W t` it is the value of the concatenation of
`F₁` and `F₂` at the time `t + 1` if `x` is in `B`, and at the time `t` otherwise.  For fields
that are constant in time outside `[0, 1]`, with the first one constant in time on `B` and the
second one off `B`, sliding the shift from `1` to `0` deforms `F` into the concatenation. -/
def IsCompositeAlong {α : Type*} (W : ℝ → Set ℍ[ℝ]) (B : Set ℍ[ℝ])
    (F₁ F₂ F : ℝ → ℍ[ℝ] → α) : Prop :=
  open Classical in
  ∀ t, ∀ x ∈ W t, F t x = concatenate F₁ F₂ (if x ∈ B then t + 1 else t) x

/-- The metric with Gram matrix `G` on `ℝ × S³` is, on the points `x` of `W t`, the product
`dt² + g₁` for all times before some positive time and `dt² + g₀` for all times after some time
less than `1`. -/
def IsProductNearEnds (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (G₁ G₀ : Gram) : Prop :=
  ∃ ε > 0, ∀ t, ∀ x ∈ W t,
    (t < ε → G t x = productGram (G₁ x)) ∧ (1 - ε < t → G t x = productGram (G₀ x))

/-- The cube of resolutions of the diagram `(P, o)` with the data of the first page of
Kronheimer–Mrowka's spectral sequence.

Convention: links in `ℝ³`, in `S³` by inverse stereographic projection; Hopf ball a datum; `∂S_vu = K_u - K_v`, so `-K_v` to `-K_u`; I-orientation: complex structure making `S_vu` complex + base framings; product metric off changed balls (p.81); Lemma 6.1: composites; `A_o` flat at `S_vu`: same affine space.

In detail:

* `link v`, `chart i`: links and crossing balls of a resolution cube of the diagram, the unlinks
  `K_v` directed by a checkerboard colouring; in the balls they are the smooth arcs `crossingArcs`;
* per vertex: one ball away from all crossing balls with the Hopf link and arc of `K_v♯`, a model
  and auxiliary data with a tame perturbation, metrics agreeing outside crossing balls, a tangent
  field along `K_v`, and a framing `base v` orienting the base point, reversing which only negates
  the group of `v`;
* per pair `v ≥ u`: the saddle cobordism `S_vu` oriented with `∂S_vu = K_u - K_v`, in the changed
  balls the smooth saddle `crossingSaddle`, regular data on it with the sheet over the arc, tame
  perturbations, as base point `A_o` of the connections a model connection that is flat near the
  surface and the sheet, the metric local to the changed balls, and an orthogonal almost complex
  structure making `S_vu` a complex curve with its orientation, from `field v` to `field u`.

For `w ≥ v ≥ u` surface and structure of `(w, u)` are composites, the second factor moved back
in time in the balls where `v`, `u` differ, so the I-orientations compose. Every diagram of a link
has such a cube with regular data (`FurtherProofs.SingularCube.nonempty_resolutionCubeData`).

See more: kronheimer-mrowka-unknot-detector p.111
See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.79 -/
structure ResolutionCubeData (P : Diagram.PD) (o : P.Orientation) where
  /-- The numbers of components of the links. -/
  n : (Fin P.numCrossings → ZMod 3) → ℕ
  /-- The links of the cube, in `ℝ³`. -/
  link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)
  /-- The balls around the crossings. -/
  chart : Fin P.numCrossings → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  isDirectedCube : IsDirectedCube P o link chart
  link_standard : ∀ v i,
    (link v).carrier ∩ chart i '' closedBall 0 1 = chart i '' crossingArcs (v i)
  /-- The ball that carries the Hopf link. -/
  ball : ∀ v : Fin P.numCrossings → Fin 2,
    HopfBall (link fun k => ((v k : ℕ) : ZMod 3)).toSphere
  ball_eq : ∀ v w, (ball v).toFun = (ball w).toFun
  ball_disjoint : ∀ (v : Fin P.numCrossings → Fin 2) i,
    Disjoint ((ball v).toFun '' closedBall 0 1) (Knot.stereoInv '' (chart i '' closedBall 0 1))
  /-- The model connections of the singular bundle data. -/
  model : (Fin P.numCrossings → Fin 2) → Form
  /-- The auxiliary data of the instanton complexes. -/
  aux : ∀ v, AuxData (ball v).arcLink (model v)
  isTame : ∀ v, IsTame (ball v).arcLink.complement (aux v).metric (model v) (aux v).perturbation
  metric_eq_outside : ∀ v w, ∀ x ∈ (ball v).arcLink.complement, x ∈ (ball w).arcLink.complement →
    x ∉ crossingBalls chart Set.univ → (aux v).metric x = (aux w).metric x
  /-- The vector fields that orient the moduli spaces. -/
  field : ∀ v, TangentField (ball v).arcLink.link
  field_pos : ∀ v : Fin P.numCrossings → Fin 2,
    IsDirectedAlong (field v).vector (link (vertexIndex v)).toSphere
  /-- The orientations of the base points: framings of their operators. -/
  base : (Fin P.numCrossings → Fin 2) → Border PairPath PairPath
  base_isFraming : ∀ v, base v ∈ baseFramings (aux v) (field v)
  /-- The cobordisms `S_vu` in `ℝ³ × ℝ`, oriented with boundary `K_u - K_v`. -/
  surface : ∀ v u : Fin P.numCrossings → Fin 2, u ≤ v →
    Knot.LinkCobordism (link (vertexIndex v)).reverse
      (link (vertexIndex u)).reverse
  isEdgeCobordism : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    Knot.IsEdgeCobordism (Manifold.Orientation.euclidean 3) link chart
      (vertexIndex v) (vertexIndex u) (surface v u h).surface
  surface_standard : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) (i : Fin P.numCrossings),
    v i ≠ u i → (surface v u h).carrier ∩ (chart i '' closedBall 0 1) ×ˢ Set.univ =
      Prod.map (chart i) id '' crossingSaddle 1
  surface_comp : ∀ (w v u : Fin P.numCrossings → Fin 2) (hwv : v ≤ w) (hvu : u ≤ v),
    IsCompositeAlong (fun _ => sphere 0 1) (crossingBalls chart {i | v i ≠ u i})
      (fun t q => (t, q) ∈ hopfSurface (surface w v hwv).carrier (ball v))
      (fun t q => (t, q) ∈ hopfSurface (surface v u hvu).carrier (ball u))
      (fun t q => (t, q) ∈ hopfSurface (surface w u (hvu.trans hwv)).carrier (ball u))
  /-- The data on the cobordisms. -/
  cobordism : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    CobordismData (hopfSurface (surface v u h).carrier (ball u)) (aux v) (aux u)
  metric_near_ends : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    IsProductNearEnds (cobordism v u h).complement (cobordism v u h).metric (aux v).metric
      (aux u).metric
  metric_product : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) (t : ℝ),
    ∀ x ∈ (cobordism v u h).complement t, x ∉ crossingBalls chart {i | v i ≠ u i} →
      (cobordism v u h).metric t x = productGram ((aux v).metric x)
  metric_local : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v)
    (v' u' : Fin P.numCrossings → Fin 2) (h' : u' ≤ v') (i : Fin P.numCrossings),
    v i = v' i → u i = u' i → ∀ (t : ℝ), ∀ x ∈ crossingBalls chart {i},
      x ∈ (cobordism v u h).complement t → x ∈ (cobordism v' u' h').complement t →
        (cobordism v u h).metric t x = (cobordism v' u' h').metric t x
  cobordism_isTame : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    IsTame (ball v).arcLink.complement (aux v).metric (model v) (cobordism v u h).secondary₁ ∧
      IsTame (ball u).arcLink.complement (aux u).metric (model u) (cobordism v u h).secondary₀
  cobordism_isRegular : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    (cobordism v u h).IsTransverse
  sheet_eq : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    (cobordism v u h).sheet =
      {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, p.2 = toQuaternion ((ball u).arcLink.arcCoe s)}
  model_flat : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    ∀ p ∈ hopfSurface (surface v u h).carrier (ball u) ∪ (cobordism v u h).sheet,
      ∀ᶠ q in nhds p, q.2 ∈ (cobordism v u h).complement q.1 → ∀ k,
        curvatureElectric (cobordism v u h).model q.1 k q.2 = 0 ∧
          curvatureForm ((cobordism v u h).model q.1).2 k q.2 = 0
  /-- The almost complex structures on the cobordisms. -/
  complex : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    AlmostComplexStructure (hopfSurface (surface v u h).carrier (ball u)) (field v) (field u)
  complex_orients : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    IsOrientedAsComplexCurve (surface v u h).carrier (surface v u h).coframe
      (complex v u h).toFun
  complex_isOrthogonal : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v),
    (complex v u h).IsOrthogonal (cobordism v u h).metric
  complex_product : ∀ (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) (t : ℝ) (x : ℍ[ℝ]),
    ‖x‖ = 1 → x ∉ crossingBalls chart {i | v i ≠ u i} →
      (complex v u h).toFun t x = (complex v u h).toFun 0 x
  complex_comp : ∀ (w v u : Fin P.numCrossings → Fin 2) (hwv : v ≤ w) (hvu : u ≤ v),
    IsCompositeAlong (fun _ => sphere 0 1) (crossingBalls chart {i | v i ≠ u i})
      (complex w v hwv).toFun (complex v u hvu).toFun (complex w u (hvu.trans hwv)).toFun

/-- The differential of a cube of abelian groups with maps along its edges.  Here `M v` is a
group for every vertex `v` of the cube `{0, 1}^N`, and for every vertex `u` and every
coordinate `i` with `u i = 0` there is a map `f u i` from `M v` to `M u`, where `v` is `u` with
the coordinate `i` changed to `1`.  The differential is the endomorphism

`∑_{(v, u)} (-1)^{δ̃(v, u)} f_vu`

of the sum of the groups `M v`, the sum over the edges `(v, u)` of the cube of the maps of the
edges with the signs of `δ̃(v, u) = ∑_{k ≥ i} v_k`. -/
def cubeDifferential {N : ℕ} (M : (Fin N → Fin 2) → Type) [∀ v, AddCommGroup (M v)]
    (f : ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 → M (Function.update u i 1) →+ M u) :
    DirectSum (Fin N → Fin 2) M →+ DirectSum (Fin N → Fin 2) M :=
  ∑ u : Fin N → Fin 2, ∑ i : Fin N,
    if h : u i = 0 then
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) •
        (DirectSum.of M u).comp
          ((f u i h).comp (DFinsupp.evalAddMonoidHom (Function.update u i 1)))
    else 0

/-- The surface in `ℝ × S³` of a cobordism of links of `ℝ³` without closed component, with the
cylinder over the Hopf link of a ball, has no closed component: when each point of the cobordism
lies in a connected part that contains a vertical half-line, each point of the surface lies in an
unbounded component. -/
theorem hasNoClosedComponent_hopfSurface (T : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ p ∈ T, ∃ C ⊆ T, IsPreconnected C ∧ p ∈ C ∧ ∃ (y : EuclideanSpace ℝ (Fin 3)) (a : ℝ),
      {y} ×ˢ Set.Iic a ⊆ C ∨ {y} ×ˢ Set.Ici a ⊆ C) :
    HasNoClosedComponent (hopfSurface T B) := by
  refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
  rintro ⟨t, q⟩ ⟨hp, hb⟩
  have hsub : ∀ (q' : ℍ[ℝ]) (C : Set (ℝ × ℍ[ℝ])) (a : ℝ), C ⊆ hopfSurface T B →
      IsPreconnected C → (t, q) ∈ C →
      (Set.Iic a ×ˢ {q'} ⊆ C ∨ Set.Ici a ×ˢ {q'} ⊆ C) → False := by
    intro q' C a hC hCc hpC hray
    have hCb : Bornology.IsBounded (Prod.fst '' C) :=
      (hb.subset (IsPreconnected.subset_connectedComponentIn hCc hpC hC)).image_fst
    rcases hray with hray | hray
    · obtain ⟨L, hL⟩ := hCb.bddBelow
      have := hL ⟨(min a L - 1, q'),
        hray ⟨by simp only [Set.mem_Iic]; linarith [min_le_left a L], rfl⟩, rfl⟩
      linarith [min_le_right a L]
    · obtain ⟨L, hL⟩ := hCb.bddAbove
      have := hL ⟨(max a L + 1, q'),
        hray ⟨by simp only [Set.mem_Ici]; linarith [le_max_left a L], rfl⟩, rfl⟩
      linarith [le_max_right a L]
  rcases hp with ⟨x, hx, hq : q = _⟩ | ⟨θ, hθ⟩
  · obtain ⟨C, hC, hCc, hpC, y, a, hray⟩ := h _ hx
    let Φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × ℍ[ℝ] :=
      fun r => (r.2, toQuaternion (Knot.stereoInv r.1))
    have hΦ : Continuous Φ := continuous_snd.prodMk (continuous_toQuaternion.comp
      (continuous_subtype_val.comp (Knot.continuous_stereoInv.comp continuous_fst)))
    refine hsub (toQuaternion (Knot.stereoInv y)) (Φ '' C) a ?_ (hCc.image Φ hΦ.continuousOn)
      ⟨_, hpC, Prod.ext rfl hq.symm⟩ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact Or.inl ⟨r.1, hC hr, rfl⟩
    · rcases hray with hray | hray
      · refine Or.inl ?_
        rintro ⟨s, _⟩ ⟨hs, rfl⟩
        exact ⟨(y, s), hray ⟨rfl, hs⟩, rfl⟩
      · refine Or.inr ?_
        rintro ⟨s, _⟩ ⟨hs, rfl⟩
        exact ⟨(y, s), hray ⟨rfl, hs⟩, rfl⟩
  · refine hsub q (Set.univ ×ˢ {q}) 0 ?_ (isPreconnected_univ.prod isPreconnected_singleton)
      ⟨trivial, rfl⟩ (Or.inl fun r hr => ⟨trivial, hr.2⟩)
    rintro ⟨s, q'⟩ ⟨-, rfl : q' = q⟩
    exact Or.inr ⟨θ, hθ⟩

/-- A vertex of the cube lies below the vertex with one of its coordinates changed to `1`. -/
theorem le_update_one {N : ℕ} (u : Fin N → Fin 2) (i : Fin N) : u ≤ Function.update u i 1 :=
  le_update_self_iff.2 (Fin.le_last (u i))

namespace ResolutionCubeData

variable {P : Diagram.PD} {o : P.Orientation}

/-- The surface of a pair of vertices of the cube, with the cylinder over the Hopf link, has no
closed component. -/
theorem hasNoClosedComponent (X : ResolutionCubeData P o)
    (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    HasNoClosedComponent (hopfSurface (X.surface v u h).carrier (X.ball u)) :=
  hasNoClosedComponent_hopfSurface _ _ fun _ hp =>
    Knot.IsEdgeCobordism.exists_isPreconnected (X.surface v u h) (X.isEdgeCobordism v u h) hp

/-- The data of a pair of vertices are regular for all singular bundle data. -/
theorem isRegular (X : ResolutionCubeData P o) (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    ∀ c ∈ (X.cobordism v u h).bundles ∅, c.IsTransverse := by
  rw [CobordismData.bundles_empty]
  rintro _ rfl
  exact X.cobordism_isRegular v u h

/-- The differential `d₁` of the first page of Kronheimer and Mrowka's spectral sequence for the
cube of resolutions `X`: the endomorphism

`d₁ = ∑_{v ≥ u} (-1)^{δ̃(v, u)} I♯(S_vu)`

of the sum of the groups `I♯(K_v)` over the vertices `v` of the cube `{0, 1}^N`.  No choice enters
it: the derivative of a perturbation is a unique 2-form, `SingularInstanton.AuxData.variation_eq`.
The sum is over the edges of the cube: `u` is a vertex, `i` a crossing with `u i = 0`, and `v` is
`u` with the coordinate `i` changed to `1`.  The I-orientations are those of `X`, which respect
composition.  The map `I♯(S_vu) : I♯(K_v) → I♯(K_u)` is the map
`SingularInstanton.cobordismMap` of the cobordism `S_vu`, with its almost complex structure
and the orientations of the two base points, and the sign is given by

`δ̃(v, u) = ∑_{k ≥ i} v_k`.  It is the differential of the first page of the spectral sequence of
the cube, and that of the Khovanov complex of the mirror image:
`SingularInstanton.exists_spectralSequence_khovanov_unreducedHomology_proved`.

See more: kronheimer-mrowka-unknot-detector p.111
See more: kronheimer-mrowka-unknot-detector p.92
Convention: the crossings are numbered from `0` to `N - 1` in the order of the code, and the sum in `δ̃` is over the crossings `k ≥ i`, the crossing `i` included. -/
def firstDifferential (X : ResolutionCubeData P o) :
    (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
        unreducedHomology (X.ball v) (X.aux v) (X.field v)) →+
      DirectSum (Fin P.numCrossings → Fin 2) fun v =>
        unreducedHomology (X.ball v) (X.aux v) (X.field v) :=
  cubeDifferential (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v)) fun u i _ =>
    cobordismMap (X.cobordism (Function.update u i 1) u (le_update_one u i))
      (X.complex (Function.update u i 1) u (le_update_one u i))
      (X.hasNoClosedComponent (Function.update u i 1) u (le_update_one u i))
      (X.isRegular (Function.update u i 1) u (le_update_one u i))
      ⟨X.base (Function.update u i 1), X.base_isFraming (Function.update u i 1)⟩
      ⟨X.base u, X.base_isFraming u⟩

end ResolutionCubeData

end SingularInstanton
