/-
Balls, surfaces and lasagna diagrams.
-/
import Canon.Lasagna.FramedLink
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.PointsInward
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Balls, surfaces and lasagna diagrams

Lasagna diagrams and lasagna fillings are made of disjoint parametrised balls in the interior of a
manifold and of a framed oriented surface properly embedded outside them.  A lasagna diagram has its
balls and its surface in the unit ball of `ℝ⁴`, with a link in the unit sphere and one in the
boundary sphere of each ball.  The balls of a filling have labels, so fillings are defined in
`Canon.Lasagna.Theory`.

The one sign rule is that along a sphere crossed by the surface the pair (a vector pointing out
of the ball, the direction of the link) is positive in the surface.  So a product `K × [r, 1]` in
the radial shell goes from `K` to `K`: for the input balls the link is minus the boundary of the
surface, outward normal first, and for the outer sphere it is the boundary.

## Main definitions

* `Lasagna.Ball o`: an embedded, parametrised, positively oriented closed ball in the interior.
* `Lasagna.Surface I W`: a compact framed oriented surface in `W`.
* `Lasagna.Diagram L T`: a lasagna diagram with input links `L i` and output link `T`.
* `Lasagna.IsCarriedTo`: a diffeomorphism carries balls and surface to balls and surface.
* `Lasagna.IsInsertion`: balls and surface obtained by inserting a diagram into one of the balls.
-/

open scoped Manifold ContDiff Topology
open Module Metric

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- A smoothly embedded closed 4-ball in the interior of the oriented manifold `(W, o)`, with a
parametrisation by the unit ball of `ℝ⁴`: `toFun` is, on some open set containing the closed unit
ball, an injective smooth map into the interior with bijective differential, and it carries the
standard orientation of `ℝ⁴` to `o`.  Only its values on the closed unit ball matter.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
Convention: balls are parametrised by the unit ball of `ℝ⁴` compatibly with the orientation; reparametrisations are identified in the lasagna module. -/
structure Ball (o : Manifold.Orientation I W) where
  /-- The parametrisation. -/
  toFun : EuclideanSpace ℝ (Fin 4) → W
  /-- Near the closed unit ball it is a positive smooth embedding into the interior. -/
  exists_open' : ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧ closedBall 0 1 ⊆ U ∧
    ContMDiffOn (𝓡 4) I ∞ toFun U ∧ Set.InjOn toFun U ∧
    (∀ p ∈ U, (Manifold.Orientation.euclidean 4).PreservesAt o toFun p) ∧
    ∀ p ∈ U, I.IsInteriorPoint (toFun p)

namespace Ball

variable {o : Manifold.Orientation I W}

/-- The closed ball in `W`. -/
def image (φ : Ball o) : Set W := φ.toFun '' closedBall 0 1

/-- The parametrisation of the boundary sphere. -/
def sphereMap (φ : Ball o) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : W := φ.toFun p

end Ball

/-- A compact framed oriented smooth surface in the manifold `W`, possibly with boundary, closed
components or no points at all.

* `carrier` is its set of points and `boundary` the set of its boundary points.
* `frames` is the set of positively oriented bases of its tangent planes, as pairs of vectors.
* `normal` is the set of vectors of a smooth field along the surface that is nowhere tangent to
  it, one at each point: the framing.

All four come from a smooth embedding of some compact oriented 2-manifold with boundary.
That a surface is properly embedded depends on the manifold in which it is so, the complement of
the balls of a filling or diagram, and is demanded there.

See more: mww-invariants-4-manifolds p.28
See more: sullivan-zhang-kirby-belts-categorified p.22
Convention: properness is relative to the balls removed, so `Filling` and `Diagram` impose it (the surface meets ∂W and the spheres in its whole boundary), not this notion; a framing is a nowhere-tangent field; embeddings are injective immersions of compact surfaces; any ambient dimension. -/
@[ext]
structure Surface (I : ModelWithCorners ℝ E H) (W : Type u) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] where
  /-- The points of the surface. -/
  carrier : Set W
  /-- The boundary points of the surface. -/
  boundary : Set W
  /-- The positively oriented bases of the tangent planes. -/
  frames : Set (TangentBundle I W × TangentBundle I W)
  /-- The vectors of the framing. -/
  normal : Set (TangentBundle I W)
  /-- An embedded compact oriented surface with a field gives the four sets. -/
  exists_parametrization' : ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) ∞ S) (oS : Manifold.Orientation (𝓡∂ 2) S) (ι : S → W)
    (ν : S → TangentBundle I W),
    ContMDiff (𝓡∂ 2) I ∞ ι ∧ Function.Injective ι ∧
    (∀ s, Function.Injective (mfderiv (𝓡∂ 2) I ι s)) ∧
    ContMDiff (𝓡∂ 2) I.tangent ∞ ν ∧ (∀ s, (ν s).proj = ι s) ∧
    (∀ s (w : TangentSpace (𝓡∂ 2) s), ν s ≠ ⟨ι s, mfderiv (𝓡∂ 2) I ι s w⟩) ∧
    carrier = Set.range ι ∧ boundary = ι '' (𝓡∂ 2).boundary S ∧
    frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 1)⟩)} ∧
    normal = Set.range ν

namespace Surface

variable {o : Manifold.Orientation I W}

/-- The surface crosses the sphere of the ball `φ` along the link `K`: it meets the sphere exactly
in the image of `K`; at every point of `K`, (some vector pointing out of the ball, the direction
of `K`) is a positive basis of the surface, so it is transverse to the sphere; and the framing of
the surface there is that of `K`. -/
def Crosses (S : Surface I W) (φ : Ball o) (K : SphereLink) : Prop :=
  S.carrier ∩ Set.range φ.sphereMap = φ.sphereMap '' K.carrier ∧
  (∀ v ∈ K.tangents, ∃ a : EuclideanSpace ℝ (Fin 4),
    0 < inner ℝ a (v.proj : EuclideanSpace ℝ (Fin 4)) ∧
    ((⟨φ.toFun v.proj, mfderiv (𝓡 4) I φ.toFun v.proj a⟩ : TangentBundle I W),
      tangentMap (𝓡 3) I φ.sphereMap v) ∈ S.frames) ∧
  tangentMap (𝓡 3) I φ.sphereMap '' K.framing ⊆ S.normal

/-- `S` is the union of `S₂` and of the image of the surface `S₁` of `ℝ⁴` under the ball `φ`,
orientations and framings included. -/
def IsUnionAlong (φ : Ball o) (S₂ : Surface I W) (S₁ : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (S : Surface I W) : Prop :=
  S.carrier = S₂.carrier ∪ φ.toFun '' S₁.carrier ∧
  S.frames = S₂.frames ∪
    Prod.map (tangentMap (𝓡 4) I φ.toFun) (tangentMap (𝓡 4) I φ.toFun) '' S₁.frames ∧
  S.normal = S₂.normal ∪ tangentMap (𝓡 4) I φ.toFun '' S₁.normal

end Surface

variable {ι ι' ι₁ ι₂ : Type}

/-- The standard ball of `ℝ⁴`. -/
def Ball.standard : Ball (Manifold.Orientation.euclidean 4) where
  toFun := id
  exists_open' := ⟨Set.univ, isOpen_univ, Set.subset_univ _, contMDiffOn_id, Set.injOn_id _,
    fun p _ => ⟨LinearEquiv.refl ℝ _, fun v => by simp, by
      simp [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
      rfl⟩,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩

/-- A lasagna diagram with input links `L i` and output link `T`: the unit ball of `ℝ⁴`, finitely
many disjoint balls in its interior, and a framed oriented surface properly embedded in what
remains of it, which meets the unit sphere transversely in `T` and each inner sphere in `L i`,
and has no other boundary.

See more: mww-invariants-4-manifolds p.25
Convention: the outer ball is the standard one; `T` is the boundary of the surface on it, outward normal first, and the input links are minus the boundary; inner balls are parametrised. -/
structure Diagram [Finite ι] (L : ι → SphereLink) (T : SphereLink) where
  /-- The inner balls. -/
  ball : ι → Ball (Manifold.Orientation.euclidean 4)
  /-- The surface. -/
  surface : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))
  /-- Different balls are disjoint. -/
  disjoint' : Pairwise fun i j => Disjoint (ball i).image (ball j).image
  /-- The surface meets each ball in the image of its link only. -/
  inter_image' : ∀ i, surface.carrier ∩ (ball i).image = (ball i).sphereMap '' (L i).carrier
  /-- The surface crosses each inner sphere along its link. -/
  crosses' : ∀ i, surface.Crosses (ball i) (L i)
  /-- The inner balls lie in the open unit ball. -/
  image_subset' : ∀ i, (ball i).image ⊆ Metric.ball 0 1
  /-- The surface lies in the closed unit ball. -/
  carrier_subset' : surface.carrier ⊆ closedBall 0 1
  /-- The surface crosses the unit sphere along `T`. -/
  crosses_standard' : surface.Crosses Ball.standard T
  /-- The surface has no boundary apart from the links. -/
  boundary_eq' : surface.boundary =
    Ball.standard.sphereMap '' T.carrier ∪ ⋃ i, (ball i).sphereMap '' (L i).carrier

variable {o : Manifold.Orientation I W}

/-- The map `f` of `W` carries the balls `b` with links `L` and the surface `S` to the balls `b'`
with links `L'` and the surface `S'`: the surface to the surface, with orientation and framing,
and the `i`-th ball to the `e i`-th, the two parametrisations of the boundary sphere differing by
the orientation-preserving diffeomorphism `g i` of `S³`, which carries `L i` to `L' (e i)`. -/
def IsCarriedTo (f : W → W) (e : ι ≃ ι')
    (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (b : ι → Ball o) (L : ι → SphereLink) (S : Surface I W)
    (b' : ι' → Ball o) (L' : ι' → SphereLink) (S' : Surface I W) : Prop :=
  f '' S.carrier = S'.carrier ∧
  Prod.map (tangentMap I I f) (tangentMap I I f) '' S.frames = S'.frames ∧
  tangentMap I I f '' S.normal = S'.normal ∧
  (∀ i, f '' (b i).image = (b' (e i)).image) ∧
  (∀ i p, f ((b i).sphereMap p) = (b' (e i)).sphereMap (g i p)) ∧
  (∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i)) ∧
  ∀ i, (L i).IsMappedTo (g i) (L' (e i))

/-- The balls `b` and the surface `S` are the result of inserting the diagram `D` into the ball
`none` of the balls `b₂` with surface `S₂`: the balls are the other balls of `b₂` and the images
of the balls of `D`, and the surface is the union of the two surfaces. -/
def IsInsertion [Finite ι₁] {L₁ : ι₁ → SphereLink} {K : SphereLink} (D : Diagram L₁ K)
    (b₂ : Option ι₂ → Ball o) (S₂ : Surface I W)
    (b : ι₁ ⊕ ι₂ → Ball o) (S : Surface I W) : Prop :=
  (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (b (.inl j)).toFun p = (b₂ none).toFun ((D.ball j).toFun p)) ∧
  (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (b (.inr j)).toFun p = (b₂ (some j)).toFun p) ∧
  Surface.IsUnionAlong (b₂ none) S₂ D.surface S

end Lasagna

end
