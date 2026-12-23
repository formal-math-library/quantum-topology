/-
Curves with boundary on a brane, their linking numbers and boundary links.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Geometry.SkeinCount.Brane
import Canon.Manifold.Integral
import Canon.Manifold.Intersection
import Canon.Skein.FramedSkeinModule

/-!
# Curves with boundary on a brane

A curve is a stable map of a compact nodal Riemann surface with boundary, possibly disconnected,
with its boundary on a Lagrangian.  The surface is recorded as its normalisation together with the
pairs of points over the nodes.

## Main definitions

* `SkeinsOnBranes.NodalMap`: maps of nodal surfaces, with `NodalMap.IsBare`, `NodalMap.IsEmbedded`.
* `SkeinsOnBranes.Curve`: the stable ones with boundary on a Lagrangian.
* `SkeinsOnBranes.NodalMap.smoothedEuler`: the Euler characteristic of the smoothed domain.
* `SkeinsOnBranes.NodalMap.area`, `NodalMap.componentArea`: the symplectic area, and that of a
  component.
* `SkeinsOnBranes.NodalMap.HasClass`: the relative class of a map.
* `SkeinsOnBranes.NodalMap.IsTransverse`: transversality to a brane.
* `SkeinsOnBranes.NodalMap.linkingNumber`: the linking numbers with the components of a brane.
* `SkeinsOnBranes.NodalMap.IsBoundaryBand`: the boundary as a link framed by the vector field.
-/

open AlgebraicTopology Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

section Pairs

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

/-- A family of branes stands for its pairs `(X, L_s)`, of a symplectic form of `X` and a map onto
the Lagrangian. -/
instance : CoeFun (BraneFamily σ IM M) fun _ => P → SymplecticForm 𝓘(ℝ, E) X × (M → X) :=
  ⟨fun B s => (σ s, B.map s)⟩

/-- A family of radial branes stands for its pairs `(X, L_s)`. -/
instance : CoeFun (RadialBraneFamily σ IM M) fun _ => P → SymplecticForm 𝓘(ℝ, E) X × (M → X) :=
  ⟨fun B s => (σ s, B.map s)⟩

end Pairs

/-- The positive frame of the model half-plane for its complex coordinate `v 1 + i v 0`: the
direction along the boundary followed by the one into the surface. -/
def halfPlaneFrame : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
    (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    ((Equiv.swap 0 1).trans (finCongr finrank_euclideanSpace_fin.symm))

/-- The pairs in `N` can be **nodes of the map** `f` of a surface: no point is in two of them, the
two points of a pair have one image and are both interior or both on the boundary, and a pair of
equal points, which stands for an elliptic boundary node, is interior. -/
def IsNodeSet {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {Y : Type} (f : S → Y) (N : Finset (Sym2 S)) : Prop :=
  ∀ p q, s(p, q) ∈ N → f p = f q ∧
    (p ∈ (𝓡∂ 2).interior S ↔ q ∈ (𝓡∂ 2).interior S) ∧
    (p = q → p ∈ (𝓡∂ 2).interior S) ∧ ∀ q', s(p, q') ∈ N → q' = q

/-- Without pairs there is nothing to ask. -/
theorem isNodeSet_empty {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {Y : Type} (f : S → Y) : IsNodeSet f ∅ :=
  fun _ _ h => absurd h (Finset.notMem_empty _)

/-- A **nodal map**: a smooth map to `X` of a compact nodal Riemann surface with boundary, possibly
disconnected or empty, with its complex orientation.  The nodal surface is given by its
normalisation and the finite set `nodes` of the pairs of points over its nodes: two interior points
over an interior node, two boundary points over a hyperbolic boundary node, and one interior point,
paired with itself, over an elliptic boundary node, where a boundary circle has shrunk to the point.
The map takes one value on each pair.  They are the smooth maps of compact nodal surfaces with
boundary, each node of which looks like the origin of `x y = 0` or of half of `x² - y² = 0` or
`x² + y² = 0`: `SkeinsOnBranes.NodalMap.isNodalSurface`,
`SkeinsOnBranes.IsNodalSurface.exists_nodalMap`.

See more: standard textbooks
Convention: a nodal surface is its normalisation with the disjoint pairs of points over the nodes, an elliptic boundary node being an interior point paired with itself; smooth means smooth on the normalisation. -/
structure NodalMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type)
    [TopologicalSpace X] [ChartedSpace E X] where
  /-- The normalised domain. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [borderedRiemannSurface : BorderedRiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  /-- The complex orientation of the domain. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  orientation_eq : ∀ p, orientation.toFun p = halfPlaneFrame.orientation
  /-- The map. -/
  toFun : carrier → X
  contMDiff_toFun : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ toFun
  /-- The pairs of points over the nodes. -/
  nodes : Finset (Sym2 carrier)
  isNodeSet : IsNodeSet toFun nodes

namespace NodalMap

variable (u v : NodalMap E X)

instance : TopologicalSpace u.carrier := u.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) u.carrier := u.chartedSpace

instance : BorderedRiemannSurface u.carrier := u.borderedRiemannSurface

instance : CompactSpace u.carrier := u.compactSpace

/-- The map `u` is **the map `v` with the pairs `N` for nodes**, up to isomorphism: a
biholomorphism of the domains carries one map to the other and the nodes of `u` to `N`. -/
def IsomorphicWithNodes (N : Finset (Sym2 v.carrier)) : Prop :=
  ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, BorderedRiemannSurface.IsBiholomorphism e ∧
    (∀ p, v.toFun (e p) = u.toFun p) ∧
    Sym2.map e '' (u.nodes : Set (Sym2 u.carrier)) = N

/-- The two maps are isomorphic: a biholomorphism of the domains carries one map to the other
and the nodes to the nodes. -/
def Isomorphic : Prop :=
  u.IsomorphicWithNodes v v.nodes

open Classical in
/-- The **Euler characteristic of the smoothed domain** of a nodal curve: that of the normalised
domain, less two for each pair of interior points and less one for each pair of boundary points
and each elliptic node.  The nodal domain has smoothings
(`SkeinsOnBranes.NodalMap.exists_isSmoothing`), and this is the Euler characteristic of all of them
(`SkeinsOnBranes.NodalMap.IsSmoothing.eulerCharacteristic_eq`).

See more: ekholm-shende-skeins-branes p.40
Convention: χ(u) in z^(-χ(u)), p.40, read on a nodal domain as that of its smoothing, which is 2 - 2g - h for a connected domain of arithmetic genus g with h boundary circles. -/
def smoothedEuler : ℤ :=
  eulerCharacteristic u.carrier - ∑ q ∈ u.nodes,
    if ¬ q.IsDiag ∧ ∀ p ∈ q, p ∈ (𝓡∂ 2).interior u.carrier then 2 else 1

/-- The map is **bare**: it is constant on no component of its domain. -/
def IsBare : Prop :=
  ∀ p : u.carrier, ∃ q ∈ connectedComponent p, u.toFun q ≠ u.toFun p

/-- The map is **an embedding of a smooth curve**: it has no nodes and its map is an injective
immersion. -/
def IsEmbedded : Prop :=
  u.nodes = ∅ ∧ Function.Injective u.toFun ∧
    ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)

/-- The derivative of the map at `p` along the `k`-th coordinate of the preferred chart: for a
boundary point, `k = 1` runs along the boundary with the surface on the left and `k = 0` points
into the surface. -/
def partialDeriv (p : u.carrier) (k : Fin 2) : E :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single k (1 : ℝ))

/-- The map is **`J`-holomorphic on `Z`**: at the points of `Z` its derivative is complex linear,
`du ∘ i = J ∘ du`.  A `J`-holomorphic curve is so on its whole domain.  It is the usual condition on
a map of almost complex manifolds:
`SkeinsOnBranes.NodalMap.isHolomorphicOn_univ_iff_isPseudoholomorphic`.

See more: standard textbooks
Convention: the equation is asked at the points of a set, such as the domain or its boundary, and for one vector, which is enough as `J² = -1`. -/
def IsHolomorphicOn (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (Z : Set u.carrier) : Prop :=
  ∀ p ∈ Z, u.partialDeriv p 0 = J (u.toFun p) (u.partialDeriv p 1)

/-- The map from the normalisation: the same map with no points identified. -/
def normalisation : NodalMap E X :=
  { u with nodes := ∅, isNodeSet := isNodeSet_empty _ }

/-- The **symplectic area** of a map: the integral over its domain of the form pulled back to it.
The area of a curve with boundary on a Lagrangian is the value of a homomorphism on its relative
class: `SkeinsOnBranes.NodalMap.exists_area_hom`.

See more: standard textbooks -/
def area (σ : SymplecticForm 𝓘(ℝ, E) X) : ℝ :=
  Manifold.integral (𝓡∂ 2) u.orientation
    (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun)

open Classical in
/-- The **symplectic area of the component** of the normalised domain which contains `p`. These
areas add up to the area of the map (`SkeinsOnBranes.NodalMap.area_eq_finsum_componentArea`), and
that of a component of a holomorphic map vanishes exactly if the map is constant there
(`SkeinsOnBranes.NodalMap.componentArea_eq_zero_iff`).

See more: standard textbooks
See more: ekholm-shende-skeins-branes p.24 -/
def componentArea (σ : SymplecticForm 𝓘(ℝ, E) X) (p : u.carrier) : ℝ :=
  Manifold.integral (𝓡∂ 2) u.orientation fun q =>
    if q ∈ connectedComponent p then Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q
    else 0

/-- The points over the nodes which lie on the component of `p`. -/
def specialPoints (p : u.carrier) : Set u.carrier :=
  {q ∈ connectedComponent p | ∃ n ∈ u.nodes, q ∈ n}

/-- The component of `p` is **a stable curve**, with its points over the nodes marked: its double
without the marked points has negative Euler characteristic. -/
def IsStableComponent (p : u.carrier) : Prop :=
  2 * eulerCharacteristic (connectedComponent p) <
    2 * (u.specialPoints p ∩ (𝓡∂ 2).interior u.carrier).ncard +
      (u.specialPoints p ∩ (𝓡∂ 2).boundary u.carrier).ncard

/-- The curve **has the class `A`** in `H₂(X, L_s)`, for a member `Y s` of a family of pairs, of a
symplectic form and a map onto `L_s`: the push-forward of the fundamental class of the domain, by
`p ↦ (u p, s)`, is `A`.  The fundamental class is the one which at each interior point restricts to
the class of a small holomorphic disc about it.  For one pair `(X, L)` the map `u` of the surface
`Σ` has the class `u_* [Σ]` in `H₂(X, L)`, for the fundamental class of `Σ`:
`FurtherNotions.SkeinCountTests.hasClass_const_iff_exists_isFundamentalCycle`.  A curve with boundary on
a brane has exactly one class: `FurtherNotions.SkeinCountTests.existsUnique_hasClass`.

See more: ekholm-shende-skeins-branes p.14
Convention: classes at different times are compared in the track of the family, H₂(X × P, ⋃ L_s × {s}). -/
def HasClass {P N : Type} [TopologicalSpace P] (Y : P → SymplecticForm 𝓘(ℝ, E) X × (N → X)) (s : P)
    (A : relativeHomology ℤ (univ : Set (X × P)) (track fun t => (Y t).2) (subset_univ _) 2) :
    Prop :=
  ∃ (z : relativeHomology ℤ (univ : Set u.carrier) ((𝓡∂ 2).boundary u.carrier) (subset_univ _) 2)
    (h : MapsTo (fun p => (u.toFun p, s)) ((𝓡∂ 2).boundary u.carrier) (track fun t => (Y t).2)),
    (∀ (φ : ℂ → u.carrier) (h₀ : MapsTo (ContinuousMap.id u.carrier)
        ((𝓡∂ 2).boundary u.carrier) ({φ 0}ᶜ : Set u.carrier)),
      ContinuousOn φ (closedBall 0 1) → InjOn φ (closedBall 0 1) →
      MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior u.carrier) →
      (∃ r > 0, DifferentiableOn ℂ
        (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) →
      (relativeHomology.map ℤ (ContinuousMap.id u.carrier) (subset_univ _) (subset_univ _)
        (mapsTo_univ _ _) h₀ 2).hom z = JHolomorphic.discClass ({φ 0}ᶜ : Set u.carrier) φ) ∧
    (relativeHomology.map ℤ
      (⟨fun p => (u.toFun p, s), u.contMDiff_toFun.continuous.prodMk continuous_const⟩ :
        C(u.carrier, X × P)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h 2).hom z = A

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

section Shift

variable (B : BraneFamily σ IM M) (s : P)

/-- At a point `m` of the Lagrangian `L_s` the vector `ν` is **the positive unit normal** of the
plane with the ordered basis `a`, `b`: for the metric `g_s` it has length one and is orthogonal to
`a` and `b`, and `a`, `b`, `ν` is a positive basis. -/
def _root_.SkeinsOnBranes.BraneFamily.IsUnitNormal (m : M) (a b ν : TangentSpace IM m) : Prop :=
  (B.metric s).inner m a ν = 0 ∧ (B.metric s).inner m b ν = 0 ∧ (B.metric s).inner m ν ν = 1 ∧
    ∃ (h : 3 = Module.finrank ℝ F)
      (e : Module.Basis (Fin (Module.finrank ℝ F)) ℝ (TangentSpace IM m)),
      e.orientation = B.orientation.toFun m ∧ ∀ k, e (Fin.cast h k) = ![a, b, ν] k

/-- The curves `Φ (t, ·)`, for small `t > 0`, are **shifts of the curve `u` along `Jν`** in `K`.  At
a boundary point `ν` is the positive unit normal in `L_s` of the plane spanned by the tangent vector
of the boundary and by `ξ_s`, and `Jν` is the vector which the form pairs with the vectors `w`
tangent to `L_s` as `g_s(w, ν)`, up to a vector tangent to `L_s`. -/
def IsShift (K : Set u.carrier) (Φ : ℝ × u.carrier → X) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ ∧ (∀ p, Φ (0, p) = u.toFun p) ∧
    (∀ t, ∀ p ∉ K, Φ (t, p) = u.toFun p) ∧
    ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ (m : M) (τ ν : TangentSpace IM m),
      B.map s m = u.toFun p ∧
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m τ) = u.partialDeriv p 1 ∧
      B.IsUnitNormal s m τ (B.vectorField s m) ν ∧
      ∀ w : TangentSpace IM m, (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)] = (B.metric s).inner m w ν

variable (c : B.Chain → ConnectedComponents M)

open Classical in
/-- The numbers of interior points of the curve which the map `f` takes to the parts of the
four-chain, with weights and signs.  The parts are told apart by `c`. -/
def chainCount (f : u.carrier → X) : ConnectedComponents M →₀ ℤ :=
  ∑ᶠ q : u.carrier × B.Chain,
    if q.1 ∈ (𝓡∂ 2).interior u.carrier then
      Finsupp.single (c q.2) (B.chainWeight q.2 *
        Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation f
          (B.chainMap s) q.1 q.2)
    else 0

/-- `N` gives **the intersection numbers `u_{Jν} · C_j`** of the shifted curve with the parts of the
four-chain: they are those of all curves transverse to the chain which come from `u` by a slight
shift along `Jν` in a small neighbourhood of the boundary. -/
def IsShiftNumber (N : ConnectedComponents M →₀ ℤ) : Prop :=
  ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier), ∀ Φ, u.IsShift B s K Φ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) →
      u.chainCount B s c (fun p => Φ (t, p)) = N

open Classical in
/-- The **intersection numbers `u_{Jν} · C_j`** of the curve, shifted along `Jν`, with the parts of
the four-chain.  For maps without such numbers they are those of the map itself. -/
def shiftNumber : ConnectedComponents M →₀ ℤ :=
  if h : ∃! N, u.IsShiftNumber B s c N then h.choose else u.chainCount B s c u.toFun

end Shift

section Transverse

variable (B : BraneFamily σ IM M) (s : P)

/-- The conditions of transversality to the brane at time `s`, asked at the points outside `Z`. -/
def IsTransverseOff (Z : Set u.carrier) : Prop :=
  MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)) ∧
    (∀ p ∈ (𝓡∂ 2).boundary u.carrier \ Z,
      (0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
        u.toFun p ∈ B.offReturnAt s) ∧
      ∀ m, B.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) ∧
    ∀ p ∈ (𝓡∂ 2).interior u.carrier \ Z, u.toFun p ∉ range (B.map s) ∧
      ∀ w, u.toFun p = B.chainMap s w → Function.Surjective
        (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)

/-- The curve is **transverse to the brane** at time `s`: its boundary is mapped to `L_s` with
tangent everywhere linearly independent of `ξ_s`, its interior misses `L_s` and is transverse to
the chain, and it is symplectic along the boundary. It is the condition of the source on curves that
are symplectic in a neighbourhood of their boundary: `SkeinsOnBranes.NodalMap.isTransverse_iff`. The
boundary also misses the curve `γ` in which the rest of the chain comes back to `L_s`.

See more: ekholm-shende-skeins-branes p.20
Convention: symplectic near the boundary is the same as symplectic at the boundary points. -/
def IsTransverse : Prop :=
  u.IsTransverseOff B s ∅

variable {u B s} in
/-- Where a transverse curve meets the Lagrangian the chain does not come back. -/
theorem IsTransverseOff.mem_offReturnAt {Z : Set u.carrier} (h : u.IsTransverseOff B s Z)
    {p : u.carrier} (hZ : p ∉ Z) (hp : u.toFun p ∈ range (B.map s)) :
    u.toFun p ∈ B.offReturnAt s := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · exact absurd hp (h.2.2 p ⟨hi, hZ⟩).1
  · exact (h.2.1 p ⟨hb, hZ⟩).1.2

variable {u B s} in
/-- Where a transverse curve meets the Lagrangian the chain does not come back. -/
theorem IsTransverse.mem_offReturnAt (h : u.IsTransverse B s) {p : u.carrier}
    (hp : u.toFun p ∈ range (B.map s)) : u.toFun p ∈ B.offReturnAt s :=
  IsTransverseOff.mem_offReturnAt h (notMem_empty p) hp

/-- The bands `b` are **the boundary of the curve framed by `ξ_s`**: their centre lines are the
images of the boundary circles, each run once with the surface on the left, and across each centre
line the band points in the direction of `ξ_s`. An embedded curve transverse to the brane has such
bands (`SkeinsOnBranes.NodalMap.IsTransverse.exists_isBoundaryBand`), and all of them form one
framed link (`SkeinsOnBranes.NodalMap.IsBoundaryBand.linkClass_eq`).

See more: ekholm-shende-skeins-branes p.14
Convention: the band is directed by ξ up to a positive factor and a vector along the centre line, only to first order at that line. -/
def IsBoundaryBand {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  Skein.IsBandFamily IM b ∧
    ∃ γ : Fin n → ℝ → u.carrier,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) ∧ ∀ θ, γ k (θ + 1) = γ k θ ∧
        γ k θ ∈ (𝓡∂ 2).boundary u.carrier ∧
        0 < BorderedRiemannSurface.boundarySpeed (γ k) univ θ) ∧
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃! kθ : Fin n × ℝ, kθ.2 ∈ Ico 0 1 ∧ γ kθ.1 kθ.2 = p) ∧
      ∀ k θ, B.map s (b k (θ, 0)) = u.toFun (γ k θ) ∧
        ∃ r q : ℝ, 0 < r ∧
          (show F from mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k) (θ, 0) (0, 1)) =
            r • (show F from B.vectorField s (b k (θ, 0))) +
              q • (show F from mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k) (θ, 0) (1, 0))

end Transverse

variable {u} in
/-- Transversality to a radial brane, to whose Lagrangian the chain does not come back. -/
theorem isTransverseOff_of_radial {B : RadialBraneFamily σ IM M} {s : P} {Z : Set u.carrier}
    (h : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier \ Z,
        0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
        ∀ m, B.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
          (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) ∧
      ∀ p ∈ (𝓡∂ 2).interior u.carrier \ Z, u.toFun p ∉ range (B.map s) ∧
        ∀ w, u.toFun p = B.chainMap s w → Function.Surjective
          (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w)) :
    u.IsTransverseOff B.toBraneFamily s Z :=
  ⟨h.1, fun p hp => ⟨⟨(h.2.1 p hp).1, B.mem_offReturnAt (h.1 hp.1)⟩, (h.2.1 p hp).2⟩, h.2.2⟩

variable (B : RadialBraneFamily σ IM M) (s : P)

/-- The **linking numbers** of a curve with the components `L_j` of the brane at time `s`: the
intersection numbers `u_{Jν} · C_j` of the curve, shifted slightly along `Jν` near its boundary,
with the parts `C_j` of the four-chain. For a curve that is holomorphic along its boundary every
small shift in this direction gives them
(`SkeinsOnBranes.NodalMap.IsTransverse.eventually_sum_eq_linkingNumber`), and they are the weighted
numbers of its own points on the parts `C_j`
(`SkeinsOnBranes.NodalMap.IsTransverse.linkingNumber_eq`).

In the source these numbers are `u_{Jν} · C_j + ∂u · γ`, for the curve `γ` in which `C` meets `L`
away from its boundary.  A radial brane has no `γ`.

See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.20
See more: ekholm-shende-skeins-branes p.19
Convention: γ is empty (p.12), so ∂u · γ = 0; the curve comes first in the signs; maps that are not transverse to the brane may get the number of their own interior points on C by default. -/
def linkingNumber : ConnectedComponents M →₀ ℤ :=
  u.shiftNumber B.toBraneFamily s B.chainComponent

end NodalMap

/-- A **curve**, that is, a stable map `(Σ, ∂Σ) → (X, L)`.  The domain `Σ` is a compact nodal
Riemann surface with boundary, possibly disconnected or empty.  Its boundary, with the elliptic
nodes, goes to `L`.  Every component of `Σ` whose image has zero symplectic area is a stable curve.
For `J`-holomorphic maps these are the components on which the map is constant, so the condition is
the usual one: `SkeinsOnBranes.exists_curve_iff_of_isHolomorphicOn`.

See more: standard textbooks
See more: ekholm-shende-skeins-branes p.24
Convention: a smooth map, of which J-holomorphy is a separate condition, as on p.24; the nodal domain is its normalisation with the disjoint pairs of points over the nodes, where an elliptic boundary node is an interior point paired with itself. -/
structure Curve (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) extends NodalMap E X where
  mapsTo_boundary : MapsTo toFun ((𝓡∂ 2).boundary carrier) L
  mapsTo_elliptic : ∀ p, s(p, p) ∈ nodes → toFun p ∈ L
  isStable : ∀ p, toNodalMap.componentArea σ p = 0 → toNodalMap.IsStableComponent p

/-- The map is a stable map of class `A` to the member `(X, L_s)` of a family of pairs, each given
by a symplectic form and a map onto `L_s`. -/
def NodalMap.IsStableMap (u : NodalMap E X) {P N : Type} [TopologicalSpace P]
    (Y : P → SymplecticForm 𝓘(ℝ, E) X × (N → X))
    (A : relativeHomology ℤ (univ : Set (X × P)) (track fun t => (Y t).2) (subset_univ _) 2)
    (s : P) : Prop :=
  (∃ v : Curve (Y s).1 (range (Y s).2), v.toNodalMap = u) ∧ u.HasClass Y s A

end SkeinsOnBranes
