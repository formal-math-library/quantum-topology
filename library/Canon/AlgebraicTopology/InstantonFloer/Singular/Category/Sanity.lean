import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.InstantonFloer.PlaneUnknot
import Canon.Lemmas.InstantonFloer.TorusLevel
import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Lemmas.Manifold.HalfSpaceChartDimension
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.InstantonFloer.CylinderCurve
import Canon.Lemmas.InstantonFloer.EmptyLinkData
import Canon.Lemmas.InstantonFloer.GreatCircle
import Canon.Lemmas.InstantonFloer.HopfSingular.Object
import Canon.Lemmas.InstantonFloer.CobordismIso
import Canon.Lemmas.InstantonFloer.TorusManifold
import Canon.Lemmas.InstantonFloer.SideCircle
import Canon.Lemmas.InstantonFloer.SphereSlice
import Canon.Lemmas.InstantonFloer.TangentRay
import Canon.Lemmas.InstantonFloer.ThreeSphere
import Canon.Lemmas.InstantonFloer.TorusBundleSingular
import Canon.Lemmas.InstantonFloer.TorusGluing
import Canon.Lemmas.InstantonFloer.TorusSplitNormal
import Canon.Lemmas.InstantonFloer.TorusTurn
import Canon.Lemmas.InstantonFloer.TorusWink
import Canon.Lemmas.Manifold.HyperplaneSlice
import Canon.Lemmas.AdditionalLemmas.MarkedTorus
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Cylinder
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Unique
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.StackedSurface
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Straight
import Canon.Lemmas.InstantonFloer.CylinderSurface
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.AdditionalLemmas.TorusReflection
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Identity
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.TorusFlip
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.TimeChange
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Points
import Canon.AlgebraicTopology.InstantonFloer.Functor.Sanity
import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.CylinderData
import Canon.Lemmas.InstantonFloer.CylinderGluing
import Canon.Lemmas.InstantonFloer.HopfSingular.NonIntegral
import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.InverseMap
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.AddInstanton
import Canon.Lemmas.InstantonFloer.ClutchingSection
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.MovingSubmanifold
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NaturalDataExists

/-!
# Tests for links in three-manifolds, normal vectors and based links

The examples live in the flat three-torus `ℝ³ / ℤ³`, with its circles in the coordinate
directions, and in the plane: one circle is a knot, two parallel circles are a link with two
components, and two circles that cross are not a link.  The cylinder `[0, 1] × ℝ³ / ℤ³` with the
product of the segment and a coordinate circle is a cobordism of pairs from the torus knot to
itself; the surface of a cobordism of pairs crosses the boundary, with no piece along it, and
does not separate the four-manifold near any of its points.  With the vertical arc through the
origin and a coordinate vector field along it, the cylinder is a
cobordism of based links: the cylinder on the torus based link, and a composite of two copies of
itself along the two halves of the cylinder.  The same cylinder with its arc run at a speed with
a corner is a cobordism of based links that is again a cylinder and that composite: cylinders
and composites are known by the points of the arc and the normal vectors at them.  The cylinder
whose surface has a second piece, a closed two-torus in the interior, is a cobordism of based
links with the same arc and the same normal vectors that is neither a cylinder nor a composite
of two copies of the product cobordism.

For the tubes round the closed curves of a based cobordism: a product of planes is a bundle of
planes, and so are the planes that turn half round while the base point runs once round a circle.

For cobordisms of pairs with a curve, the morphisms of `wink`: the cylinder over the flat
three-torus with the surface `[0, 1] × K` and the curve `[0, 1] × C`, for a link `K` and a curve
`C` that ends on it normally, is a cobordism of pairs with a curve from the torus with `K` and
`C` to itself; it is the cylinder of its object and is glued from two copies of itself.  The
curve of such a cobordism is closed, meets the two ends in the curves of the two objects, and
meets the surface, apart from the arcs where it ends on it, in finitely many points.  It is a
surface: it has no interior point, it contains no open piece of the surface of the cobordism,
and the curve of the product cobordism over a closed curve has a continuous injective map to the
plane, onto an annulus.  The cylinder with the surface over a coordinate circle and, for its
curve, the closed two-torus `t = 1/2, q₀ = 0` is a cobordism whose curve crosses the surface in
one transverse point; it is not a cylinder, not isomorphic to the product cobordism and not
glued from two copies of it.
Isomorphism of triples `(W, S, ω)` is an equivalence relation, so two cobordisms have the same
class exactly when they are isomorphic; isomorphic triples have homeomorphic surfaces and
curves, and a triple isomorphic to a cylinder is a cylinder.  Two
parallel circles with the straight arc from one to the other are a link with a curve; a circle
crossing the link, a single point and the empty link with the empty curve are not.

For oriented links in Euclidean three-space: the unit circle of the plane `z = 0`, run
counterclockwise, is the oriented unknot; the same circle run clockwise is its reverse, and these
are the only two oriented links with this link.  Two coplanar unit circles are oriented
independently: with the second circle run in either sense they are two oriented links, and
neither is the reverse of the other.  The boundary of a square is not a link, as it has corners.
A straight line is not the link of an oriented link, and the vertical field, and the field of unit
tangent vectors that changes its sense at the two points of the circle on the `x`-axis, are not
fields of tangent vectors of one.

For surfaces between oriented links: the cylinder on a link is a smooth surface from the link to
itself, and two surfaces that follow each other are stacked to a third, glued from them. The surface
of a cube, though a flat topological surface, is not one of these surfaces. Every such surface is
the cylinder over either of its ends glued to itself.

For pairs with singular bundle data: the flat three-torus with the empty link and the flat
`SO(3)`-bundle whose holonomies along the first two coordinate circles are the half-turns about
the first two axes is an object; the coordinate two-torus `{q | q 2 = 0}` is a non-integral
surface for it.  If the bundle of the data of an object has a section over the whole
three-manifold, some closed bicollared surface meets the link in an odd number of points; so for
an object with the empty link there is no such section, and the product bundle over the torus
with the empty link is not the data of an object.

For cobordisms with singular bundle data: every object has an identity, the product with the unit
interval, which is glued from two copies of itself; for the Hopf link with its singular flat bundle
the double cover of the surface of the identity has no section.  The identification of the bundles
at the ends determines that of the double covers: it maps the double covers of the end links
bijectively to the part of the double cover of the surface over the ends, and the two sheets over a
link cannot be exchanged while the bundles are identified in the same way off the link.

In the three-sphere, the unit sphere of `ℝ⁴`: a great circle is a smooth link with one
component, the unknot, and the two great circles of the first two and of the last two
coordinates form a smooth link with two components, the Hopf link.

With the standard orientation of the three-sphere, outward normal first, the unknot and the Hopf
link are the objects `(S³, U)` and `(S³, H)`: the unknot is connected, the Hopf link contains it
and is not connected, and it carries singular bundle data that satisfy the non-integral condition.
A tangent vector of the sphere at a point of the unknot is normal to it exactly when its image in
`ℝ⁴` has a component in one of the last two coordinate directions; the velocity of the great circle
is not normal.  The unknot with the base point `(1, 0, 0, 0)` and the tangent vector there with
image `(0, 0, 1, 0)` is the based link `(S³, U, x, v)`.
-/

namespace InstantonFloer

open Set Topology Filter
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

/-! ### Smooth links -/

section SmoothLink

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The empty set is a smooth link: the link with no components. -/
theorem isSmoothLink_empty : IsSmoothLink (∅ : Set Y) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- The image of one smooth embedding of the circle is a smooth link: a knot. -/
theorem isSmoothLink_range {e : Circle → Y}
    (he : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ e) : IsSmoothLink (range e) :=
  ⟨1, fun _ => e, fun _ => he, fun i j h => absurd (Subsingleton.elim i j) h, iUnion_const _⟩

/-- A smooth link is compact: it is a finite union of images of the circle. -/
theorem IsSmoothLink.isCompact {K : Set Y} (h : IsSmoothLink K) : IsCompact K := by
  obtain ⟨n, e, he, -, rfl⟩ := h
  exact isCompact_iUnion fun i => isCompact_range (he i).isEmbedding.continuous

/-- A smooth link in a Hausdorff manifold is a closed set. -/
theorem IsSmoothLink.isClosed [T2Space Y] {K : Set Y} (h : IsSmoothLink K) : IsClosed K :=
  h.isCompact.isClosed

/-- A smooth link is empty or infinite: each component is an injective image of the circle. -/
theorem IsSmoothLink.eq_empty_or_infinite {K : Set Y} (h : IsSmoothLink K) :
    K = ∅ ∨ K.Infinite := by
  obtain ⟨n, e, he, -, rfl⟩ := h
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · exact Or.inl (iUnion_of_empty _)
  · refine Or.inr (Infinite.mono (subset_iUnion (fun i => range (e i)) i) ?_)
    have : Infinite Circle :=
      Circle.argEquiv.infinite_iff.2 (Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
    exact infinite_range_of_injective (he i).isEmbedding.injective

/-- A single point is not a smooth link. -/
theorem not_isSmoothLink_singleton (x : Y) : ¬ IsSmoothLink ({x} : Set Y) := fun h => by
  rcases h.eq_empty_or_infinite with h0 | hinf
  · exact singleton_ne_empty x h0
  · exact hinf (finite_singleton x)

/-- A finite nonempty set is not a smooth link. -/
theorem not_isSmoothLink_of_finite {K : Set Y} (hK : K.Finite) (hne : K.Nonempty) :
    ¬ IsSmoothLink K := fun h => by
  rcases h.eq_empty_or_infinite with h0 | hinf
  · exact hne.ne_empty h0
  · exact hinf hK

/-- The union of two disjoint smooth links is a smooth link, whose components are those of the
two links. -/
theorem IsSmoothLink.union {K L : Set Y} (hK : IsSmoothLink K) (hL : IsSmoothLink L)
    (hd : Disjoint K L) : IsSmoothLink (K ∪ L) := by
  obtain ⟨n, e, he, hde, rfl⟩ := hK
  obtain ⟨m, f, hf, hdf, rfl⟩ := hL
  refine ⟨n + m, fun k => Sum.elim e f (finSumFinEquiv.symm k), fun k => ?_, fun k l hkl => ?_,
    ?_⟩
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    rcases s with i | j
    · exact he i
    · exact hf j
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective l
    have hne : s ≠ s' := fun h => hkl (congrArg _ h)
    simp only [Equiv.symm_apply_apply]
    rcases s with i | j <;> rcases s' with i' | j'
    · exact hde fun h => hne (congrArg Sum.inl h)
    · exact hd.mono (subset_iUnion (fun i => range (e i)) i)
        (subset_iUnion (fun j => range (f j)) j')
    · exact (hd.mono (subset_iUnion (fun i => range (e i)) i')
        (subset_iUnion (fun j => range (f j)) j)).symm
    · exact hdf fun h => hne (congrArg Sum.inr h)
  · ext y
    simp only [mem_iUnion, mem_union, mem_range]
    constructor
    · rintro ⟨k, z, hz⟩
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
      simp only [Equiv.symm_apply_apply] at hz
      rcases s with i | j
      · exact Or.inl ⟨i, z, hz⟩
      · exact Or.inr ⟨j, z, hz⟩
    · rintro (⟨i, z, hz⟩ | ⟨j, z, hz⟩)
      · exact ⟨finSumFinEquiv (Sum.inl i), z, by simpa using hz⟩
      · exact ⟨finSumFinEquiv (Sum.inr j), z, by simpa using hz⟩

/-- A connected smooth link has no cut point: its components are disjoint, so it is a single
knot, and a circle without one of its points is still connected. -/
theorem IsSmoothLink.isPreconnected_diff_singleton [T2Space Y] {K : Set Y} (h : IsSmoothLink K)
    (hK : IsPreconnected K) (x : Y) : IsPreconnected (K \ {x}) := by
  obtain ⟨n, e, he, hd, rfl⟩ := h
  by_cases hx : x ∈ ⋃ i, range (e i)
  · obtain ⟨i₀, z₀, rfl⟩ := mem_iUnion.1 hx
    have hcl : ∀ i, IsClosed (range (e i)) := fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
    have hsub : (⋃ i, range (e i)) ⊆ range (e i₀) := by
      have hcover : (⋃ i, range (e i)) ⊆ range (e i₀) ∪ ⋃ i ∈ {i | i ≠ i₀}, range (e i) := by
        intro y hy
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        by_cases hii : i = i₀
        · exact Or.inl (hii ▸ hi)
        · exact Or.inr (mem_iUnion₂.2 ⟨i, hii, hi⟩)
      have hdisj : (⋃ i, range (e i)) ∩
          (range (e i₀) ∩ ⋃ i ∈ {i | i ≠ i₀}, range (e i)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨-, hy0, hy1⟩
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy1
        exact disjoint_left.1 (hd hi) hyi hy0
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK (range (e i₀))
        (⋃ i ∈ {i | i ≠ i₀}, range (e i)) (hcl i₀)
        ((toFinite _).isClosed_biUnion fun i _ => hcl i) hcover hdisj with h1 | h2
      · exact h1
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h2 hx)
        exact absurd (mem_range_self z₀) (disjoint_left.1 (hd hi) hxi)
    have heq : (⋃ i, range (e i)) \ {e i₀ z₀} = e i₀ '' {z₀}ᶜ := by
      ext y
      constructor
      · rintro ⟨hy, hne⟩
        obtain ⟨z, rfl⟩ := hsub hy
        exact ⟨z, fun hz => hne (congrArg (e i₀) hz), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_iUnion.2 ⟨i₀, z, rfl⟩, fun h => hz ((he i₀).isEmbedding.injective h)⟩
    rw [heq]
    exact (Circle.isPathConnected_compl_singleton z₀).isConnected.isPreconnected.image _
      (he i₀).isEmbedding.continuous.continuousOn
  · rwa [sdiff_singleton_eq_self hx]

end SmoothLink

/-- A coordinate circle of the flat three-torus is a smooth link. -/
theorem isSmoothLink_torus_circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothLink (range (TorusAxis.circle j a)) :=
  isSmoothLink_range (TorusAxis.isSmoothEmbedding_circle j a)

/-- The points of the flat three-torus with second and third coordinate zero form a smooth
link. -/
theorem isSmoothLink_torus_axis :
    IsSmoothLink {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := by
  have h := isSmoothLink_torus_circle 0 0
  rw [TorusAxis.range_circle_zero] at h
  simpa using h

/-- Two parallel coordinate circles of the flat three-torus form a smooth link with two
components. -/
theorem isSmoothLink_torus_two_circles :
    IsSmoothLink ({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪
      {q : FlatTorus 3 | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧ q 2 = 0}) := by
  have h0 := isSmoothLink_torus_circle 0 0
  have h1 := isSmoothLink_torus_circle 0 (EuclideanSpace.single 1 (1 / 2 : ℝ))
  rw [TorusAxis.range_circle_zero] at h0 h1
  have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by
        simp only [zsmul_eq_mul, mul_one] at hn
        linarith
      exact_mod_cast this
    omega
  have hd : Disjoint {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0}
      {q : FlatTorus 3 | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧ q 2 = 0} := by
    rw [Set.disjoint_left]
    rintro q ⟨h, -⟩ ⟨h', -⟩
    exact hne (h'.symm.trans h)
  have h0' : IsSmoothLink {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := by simpa using h0
  have h1' : IsSmoothLink
      {q : FlatTorus 3 | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧ q 2 = 0} := by
    simpa using h1
  exact h0'.union h1' hd

/-- Two coordinate circles of the flat three-torus that cross in one point do not form a smooth
link: their union is connected, and without the crossing point it falls into two pieces. The
components of a link are disjoint. -/
theorem not_isSmoothLink_torus_cross :
    ¬ IsSmoothLink ({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪
      {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0}) := fun h => by
  have hA : IsPreconnected {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := by
    have h0 := TorusAxis.range_circle_zero 0
    simp only [PiLp.zero_apply, QuotientAddGroup.mk_zero] at h0
    rw [← h0]
    exact isPreconnected_range (TorusAxis.isSmoothEmbedding_circle 0 0).isEmbedding.continuous
  have hB : IsPreconnected {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} := by
    have h1 := TorusAxis.range_circle_one 0
    simp only [PiLp.zero_apply, QuotientAddGroup.mk_zero] at h1
    rw [← h1]
    exact isPreconnected_range (TorusAxis.isSmoothEmbedding_circle 1 0).isEmbedding.continuous
  have hcut := h.isPreconnected_diff_singleton
    (hA.union (0 : FlatTorus 3) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hB) 0
  have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by
        simp only [zsmul_eq_mul, mul_one] at hn
        linarith
      exact_mod_cast this
    omega
  have hu : IsOpen {q : FlatTorus 3 | q 0 ≠ 0} :=
    isOpen_ne_fun (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 0) continuous_const
  have hv : IsOpen {q : FlatTorus 3 | q 1 ≠ 0} :=
    isOpen_ne_fun (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1) continuous_const
  have hsub : ({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0}) \
      {0} ⊆ {q : FlatTorus 3 | q 0 ≠ 0} ∪ {q : FlatTorus 3 | q 1 ≠ 0} := by
    rintro q ⟨hq, hq0⟩
    rcases hq with hq | hq
    · refine Or.inl fun h0 => hq0 ?_
      funext i
      fin_cases i
      · exact h0
      · exact hq.1
      · exact hq.2
    · refine Or.inr fun h1 => hq0 ?_
      funext i
      fin_cases i
      · exact hq.1
      · exact h1
      · exact hq.2
  have h0 : Manifold.FlatTorus.proj (EuclideanSpace.single 0 (1 / 2 : ℝ)) ∈
      (({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0}) \ {0}) ∩
        {q : FlatTorus 3 | q 0 ≠ 0} := by
    have h3 : (Manifold.FlatTorus.proj (EuclideanSpace.single 0 (1 / 2 : ℝ)) : FlatTorus 3) 0 =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      simp [Manifold.FlatTorus.proj]
    refine ⟨⟨Or.inl ?_, fun h0 => hne (h3.symm.trans (congrFun h0 0))⟩, ?_⟩
    · simp [Manifold.FlatTorus.proj]
    · simpa [Manifold.FlatTorus.proj] using hne
  have h1 : Manifold.FlatTorus.proj (EuclideanSpace.single 1 (1 / 2 : ℝ)) ∈
      (({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0}) \ {0}) ∩
        {q : FlatTorus 3 | q 1 ≠ 0} := by
    have h3 : (Manifold.FlatTorus.proj (EuclideanSpace.single 1 (1 / 2 : ℝ)) : FlatTorus 3) 1 =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      simp [Manifold.FlatTorus.proj]
    refine ⟨⟨Or.inr ?_, fun h0 => hne (h3.symm.trans (congrFun h0 1))⟩, ?_⟩
    · simp [Manifold.FlatTorus.proj]
    · simpa [Manifold.FlatTorus.proj] using hne
  obtain ⟨q, ⟨hq, -⟩, hq0, hq1⟩ := hcut _ _ hu hv hsub ⟨_, h0⟩ ⟨_, h1⟩
  rcases hq with hq | hq
  · exact hq1 hq.1
  · exact hq0 hq.1

/-! ### Three-manifolds with a link -/

/-- The flat three-torus with its circle through the image of `a` in the first coordinate
direction: a knot in a closed connected oriented three-manifold. -/
noncomputable def torusKnot (a : EuclideanSpace ℝ (Fin 3)) : ThreeManifoldWithLink :=
  ⟨TorusAxis.manifold, range (TorusAxis.circle 0 a), isSmoothLink_torus_circle 0 a⟩

/-- The flat three-torus with the empty link. -/
noncomputable def torusEmpty : ThreeManifoldWithLink :=
  ⟨TorusAxis.manifold, ∅, isSmoothLink_empty⟩

/-- The link of the torus knot is the coordinate circle. -/
theorem torusKnot_link (a : EuclideanSpace ℝ (Fin 3)) :
    (torusKnot a).link = range (TorusAxis.circle 0 a) :=
  rfl

/-- The torus knot through the origin consists of the points with second and third coordinate
zero. -/
theorem torusKnot_link_zero :
    ((torusKnot 0).link : Set (FlatTorus 3)) = {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := by
  change range (TorusAxis.circle 0 0) = _
  simpa using TorusAxis.range_circle_zero 0

/-- The link of a three-manifold with a link is compact. -/
theorem ThreeManifoldWithLink.isCompact_link (X : ThreeManifoldWithLink) : IsCompact X.link :=
  X.isSmoothLink.isCompact

/-- The link of a three-manifold with a link is a closed subset. -/
theorem ThreeManifoldWithLink.isClosed_link (X : ThreeManifoldWithLink) : IsClosed X.link :=
  X.isSmoothLink.isClosed

/-- The link of a three-manifold with a link is empty or infinite; a single point, for
example, is not the link of any object. -/
theorem ThreeManifoldWithLink.link_eq_empty_or_infinite (X : ThreeManifoldWithLink) :
    X.link = ∅ ∨ X.link.Infinite :=
  X.isSmoothLink.eq_empty_or_infinite

/-- The link is part of the object: the torus with a knot and the torus with the empty link
have different links. -/
theorem torusKnot_link_ne_torusEmpty_link (a : EuclideanSpace ℝ (Fin 3)) :
    (torusKnot a).link ≠ torusEmpty.link := fun h => by
  have hm : Manifold.FlatTorus.proj a ∈ (torusKnot a).link := TorusAxis.proj_mem_range_circle 0 a
  rw [h] at hm
  exact absurd hm (notMem_empty _)

/-- A closed connected oriented three-manifold on its own is an object: the flat three-torus
with the empty link. -/
theorem ThreeManifoldWithLink.exists_link_eq_empty : ∃ X : ThreeManifoldWithLink, X.link = ∅ :=
  ⟨torusEmpty, rfl⟩

/-- Every smooth link of a closed connected oriented three-manifold is the link of an object
with that manifold. -/
theorem exists_threeManifoldWithLink (M : OrientedThreeManifold) {K : Set M.Y}
    (hK : IsSmoothLink K) :
    ∃ X : ThreeManifoldWithLink, ∃ h : X.toOrientedThreeManifold = M, h ▸ X.link = K :=
  ⟨⟨M, K, hK⟩, rfl, rfl⟩

/-! ### Normal vectors -/

section NormalVector

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- The zero vector is never normal. -/
theorem not_isNormalVector_zero (L : Set M) (x : M) :
    ¬ IsNormalVector I L x (0 : TangentSpace I x) := fun h => h (Submodule.zero_mem _)

/-- A normal vector is not zero. -/
theorem IsNormalVector.ne_zero {L : Set M} {x : M} {v : TangentSpace I x}
    (h : IsNormalVector I L x v) : v ≠ 0 := fun h0 => not_isNormalVector_zero L x (h0 ▸ h)

/-- A vector normal to a set is normal to every smaller set. -/
theorem IsNormalVector.mono {L L' : Set M} {x : M} {v : TangentSpace I x} (hL : L ⊆ L')
    (h : IsNormalVector I L' x v) : IsNormalVector I L x v := fun hv =>
  h (Submodule.span_mono (by
    rintro w ⟨γ, h0, hγ, hd⟩
    exact ⟨γ, h0, hγ.trans hL, hd⟩) hv)

/-- A nonzero multiple of a normal vector is normal. -/
theorem IsNormalVector.smul {L : Set M} {x : M} {v : TangentSpace I x}
    (h : IsNormalVector I L x v) {c : ℝ} (hc : c ≠ 0) : IsNormalVector I L x (c • v) :=
  fun hv => h (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hv)

/-- No curve stays in the empty set, so every nonzero vector is normal to the empty set. -/
theorem isNormalVector_empty_iff (x : M) (v : TangentSpace I x) :
    IsNormalVector I (∅ : Set M) x v ↔ v ≠ 0 := by
  have h : {w : TangentSpace I x | ∃ γ : ℝ → M, γ 0 = x ∧ γ '' Ici 0 ⊆ (∅ : Set M) ∧
      HasMFDerivWithinAt 𝓘(ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro w ⟨γ, -, hγ, -⟩
    exact hγ ⟨0, mem_Ici.2 le_rfl, rfl⟩
  unfold IsNormalVector
  rw [h, Submodule.span_empty, Submodule.mem_bot]

end NormalVector

/-- In a normed space, the vectors normal to a closed linear subspace at one of its points are
the vectors outside the subspace. -/
theorem isNormalVector_submodule_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {x : E} (hx : x ∈ S) (v : E) :
    IsNormalVector 𝓘(ℝ, E) (S : Set E) x v ↔ v ∉ S := by
  constructor
  · intro h hv
    refine h (Submodule.subset_span ⟨fun t => x + t • v, by simp, ?_, ?_⟩)
    · rintro _ ⟨t, -, rfl⟩
      exact S.add_mem hx (S.smul_mem t hv)
    · exact TangentRay.hasMFDerivWithinAt_line x v (Ici 0)
  · intro hv h
    refine hv (Submodule.span_le.2 ?_ h)
    rintro w ⟨γ, h0, hγ, hd⟩
    exact TangentRay.mem_of_hasMFDerivWithinAt hS
      (fun c _ y hy => S.smul_mem c (S.sub_mem hy hx)) h0 hγ hd

/-- At the end of a closed half-line of the plane, the normal vectors are the vectors off the
line of the half-line: the vector pointing out of the half-line along its line is not normal,
although no curve in the half-line has it as a velocity. -/
theorem isNormalVector_halfLine_iff (v : ℝ × ℝ) :
    IsNormalVector 𝓘(ℝ, ℝ × ℝ) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} (0 : ℝ × ℝ) v ↔ v.2 ≠ 0 := by
  constructor
  · intro h hv
    refine h ?_
    have hmem : ((1, 0) : ℝ × ℝ) ∈ Submodule.span ℝ {w : ℝ × ℝ | ∃ γ : ℝ → ℝ × ℝ, γ 0 = 0 ∧
        γ '' Ici 0 ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
      refine Submodule.subset_span ⟨fun t => (0 : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ), by simp, ?_,
        TangentRay.hasMFDerivWithinAt_line 0 _ (Ici 0)⟩
      rintro _ ⟨t, ht, rfl⟩
      simpa using ht
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by
      ext <;> simp [hv]
    rw [hv']
    exact Submodule.smul_mem _ _ hmem
  · intro hv h
    have hle : Submodule.span ℝ {w : ℝ × ℝ | ∃ γ : ℝ → ℝ × ℝ, γ 0 = 0 ∧
        γ '' Ici 0 ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
        LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨γ, h0, hγ, hd⟩
      have hD : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} :=
        (isClosed_le continuous_const continuous_fst).inter
          (isClosed_eq continuous_snd continuous_const)
      have hw := TangentRay.mem_of_hasMFDerivWithinAt hD (x := (0 : ℝ × ℝ))
        (fun c hc y hy => ⟨by simpa using mul_nonneg hc.le hy.1, by simp [hy.2]⟩) h0 hγ hd
      exact hw.2
    exact hv (hle h)

/-- At the point `(1, 0)` of the union of the two axes of the plane, the vertical vector is
normal: only the curves through the point count, and near it the union is the first axis. -/
theorem isNormalVector_axes :
    IsNormalVector 𝓘(ℝ, ℝ × ℝ) {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} ((1, 0) : ℝ × ℝ)
      ((0, 1) : ℝ × ℝ) := by
  intro h
  have hle : Submodule.span ℝ {w : ℝ × ℝ | ∃ γ : ℝ → ℝ × ℝ, γ 0 = (1, 0) ∧
      γ '' Ici 0 ⊆ {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} ∧
      HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, h0, hγ, hd⟩
    exact TangentRay.snd_eq_zero_of_hasMFDerivWithinAt h0 hγ hd
  have := hle h
  simp at this

/-- At a point of a coordinate circle of the flat three-torus, the normal vectors are the
vectors that do not point in the first coordinate direction. -/
theorem isNormalVector_torus_circle_iff (a v : EuclideanSpace ℝ (Fin 3)) :
    IsNormalVector (𝓡 3) (range (TorusAxis.circle 0 a)) (Manifold.FlatTorus.proj a) v ↔
      v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨hv1, hv2⟩ := not_or.1 hv
    have hv := And.intro (not_not.1 hv1) (not_not.1 hv2)
    refine h ?_
    obtain ⟨γ, h0, hγ, hd⟩ := TorusAxis.exists_ray 0 a
    have hv' : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hv.1, hv.2]
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, h0, hγ, hd⟩)
  · exact fun hv => TorusAxis.notMem_span_circle a _ v hv

/-! ### Based links -/

/-- The flat three-torus with its coordinate circle through the origin, the origin as
basepoint and the second coordinate vector as normal vector: an object of `link*`. -/
noncomputable def torusBasedLink : BasedLink where
  toThreeManifoldWithLink := torusKnot 0
  basepoint := Manifold.FlatTorus.proj 0
  basepoint_mem := TorusAxis.proj_mem_range_circle 0 0
  normal := (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
  isNormal := (isNormalVector_torus_circle_iff 0 _).2 (Or.inl (by simp))

/-- The basepoint of the torus based link is the origin of the torus. -/
theorem torusBasedLink_basepoint : torusBasedLink.basepoint = Manifold.FlatTorus.proj 0 :=
  rfl

/-- The normal vector of the torus based link is the second coordinate vector. -/
theorem torusBasedLink_normal :
    torusBasedLink.normal = (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- The normal vector is part of the object: every vector at the origin that does not point
along the coordinate circle is the normal vector of a based link on the torus knot. -/
theorem exists_basedLink_torusKnot (v : EuclideanSpace ℝ (Fin 3)) (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    ∃ X : BasedLink, X.toThreeManifoldWithLink = torusKnot 0 ∧
      ∃ h : X.Y = FlatTorus 3, h ▸ X.basepoint = Manifold.FlatTorus.proj 0 ∧
        HEq X.normal v :=
  ⟨{ toThreeManifoldWithLink := torusKnot 0
     basepoint := Manifold.FlatTorus.proj 0
     basepoint_mem := TorusAxis.proj_mem_range_circle 0 0
     normal := v
     isNormal := (isNormalVector_torus_circle_iff 0 v).2 hv }, rfl, rfl, rfl, HEq.rfl⟩

/-- The basepoint of a based link lies on the link. -/
theorem BasedLink.basepoint_mem_link (X : BasedLink) : X.basepoint ∈ X.link :=
  X.basepoint_mem

/-- The link of a based link is infinite: it is not empty, and a nonempty link contains a
circle. -/
theorem BasedLink.infinite_link (X : BasedLink) : X.link.Infinite :=
  X.isSmoothLink.eq_empty_or_infinite.resolve_left fun h => by
    have := X.basepoint_mem
    rw [h] at this
    exact this

/-- The normal vector of a based link is not zero. -/
theorem BasedLink.normal_ne_zero (X : BasedLink) : X.normal ≠ 0 :=
  X.isNormal.ne_zero

/-- The normal vector of a based link is not a velocity of a curve that starts at the basepoint
and runs in the link. -/
theorem BasedLink.not_hasMFDerivWithinAt_normal (X : BasedLink) (γ : ℝ → X.Y)
    (h0 : γ 0 = X.basepoint) (hγ : γ '' Ici 0 ⊆ X.link) :
    ¬ HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X.normal) :=
  fun hd => X.isNormal (Submodule.subset_span ⟨γ, h0, hγ, hd⟩)

/-- The first coordinate vector, which is tangent to the coordinate circle, is not normal to it
at the origin, so it is not the normal vector of a based link on the torus knot. -/
theorem not_isNormalVector_torus_single_zero :
    ¬ IsNormalVector (𝓡 3) (torusKnot 0).link (Manifold.FlatTorus.proj 0)
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := fun h => by
  have := (isNormalVector_torus_circle_iff 0 _).1 h
  simp at this

/-- The normal vectors on the torus knot, computed: a based link on the first coordinate circle
of the flat three-torus with the origin as basepoint has a normal vector with a nonzero second or
third coordinate.  With `exists_basedLink_torusKnot` these are exactly the vectors that occur. -/
theorem BasedLink.normal_torus_circle (X : BasedLink)
    (h : X.toOrientedThreeManifold = TorusAxis.manifold)
    (hK : h ▸ X.link = (range (TorusAxis.circle 0 0) : Set TorusAxis.manifold.Y))
    (hx : (h ▸ X.basepoint : TorusAxis.manifold.Y) = Manifold.FlatTorus.proj 0)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : HEq X.normal v) : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  obtain ⟨⟨M, K, hK'⟩, x, hx', n, hn⟩ := X
  cases h
  have hK'' : K = range (TorusAxis.circle 0 0) := hK
  have hx'' : x = Manifold.FlatTorus.proj 0 := hx
  subst hK'' hx''
  cases hv
  exact (isNormalVector_torus_circle_iff 0 _).1 hn

/-! ### Cobordisms of pairs -/

/-- A smooth submanifold of codimension two of a four-manifold with boundary has empty
interior: in a chart that cuts it out by the vanishing of the last two coordinates, every
neighbourhood of one of its points contains points where the third coordinate is not zero. -/
theorem IsSmoothSubmanifold.interior_eq_empty {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] {L : Set W}
    (h : IsSmoothSubmanifold (𝓡∂ (3 + 1)) L) : interior L = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨φ, -, hxφ, hφ⟩ := h.2 x (interior_subset hx)
  have hU : IsOpen (φ '' (φ.source ∩ interior L)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  have hz : ∀ z ∈ φ '' (φ.source ∩ interior L), z.1 2 = 0 := by
    rintro _ ⟨y, ⟨hy, hyL⟩, rfl⟩
    exact (hφ y hy).1 (interior_subset hyL) 2 (by simp)
  let g : ℝ → EuclideanHalfSpace (3 + 1) := fun ε =>
    ⟨(φ x).1 + ε • EuclideanSpace.single 2 1, by simpa using (φ x).2⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = φ x := Subtype.ext (by simp [g])
  have hmem : g ⁻¹' (φ '' (φ.source ∩ interior L)) ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage hg).mem_nhds (by rw [mem_preimage, hg0]; exact ⟨x, ⟨hxφ, hx⟩, rfl⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have h1 : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h2 := hz _ (hball h1)
  have h3 := hz _ (hball (Metric.mem_ball_self hr))
  rw [hg0] at h3
  simp only [g, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one, h3, zero_add] at h2
  linarith

section LinkCobordism

variable {X₁ X₀ : ThreeManifoldWithLink}

/-- The surface of a cobordism of pairs is a closed subset of the cobordism. -/
theorem LinkCobordism.isClosed_surface (c : LinkCobordism X₁ X₀) : IsClosed c.surface :=
  c.isSmoothSubmanifold.1

/-- The surface of a cobordism of pairs is compact. -/
theorem LinkCobordism.isCompact_surface (c : LinkCobordism X₁ X₀) : IsCompact c.surface :=
  c.isClosed_surface.isCompact

/-- A point of the incoming end of a cobordism of pairs lies on the surface exactly when it
lies on the link of the incoming end. -/
theorem LinkCobordism.incl_inl_mem_surface_iff (c : LinkCobordism X₁ X₀) (y : X₁.Y) :
    c.incl (Sum.inl y) ∈ c.surface ↔ y ∈ X₁.link := by
  have h : Sum.inl y ∈ c.incl ⁻¹' c.surface ↔
      Sum.inl y ∈ (Sum.inl '' X₁.link ∪ Sum.inr '' X₀.link : Set (X₁.Y ⊕ X₀.Y)) := by
    rw [c.preimage_incl]
  simpa using h

/-- A point of the outgoing end of a cobordism of pairs lies on the surface exactly when it
lies on the link of the outgoing end. -/
theorem LinkCobordism.incl_inr_mem_surface_iff (c : LinkCobordism X₁ X₀) (y : X₀.Y) :
    c.incl (Sum.inr y) ∈ c.surface ↔ y ∈ X₀.link := by
  have h : Sum.inr y ∈ c.incl ⁻¹' c.surface ↔
      Sum.inr y ∈ (Sum.inl '' X₁.link ∪ Sum.inr '' X₀.link : Set (X₁.Y ⊕ X₀.Y)) := by
    rw [c.preimage_incl]
  simpa using h

/-- The surface of a cobordism of pairs meets the boundary of the cobordism exactly in the
links of the two ends. -/
theorem LinkCobordism.surface_inter_boundary (c : LinkCobordism X₁ X₀) :
    c.surface ∩ (𝓡∂ (3 + 1)).boundary c.W =
      c.incl '' (Sum.inl '' X₁.link ∪ Sum.inr '' X₀.link) := by
  rw [← c.range_incl, ← c.preimage_incl, image_preimage_eq_inter_range]

/-- The surface of a cobordism of pairs has empty interior: it is a surface, not a region of
the four-manifold. -/
theorem LinkCobordism.interior_surface (c : LinkCobordism X₁ X₀) : interior c.surface = ∅ :=
  c.isSmoothSubmanifold.interior_eq_empty

/-- The whole four-manifold is never the surface of a cobordism of pairs. -/
theorem LinkCobordism.surface_ne_univ (c : LinkCobordism X₁ X₀) : c.surface ≠ univ := fun h => by
  have h0 := c.interior_surface
  rw [h, interior_univ] at h0
  obtain ⟨y⟩ : Nonempty X₁.Y := inferInstance
  exact absurd (mem_univ (c.incl (Sum.inl y))) (h0 ▸ notMem_empty _)

/-- If one of the two links is not empty, the surface of a cobordism of pairs between them is
not empty. -/
theorem LinkCobordism.surface_nonempty (c : LinkCobordism X₁ X₀)
    (h : X₁.link.Nonempty ∨ X₀.link.Nonempty) : c.surface.Nonempty := by
  rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨_, (c.incl_inl_mem_surface_iff y).2 hy⟩
  · exact ⟨_, (c.incl_inr_mem_surface_iff y).2 hy⟩

/-- A cobordism of pairs between empty links has a closed surface: it does not meet the
boundary of the cobordism. -/
theorem LinkCobordism.disjoint_surface_boundary (c : LinkCobordism X₁ X₀) (h₁ : X₁.link = ∅)
    (h₀ : X₀.link = ∅) : Disjoint c.surface ((𝓡∂ (3 + 1)).boundary c.W) := by
  rw [disjoint_iff_inter_eq_empty, c.surface_inter_boundary, h₁, h₀]
  simp

/-- Every point of the surface of a cobordism of pairs is a limit of points of the surface that
are not boundary points of the four-manifold: the surface crosses the boundary, and no piece of
it lies along the boundary. -/
theorem LinkCobordism.surface_subset_closure_diff_boundary (c : LinkCobordism X₁ X₀) :
    c.surface ⊆ closure (c.surface \ (𝓡∂ (3 + 1)).boundary c.W) := by
  intro x hx
  obtain ⟨φ, hφ, hxφ, hφS⟩ := c.isSmoothSubmanifold.2 x hx
  let γ : ℝ → EuclideanHalfSpace (3 + 1) := fun ε =>
    ⟨(φ x).1 + |ε| • EuclideanSpace.single 0 1, by
      simpa using add_nonneg (φ x).2 (abs_nonneg ε)⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = φ x := Subtype.ext (by simp [γ])
  have hγt : Tendsto γ (𝓝 0) (𝓝 (φ x)) := hγ0 ▸ hγ.tendsto 0
  have htend : Tendsto (fun ε => φ.symm (γ ε)) (𝓝 0) (𝓝 x) := by
    have h1 := (φ.continuousAt_symm (φ.map_source hxφ)).tendsto.comp hγt
    rwa [φ.left_inv hxφ] at h1
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), γ ε ∈ φ.target :=
    hγt.eventually (φ.open_target.mem_nhds (φ.map_source hxφ))
  rw [mem_closure_iff_frequently]
  refine htend.frequently (((frequently_gt_nhds (0 : ℝ)).and_eventually hev).mono ?_)
  rintro ε ⟨hε, hεt⟩
  have hys : φ.symm (γ ε) ∈ φ.source := φ.map_target hεt
  have hy : φ (φ.symm (γ ε)) = γ ε := φ.right_inv hεt
  refine ⟨(hφS _ hys).2 fun i hi => ?_, fun hb => ?_⟩
  · rw [hy]
    have h1 := (hφS x hxφ).1 hx i hi
    have h2 : i ≠ 0 := by
      rintro rfl
      simp at hi
    change (φ x).1 i + |ε| * (EuclideanSpace.single (0 : Fin (3 + 1)) (1 : ℝ)) i = 0
    change (φ x).1 i = 0 at h1
    rw [h1, PiLp.single_apply, if_neg h2]
    simp
  · have h1 : (𝓡∂ (3 + 1)) (φ (φ.symm (γ ε))) ∈ interior (range (𝓡∂ (3 + 1))) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace, hy]
      change 0 < (φ x).1 0 + |ε| * (EuclideanSpace.single (0 : Fin (3 + 1)) (1 : ℝ)) 0
      have h2 : 0 ≤ (φ x).1 0 := (φ x).2
      have h3 : 0 < |ε| := abs_pos.2 hε.ne'
      simp only [PiLp.single_apply, if_true, mul_one]
      linarith
    have h2 := Manifold.mem_interior_extend_target_of_mem_maximalAtlas (n := ∞) (by simp) hφ
      (IsManifold.chart_mem_maximalAtlas (φ.symm (γ ε))) hys (mem_chart_source _ _)
      (φ.mem_interior_extend_target (φ.map_source hys) h1)
    exact ((𝓡∂ (3 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (ModelWithCorners.isInteriorPoint_iff.2 h2) hb

/-- The surface of a cobordism of pairs does not separate the four-manifold near any of its
points: a continuous function that vanishes exactly on the surface does not take positive and
negative values arbitrarily near a point of it.  In particular a hypersurface, such as a level
set of a function without critical points, is not the surface of a cobordism of pairs. -/
theorem LinkCobordism.not_frequently_pos_and_frequently_neg (c : LinkCobordism X₁ X₀)
    {g : c.W → ℝ} (hg : Continuous g) (h0 : ∀ y, g y = 0 ↔ y ∈ c.surface) {x : c.W}
    (hx : x ∈ c.surface) : ¬ ((∃ᶠ y in 𝓝 x, 0 < g y) ∧ ∃ᶠ y in 𝓝 x, g y < 0) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨φ, -, hxφ, hφ⟩ := c.isSmoothSubmanifold.2 x hx
  refine Manifold.not_exists_chart_slice_of_frequently hg ((h0 x).2 hx) hpos hneg
    ⟨φ, hxφ, fun y hy => (h0 y).trans ((hφ y hy).trans ⟨fun h => ⟨h 2 (by simp), h 3 (by simp)⟩,
      fun h i hi => ?_⟩)⟩
  have hi2 : i = 2 ∨ i = 3 := by
    fin_cases i <;> simp at hi ⊢
  rcases hi2 with rfl | rfl
  · exact h.1
  · exact h.2

end LinkCobordism

/-- The product cobordism of pairs: the cylinder `[0, 1] × ℝ³ / ℤ³` with the surface
`[0, 1] × K`, for the coordinate circle `K` through the image of `a`, from the torus knot to
itself. -/
noncomputable def torusLinkCobordism (a : EuclideanSpace ℝ (Fin 3)) :
    LinkCobordism (torusKnot a) (torusKnot a) where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver (range (TorusAxis.circle 0 a))
  isSmoothSubmanifold :=
    TorusAxis.isSmoothSubmanifold_cylinderOver (TorusAxis.isSmoothSubmanifold_range_circle_zero a)
  preimage_incl := TorusAxis.preimage_incl_cylinderOver _

/-- The surface of the product cobordism of pairs is the product of the segment with the
knot. -/
theorem torusLinkCobordism_surface (a : EuclideanSpace ℝ (Fin 3)) :
    (torusLinkCobordism a).surface = TorusAxis.cylinderOver (torusKnot a).link :=
  rfl

/-- A point `(t, y)` of the cylinder lies on the surface of the product cobordism of pairs
exactly when `y` lies on the knot, whatever the level `t`. -/
theorem ofProd_mem_torusLinkCobordism_surface (a : EuclideanSpace ℝ (Fin 3))
    (t : Icc (0 : ℝ) 1) (y : FlatTorus 3) :
    (ofProd (t, y) : OrientedCylinder.Space 3 (FlatTorus 3)) ∈ (torusLinkCobordism a).surface ↔
      y ∈ (torusKnot a).link :=
  Iff.rfl

/-- The product cobordism of pairs is the cylinder on the torus knot: a diffeomorphism onto
`ℝ³ / ℤ³ × [0, 1]` carries its ends to the two ends of the product and its surface onto
`K × [0, 1]`. -/
theorem torusLinkCobordism_isCylinder (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ, Cobordism.IsCylinder (torusLinkCobordism a).toOrientedCobordism ψ ∧
      ψ '' (torusLinkCobordism a).surface = (torusKnot a).link ×ˢ univ :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver _⟩

/-- The point over the knot at the level `1/2` lies on the surface of the product cobordism of
pairs and is not a boundary point of the cylinder: the surface runs through the interior of the
four-manifold. -/
theorem torusLinkCobordism_mem_surface_diff_boundary (a : EuclideanSpace ℝ (Fin 3)) :
    (ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), Manifold.FlatTorus.proj a) :
      OrientedCylinder.Space 3 (FlatTorus 3)) ∈ (torusLinkCobordism a).surface \
        (𝓡∂ (3 + 1)).boundary (OrientedCylinder.Space 3 (FlatTorus 3)) := by
  refine ⟨(ofProd_mem_torusLinkCobordism_surface a _ _).2 (TorusAxis.proj_mem_range_circle 0 a),
    fun hb => ?_⟩
  obtain ⟨y | y, hy⟩ := TorusAxis.cylinder.range_incl.superset hb
  · have h1 := congrArg (fun p : OrientedCylinder.Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ))
      ((TorusAxis.cylinder_incl_inl y).symm.trans hy)
    have h2 : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := h1
    norm_num [Set.Icc.coe_bot] at h2
  · have h1 := congrArg (fun p : OrientedCylinder.Space 3 (FlatTorus 3) => ((toProd p).1 : ℝ))
      ((TorusAxis.cylinder_incl_inr y).symm.trans hy)
    have h2 : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := h1
    norm_num [Set.Icc.coe_top] at h2

/-- Some cobordism of pairs has a point of its surface that is not a boundary point of the
four-manifold: the surface of a cobordism of pairs is not confined to the two ends. -/
theorem LinkCobordism.exists_mem_surface_notMem_boundary :
    ∃ (X₁ X₀ : ThreeManifoldWithLink) (c : LinkCobordism X₁ X₀), ∃ x ∈ c.surface,
      x ∉ (𝓡∂ (3 + 1)).boundary c.W :=
  ⟨_, _, torusLinkCobordism 0, _, (torusLinkCobordism_mem_surface_diff_boundary 0).1,
    (torusLinkCobordism_mem_surface_diff_boundary 0).2⟩

/-- The cylinder over the flat three-torus with the empty surface: a cobordism of pairs from
the torus with the empty link to itself. -/
noncomputable def torusEmptyCobordism : LinkCobordism torusEmpty torusEmpty where
  toOrientedCobordism := TorusAxis.cylinder
  surface := ∅
  isSmoothSubmanifold := ⟨isClosed_empty, fun x hx => absurd hx (notMem_empty x)⟩
  preimage_incl := by
    change TorusAxis.cylinder.incl ⁻¹' (∅ : Set TorusAxis.cylinder.W) =
      Sum.inl '' (∅ : Set (FlatTorus 3)) ∪ Sum.inr '' (∅ : Set (FlatTorus 3))
    simp

/-- The empty set is not the surface of a cobordism of pairs from the torus knot: the surface
has to reach the knot in the incoming end. -/
theorem torusKnot_surface_ne_empty (a : EuclideanSpace ℝ (Fin 3)) {X : ThreeManifoldWithLink}
    (c : LinkCobordism (torusKnot a) X) : c.surface ≠ ∅ :=
  (c.surface_nonempty (Or.inl ⟨_, TorusAxis.proj_mem_range_circle 0 a⟩)).ne_empty

/-- On the cylinder over the flat three-torus, the product of the segment with the knot is not
the surface of a cobordism of pairs from the torus knot to the torus with the empty link: a
surface that meets the outgoing end has to do so in the link of that end. -/
theorem torusLinkCobordism_surface_not_to_empty (a : EuclideanSpace ℝ (Fin 3))
    (c : LinkCobordism (torusKnot a) torusEmpty) (y : FlatTorus 3) :
    c.incl (Sum.inr y) ∉ c.surface := fun h =>
  absurd ((c.incl_inr_mem_surface_iff y).1 h) (notMem_empty _)

/-! ### Cobordisms of based links -/

/-- In the cylinder over the flat three-torus, a vector with a component in the second or the
third direction of the torus is normal to the product of the segment with a coordinate circle in
the first direction, at every point. -/
theorem isNormalVector_cylinderOver (a : EuclideanSpace ℝ (Fin 3))
    (p : OrientedCylinder.Space 3 (FlatTorus 3)) (v : EuclideanSpace ℝ (Fin (3 + 1)))
    (hv : v 2 ≠ 0 ∨ v 3 ≠ 0) :
    IsNormalVector (𝓡∂ (3 + 1)) (TorusAxis.cylinderOver (range (TorusAxis.circle 0 a))) p v :=
  TorusAxis.notMem_span_cylinderOver a p v hv

/-- The product cobordism of based links: the cylinder `[0, 1] × ℝ³ / ℤ³` with the surface
`[0, 1] × K` for the coordinate circle `K` through the origin, the vertical arc through the
origin and the second coordinate vector of the torus as normal vector field along it, from the
torus based link to itself. -/
noncomputable def torusBasedLinkCobordism : BasedLinkCobordism torusBasedLink torusBasedLink where
  toLinkCobordism := torusLinkCobordism 0
  arc := TorusAxis.arc (Manifold.FlatTorus.proj 0)
  isEmbedding_arc := TorusAxis.isEmbedding_arc _
  range_arc := TorusAxis.range_arc_subset (TorusAxis.proj_mem_range_circle 0 0)
  arc_not_mem_range_incl := TorusAxis.arc_notMem_range_incl _
  normal := fun t => TorusAxis.vertical (EuclideanSpace.single 1 1)
    (TorusAxis.arc (Manifold.FlatTorus.proj 0) t)
  continuous_normal := (TorusAxis.contMDiff_vertical _).continuous.comp
    (TorusAxis.arc (Manifold.FlatTorus.proj 0)).continuous
  isNormal := fun _ => isNormalVector_cylinderOver 0 _ _ (Or.inl (by
    change modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (1 : Fin 3).succ ≠ 0
    rw [modelEquiv_apply_succ]
    simp))
  normal_zero := (TorusAxis.mfderiv_cylinder_incl_inl _ _).symm
  normal_one := (TorusAxis.mfderiv_cylinder_incl_inr _ _).symm
  isSmooth_arc := fun t => by
    obtain ⟨φ, hφ, hpφ, hφy⟩ := TorusAxis.exists_chart_arc
      (TorusAxis.arc (Manifold.FlatTorus.proj 0) t)
    have hK : ∀ q : FlatTorus 3, q ∈ range (TorusAxis.circle 0 0) ↔
        q 1 = (Manifold.FlatTorus.proj 0 : FlatTorus 3) 1 ∧
          q 2 = (Manifold.FlatTorus.proj 0 : FlatTorus 3) 2 := fun q => by
      rw [TorusAxis.range_circle_zero]
      exact Iff.rfl
    exact ⟨φ, hφ, hpφ, fun y hy =>
      ⟨(hK _).trans (hφy y hy).1, TorusAxis.mem_range_arc.trans (hφy y hy).2⟩⟩
  smooth_normal := ⟨univ, TorusAxis.vertical (EuclideanSpace.single 1 1), isOpen_univ,
    subset_univ _, (TorusAxis.contMDiff_vertical _).contMDiffOn, fun _ => rfl⟩
  circles := ∅
  isClosed_circles := isClosed_empty
  circles_subset := empty_subset _
  disjoint_circles := empty_disjoint _
  isSmooth_circles := fun _ h => h.elim
  circleNormal := fun x => x.2.elim
  isNormal_circleNormal := fun x => x.2.elim
  smooth_circleNormal := ⟨∅, fun _ => 0, isOpen_empty, Subset.rfl, fun _ h => h.elim,
    fun x => x.2.elim⟩

/-- The arc of the product cobordism of based links is the vertical arc through the origin. -/
theorem torusBasedLinkCobordism_arc (t : unitInterval) :
    torusBasedLinkCobordism.arc t =
      (ofProd (t, Manifold.FlatTorus.proj 0) : OrientedCylinder.Space 3 (FlatTorus 3)) :=
  rfl

/-- The normal vector field of the product cobordism of based links is the second coordinate
vector of the torus at every point of the arc. -/
theorem torusBasedLinkCobordism_normal (t : unitInterval) :
    torusBasedLinkCobordism.normal t =
      modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) :=
  rfl

/-- The product cobordism of based links is the cylinder on the torus based link: the
diffeomorphism onto `ℝ³ / ℤ³ × [0, 1]` carries the surface onto `K × [0, 1]`, the arc onto
the segment over the basepoint and the normal vector field to the normal vector of the based
link. -/
theorem torusBasedLinkCobordism_isCylinder : torusBasedLinkCobordism.IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver _,
    TorusAxis.image_range_arc _, rfl,
    fun _ => TorusAxis.mfderiv_cylinderDiffeomorph _ (0, EuclideanSpace.single 1 1)⟩

/-- Some cobordism of based links is a cylinder: identity morphisms exist. -/
theorem BasedLinkCobordism.exists_isCylinder :
    ∃ (B : BasedLink) (c : BasedLinkCobordism B B), c.IsCylinder :=
  ⟨torusBasedLink, torusBasedLinkCobordism, torusBasedLinkCobordism_isCylinder⟩

/-- The product cobordism of based links is a composite of two copies of itself: the two halves
of the cylinder carry the surface into itself, the two arcs onto the two halves of the arc and
the normal vector fields to the normal vector field. -/
theorem torusBasedLinkCobordism_isGluing :
    torusBasedLinkCobordism.IsGluing torusBasedLinkCobordism torusBasedLinkCobordism :=
  ⟨OrientedCylinder.lowerHalf, OrientedCylinder.upperHalf, TorusAxis.isGluing_cylinder,
    TorusAxis.preimage_lowerHalf_cylinderOver _, TorusAxis.preimage_upperHalf_cylinderOver _,
    TorusAxis.range_arc_eq_union_image _,
    (((image_empty _).symm.trans (union_empty _).symm).trans (congrArg _ (image_empty _).symm)),
    fun x => x.2.elim, fun x => x.2.elim,
    fun _ _ _ => (TorusAxis.mfderiv_lowerHalf_vertical _ _).symm,
    fun _ _ _ => (TorusAxis.mfderiv_upperHalf_vertical _ _).symm⟩

/-- Some cobordism of based links is a composite of two others: composites exist. -/
theorem BasedLinkCobordism.exists_isGluing :
    ∃ (B₂ B₁ B₀ : BasedLink) (c₁ : BasedLinkCobordism B₂ B₁) (c₂ : BasedLinkCobordism B₁ B₀)
      (c : BasedLinkCobordism B₂ B₀), c₁.IsGluing c₂ c :=
  ⟨_, _, _, _, _, _, torusBasedLinkCobordism_isGluing⟩

/-- The product cobordism of based links with its arc run at a speed with a corner: the
cylinder `[0, 1] × ℝ³ / ℤ³` with the surface `[0, 1] × K`, the vertical arc through the origin
run along the piecewise linear map `TorusAxis.kink` of the segment, and the second coordinate
vector of the torus as normal vector field.  Its arc has the points of the vertical arc, but is
not a smooth curve. -/
noncomputable def torusKinkedCobordism : BasedLinkCobordism torusBasedLink torusBasedLink where
  toLinkCobordism := torusLinkCobordism 0
  arc := (TorusAxis.arc (Manifold.FlatTorus.proj 0)).reparam TorusAxis.kink
    TorusAxis.continuous_kink TorusAxis.kink_zero TorusAxis.kink_one
  isEmbedding_arc := (TorusAxis.isEmbedding_arc _).comp
    (TorusAxis.continuous_kink.isClosedEmbedding TorusAxis.strictMono_kink.injective).isEmbedding
  range_arc := (Path.range_reparam _ TorusAxis.continuous_kink TorusAxis.kink_zero
    TorusAxis.kink_one).subset.trans
      (TorusAxis.range_arc_subset (TorusAxis.proj_mem_range_circle 0 0))
  arc_not_mem_range_incl := fun t h0 h1 =>
    TorusAxis.arc_notMem_range_incl _ (TorusAxis.kink t)
      (by
        have h2 := TorusAxis.strictMono_kink (show (0 : unitInterval) < t from h0)
        rw [TorusAxis.kink_zero] at h2
        exact h2)
      (by
        have h2 := TorusAxis.strictMono_kink (show t < (1 : unitInterval) from h1)
        rw [TorusAxis.kink_one] at h2
        exact h2)
  normal := fun t => TorusAxis.vertical (EuclideanSpace.single 1 1)
    (TorusAxis.arc (Manifold.FlatTorus.proj 0) (TorusAxis.kink t))
  continuous_normal := (TorusAxis.contMDiff_vertical _).continuous.comp
    ((TorusAxis.arc (Manifold.FlatTorus.proj 0)).continuous.comp TorusAxis.continuous_kink)
  isNormal := fun _ => isNormalVector_cylinderOver 0 _ _ (Or.inl (by
    change modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (1 : Fin 3).succ ≠ 0
    rw [modelEquiv_apply_succ]
    simp))
  normal_zero := (TorusAxis.mfderiv_cylinder_incl_inl _ _).symm
  normal_one := (TorusAxis.mfderiv_cylinder_incl_inr _ _).symm
  isSmooth_arc := fun t => by
    obtain ⟨φ, hφ, hpφ, hφy⟩ := TorusAxis.exists_chart_arc
      (TorusAxis.arc (Manifold.FlatTorus.proj 0) (TorusAxis.kink t))
    have hK : ∀ q : FlatTorus 3, q ∈ range (TorusAxis.circle 0 0) ↔
        q 1 = (Manifold.FlatTorus.proj 0 : FlatTorus 3) 1 ∧
          q 2 = (Manifold.FlatTorus.proj 0 : FlatTorus 3) 2 := fun q => by
      rw [TorusAxis.range_circle_zero]
      exact Iff.rfl
    exact ⟨φ, hφ, hpφ, fun y hy => ⟨(hK _).trans (hφy y hy).1,
      (Set.ext_iff.1 (Path.range_reparam _ TorusAxis.continuous_kink TorusAxis.kink_zero
        TorusAxis.kink_one) y).trans (TorusAxis.mem_range_arc.trans (hφy y hy).2)⟩⟩
  smooth_normal := ⟨univ, TorusAxis.vertical (EuclideanSpace.single 1 1), isOpen_univ,
    subset_univ _, (TorusAxis.contMDiff_vertical _).contMDiffOn, fun _ => rfl⟩
  circles := ∅
  isClosed_circles := isClosed_empty
  circles_subset := empty_subset _
  disjoint_circles := empty_disjoint _
  isSmooth_circles := fun _ h => h.elim
  circleNormal := fun x => x.2.elim
  isNormal_circleNormal := fun x => x.2.elim
  smooth_circleNormal := ⟨∅, fun _ => 0, isOpen_empty, Subset.rfl, fun _ h => h.elim,
    fun x => x.2.elim⟩

/-- The arc of the cobordism with a corner is at the level `TorusAxis.kink t` at time `t`. -/
theorem torusKinkedCobordism_arc (t : unitInterval) :
    torusKinkedCobordism.arc t =
      (ofProd (TorusAxis.kink t, Manifold.FlatTorus.proj 0) :
        OrientedCylinder.Space 3 (FlatTorus 3)) :=
  rfl

/-- The arc of the cobordism with a corner has the same points as the arc of the product
cobordism of based links. -/
theorem range_torusKinkedCobordism_arc :
    range torusKinkedCobordism.arc = range torusBasedLinkCobordism.arc :=
  Path.range_reparam _ TorusAxis.continuous_kink TorusAxis.kink_zero TorusAxis.kink_one

/-- The cobordism with a corner is a cylinder on the torus based link, like the product
cobordism: a cylinder is known by the points of its arc and the normal vectors at them, not by
the speed at which the arc is run. -/
theorem torusKinkedCobordism_isCylinder : torusKinkedCobordism.IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver _,
    range_torusKinkedCobordism_arc ▸ TorusAxis.image_range_arc _, rfl,
    fun _ => TorusAxis.mfderiv_cylinderDiffeomorph _ (0, EuclideanSpace.single 1 1)⟩

/-- The cobordism with a corner is a composite of two copies of the product cobordism of based
links: the two halves of the cylinder carry the two arcs onto the points of its arc, and the
normal vectors to its normal vectors. -/
theorem torusKinkedCobordism_isGluing :
    torusBasedLinkCobordism.IsGluing torusBasedLinkCobordism torusKinkedCobordism :=
  ⟨OrientedCylinder.lowerHalf, OrientedCylinder.upperHalf, TorusAxis.isGluing_cylinder,
    TorusAxis.preimage_lowerHalf_cylinderOver _, TorusAxis.preimage_upperHalf_cylinderOver _,
    range_torusKinkedCobordism_arc ▸ TorusAxis.range_arc_eq_union_image _,
    (((image_empty _).symm.trans (union_empty _).symm).trans (congrArg _ (image_empty _).symm)),
    fun x => x.2.elim, fun x => x.2.elim,
    fun _ _ _ => (TorusAxis.mfderiv_lowerHalf_vertical _ _).symm,
    fun _ _ _ => (TorusAxis.mfderiv_upperHalf_vertical _ _).symm⟩

/-- The product cobordism of based links is a composite of the cobordism with a corner and the
product cobordism: the speed of the arc of a piece does not matter either. -/
theorem torusBasedLinkCobordism_isGluing_kinked :
    torusKinkedCobordism.IsGluing torusBasedLinkCobordism torusBasedLinkCobordism :=
  ⟨OrientedCylinder.lowerHalf, OrientedCylinder.upperHalf, TorusAxis.isGluing_cylinder,
    TorusAxis.preimage_lowerHalf_cylinderOver _, TorusAxis.preimage_upperHalf_cylinderOver _,
    range_torusKinkedCobordism_arc.symm ▸ TorusAxis.range_arc_eq_union_image _,
    (((image_empty _).symm.trans (union_empty _).symm).trans (congrArg _ (image_empty _).symm)),
    fun x => x.2.elim, fun x => x.2.elim,
    fun _ _ _ => (TorusAxis.mfderiv_lowerHalf_vertical _ _).symm,
    fun _ _ _ => (TorusAxis.mfderiv_upperHalf_vertical _ _).symm⟩

/-- In the cylinder over the flat three-torus, the vertical vector in the direction of a
coordinate circle is tangent to the product of the segment with that circle: it is not normal
to it, so it is not a value of the normal vector field of a cobordism of based links with this
surface. -/
theorem not_isNormalVector_cylinderOver_vertical (a : EuclideanSpace ℝ (Fin 3))
    (t : Icc (0 : ℝ) 1) :
    ¬ IsNormalVector (𝓡∂ (3 + 1)) (TorusAxis.cylinderOver (range (TorusAxis.circle 0 a)))
      (ofProd (t, Manifold.FlatTorus.proj a) : OrientedCylinder.Space 3 (FlatTorus 3))
      (modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) := fun h => by
  obtain ⟨γ, h0, hγ, hd⟩ := TorusAxis.exists_ray_cylinder a t
  exact h (Submodule.subset_span ⟨γ, h0, hγ, hd⟩)

section BasedLinkCobordism

variable {X₁ X₀ : BasedLink}

/-- The arc of a cobordism of based links runs in the surface. -/
theorem BasedLinkCobordism.arc_mem_surface (c : BasedLinkCobordism X₁ X₀) (t : unitInterval) :
    c.arc t ∈ c.surface :=
  c.range_arc (mem_range_self t)

/-- The arc of a cobordism of based links starts at the basepoint of the incoming link. -/
theorem BasedLinkCobordism.arc_zero (c : BasedLinkCobordism X₁ X₀) :
    c.arc 0 = c.incl (Sum.inl X₁.basepoint) :=
  c.arc.source

/-- The arc of a cobordism of based links ends at the basepoint of the outgoing link. -/
theorem BasedLinkCobordism.arc_one (c : BasedLinkCobordism X₁ X₀) :
    c.arc 1 = c.incl (Sum.inr X₀.basepoint) :=
  c.arc.target

/-- The arc of a cobordism of based links does not pass twice through a point. -/
theorem BasedLinkCobordism.injective_arc (c : BasedLinkCobordism X₁ X₀) :
    Function.Injective c.arc :=
  c.isEmbedding_arc.injective

/-- The two end points of the arc of a cobordism of based links are different: the arc is not
a closed curve. -/
theorem BasedLinkCobordism.arc_zero_ne_arc_one (c : BasedLinkCobordism X₁ X₀) :
    c.arc 0 ≠ c.arc 1 := fun h =>
  absurd (congrArg Subtype.val (c.injective_arc h)) (by simp)

/-- The arc of a cobordism of based links meets the boundary of the cobordism exactly at its
two end points: the boundary of the arc consists of the two basepoints. -/
theorem BasedLinkCobordism.arc_mem_boundary_iff (c : BasedLinkCobordism X₁ X₀)
    (t : unitInterval) : c.arc t ∈ (𝓡∂ (3 + 1)).boundary c.W ↔ t = 0 ∨ t = 1 := by
  rw [← c.range_incl]
  constructor
  · intro h
    by_contra hne
    obtain ⟨h0, h1⟩ := not_or.1 hne
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h' => h0 (Subtype.ext h'.symm)
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h' => h1 (Subtype.ext h')
    exact c.arc_not_mem_range_incl t ht0 ht1 h
  · rintro (rfl | rfl)
    · exact ⟨_, c.arc_zero.symm⟩
    · exact ⟨_, c.arc_one.symm⟩

/-- The normal vector field of a cobordism of based links does not vanish anywhere. -/
theorem BasedLinkCobordism.normal_ne_zero (c : BasedLinkCobordism X₁ X₀) (t : unitInterval) :
    c.normal t ≠ 0 :=
  (c.isNormal t).ne_zero

/-- A value of the normal vector field of a cobordism of based links is not a velocity of a
curve that starts at the point of the arc and runs in the surface. -/
theorem BasedLinkCobordism.not_hasMFDerivWithinAt_normal (c : BasedLinkCobordism X₁ X₀)
    (t : unitInterval) (γ : ℝ → c.W) (h0 : γ 0 = c.arc t) (hγ : γ '' Ici 0 ⊆ c.surface) :
    ¬ HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (c.normal t)) :=
  fun hd => c.isNormal t (Submodule.subset_span ⟨γ, h0, hγ, hd⟩)

/-- The normal vector of the incoming based link, carried into a cobordism of based links by
the inclusion of the incoming end, is normal to the surface at the starting point of the arc:
it is the value of the normal vector field there. -/
theorem BasedLinkCobordism.isNormalVector_incl_inl (c : BasedLinkCobordism X₁ X₀) :
    IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.incl (Sum.inl X₁.basepoint))
      (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (Sum.inl X₁.basepoint) X₁.normal) := by
  have h := c.isNormal 0
  rw [c.normal_zero] at h
  have key : ∀ p : c.W, p = c.incl (Sum.inl X₁.basepoint) →
      ∀ v : EuclideanSpace ℝ (Fin (3 + 1)), IsNormalVector (𝓡∂ (3 + 1)) c.surface p v →
        IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.incl (Sum.inl X₁.basepoint)) v := by
    rintro p rfl v hv
    exact hv
  exact key _ c.arc.source _ h

/-- The normal vector of the outgoing based link, carried into a cobordism of based links by
the inclusion of the outgoing end, is normal to the surface at the end point of the arc: it is
the value of the normal vector field there. -/
theorem BasedLinkCobordism.isNormalVector_incl_inr (c : BasedLinkCobordism X₁ X₀) :
    IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.incl (Sum.inr X₀.basepoint))
      (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (Sum.inr X₀.basepoint) X₀.normal) := by
  have h := c.isNormal 1
  rw [c.normal_one] at h
  have key : ∀ p : c.W, p = c.incl (Sum.inr X₀.basepoint) →
      ∀ v : EuclideanSpace ℝ (Fin (3 + 1)), IsNormalVector (𝓡∂ (3 + 1)) c.surface p v →
        IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.incl (Sum.inr X₀.basepoint)) v := by
    rintro p rfl v hv
    exact hv
  exact key _ c.arc.target _ h

variable {B₂ B₁ B₀ : BasedLink} {c₁ : BasedLinkCobordism B₂ B₁} {c₂ : BasedLinkCobordism B₁ B₀}
  {c : BasedLinkCobordism B₂ B₀}

/-- The surface of a composite of cobordisms of based links is the union of the surfaces of the
two cobordisms, inside the glued four-manifold. -/
theorem BasedLinkCobordism.IsGluing.exists_surface_eq (h : c₁.IsGluing c₂ c) :
    ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
      c.surface = j₁ '' c₁.surface ∪ j₂ '' c₂.surface := by
  obtain ⟨j₁, j₂, hj, h1, h2, -, -⟩ := h
  refine ⟨j₁, j₂, hj, ?_⟩
  have hcov : range j₁ ∪ range j₂ = univ := hj.2.2.2.2.2.2.2.2.1
  ext p
  constructor
  · intro hp
    rcases (hcov ▸ mem_univ p : p ∈ range j₁ ∪ range j₂) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨q, h1 ▸ (show q ∈ j₁ ⁻¹' c.surface from hp), rfl⟩
    · exact Or.inr ⟨q, h2 ▸ (show q ∈ j₂ ⁻¹' c.surface from hp), rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (h1 ▸ hq : q ∈ j₁ ⁻¹' c.surface)
    · exact (h2 ▸ hq : q ∈ j₂ ⁻¹' c.surface)

/-- The arc of a composite of cobordisms of based links passes through the basepoint of the
middle three-manifold, at exactly one time, and there its normal vector is the normal vector of
the middle based link, carried into the first cobordism, or into the second, and on into the
composite. -/
theorem BasedLinkCobordism.IsGluing.exists_arc_seam (h : c₁.IsGluing c₂ c) :
    ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
      ∃! t, c.arc t = j₁ (c₁.incl (Sum.inr B₁.basepoint)) ∧
        c.arc t = j₂ (c₂.incl (Sum.inl B₁.basepoint)) ∧
        c.normal t = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ (c₁.incl (Sum.inr B₁.basepoint))
          (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₁.incl (Sum.inr B₁.basepoint) B₁.normal) ∧
        c.normal t = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ (c₂.incl (Sum.inl B₁.basepoint))
          (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₂.incl (Sum.inl B₁.basepoint) B₁.normal) := by
  obtain ⟨j₁, j₂, hj, -, -, harc, -, -, -, h1, h2⟩ := h
  refine ⟨j₁, j₂, hj, ?_⟩
  have hseam : j₁ (c₁.incl (Sum.inr B₁.basepoint)) = j₂ (c₂.incl (Sum.inl B₁.basepoint)) :=
    hj.2.2.2.2.2.2.2.2.2.2.1 _
  obtain ⟨t, ht⟩ : j₁ (c₁.arc 1) ∈ range c.arc :=
    harc ▸ Or.inl (mem_image_of_mem j₁ (mem_range_self 1))
  have ht1 : c.arc t = j₁ (c₁.incl (Sum.inr B₁.basepoint)) :=
    ht.trans (congrArg j₁ c₁.arc.target)
  have ht2 : c.arc t = j₂ (c₂.arc 0) :=
    (ht1.trans hseam).trans (congrArg j₂ c₂.arc.source).symm
  have h5 : ∀ s : unitInterval, s = 1 →
      mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ (c₁.arc s) (c₁.normal s) =
        mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ (c₁.incl (Sum.inr B₁.basepoint))
          (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₁.incl (Sum.inr B₁.basepoint) B₁.normal) := by
    rintro s rfl
    rw [c₁.normal_one]
    exact congrArg (fun p => mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ p
      (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₁.incl (Sum.inr B₁.basepoint) B₁.normal)) c₁.arc.target
  have h6 : ∀ s : unitInterval, s = 0 →
      mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ (c₂.arc s) (c₂.normal s) =
        mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ (c₂.incl (Sum.inl B₁.basepoint))
          (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₂.incl (Sum.inl B₁.basepoint) B₁.normal) := by
    rintro s rfl
    rw [c₂.normal_zero]
    exact congrArg (fun p => mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ p
      (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c₂.incl (Sum.inl B₁.basepoint) B₁.normal)) c₂.arc.source
  refine ⟨t, ⟨ht1, ht1.trans hseam, (h1 1 t ht).trans (h5 1 rfl),
    (h2 0 t ht2).trans (h6 0 rfl)⟩, fun t' ht' => ?_⟩
  exact c.isEmbedding_arc.injective (ht'.1.trans ht1.symm)

/-- The arc of a composite of cobordisms of based links crosses the middle three-manifold only
at its basepoint: a point of the arc that lies in both pieces is the basepoint of the common
end. -/
theorem BasedLinkCobordism.IsGluing.exists_arc_mem_inter (h : c₁.IsGluing c₂ c) :
    ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
      ∀ t, c.arc t ∈ range j₁ ∩ range j₂ → c.arc t = j₁ (c₁.incl (Sum.inr B₁.basepoint)) := by
  obtain ⟨j₁, j₂, hj, -, -, harc, -, -⟩ := h
  refine ⟨j₁, j₂, hj, fun t ht => ?_⟩
  have hinter : range j₁ ∩ range j₂ = range (fun y => j₁ (c₁.incl (Sum.inr y))) :=
    hj.2.2.2.2.2.2.2.2.2.1
  have hseam : ∀ y, j₁ (c₁.incl (Sum.inr y)) = j₂ (c₂.incl (Sum.inl y)) :=
    hj.2.2.2.2.2.2.2.2.2.2.1
  have hj₁ : Function.Injective j₁ := hj.1.injective
  have hj₂ : Function.Injective j₂ := hj.2.2.2.2.1.injective
  obtain ⟨y, hy⟩ : c.arc t ∈ range (fun y => j₁ (c₁.incl (Sum.inr y))) := hinter ▸ ht
  rcases (harc ▸ mem_range_self t : c.arc t ∈ j₁ '' range c₁.arc ∪ j₂ '' range c₂.arc) with
    ⟨_, ⟨s, rfl⟩, hs⟩ | ⟨_, ⟨s, rfl⟩, hs⟩
  · -- a point of the first arc in the common end is its end point
    have h1 : c₁.arc s = c₁.incl (Sum.inr y) := hj₁ (hs.trans hy.symm)
    have h2 : s = 1 := by
      by_contra hne
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · have hs0 : s = 0 := Subtype.ext h0.symm
        rw [hs0, c₁.arc.source] at h1
        exact Sum.inl_ne_inr (c₁.isClosedEmbedding.injective h1)
      · exact c₁.arc_not_mem_range_incl s h0
          (lt_of_le_of_ne s.2.2 fun h => hne (Subtype.ext h)) ⟨_, h1.symm⟩
    rw [← hs, h2, c₁.arc.target]
  · -- a point of the second arc in the common end is its starting point
    have h1 : c₂.arc s = c₂.incl (Sum.inl y) := hj₂ (hs.trans (hy.symm.trans (hseam y)))
    have h2 : s = 0 := by
      by_contra hne
      rcases eq_or_lt_of_le s.2.2 with h0 | h0
      · have hs1 : s = 1 := Subtype.ext h0
        rw [hs1, c₂.arc.target] at h1
        exact Sum.inr_ne_inl (c₂.isClosedEmbedding.injective h1)
      · exact c₂.arc_not_mem_range_incl s
          (lt_of_le_of_ne s.2.1 fun h => hne (Subtype.ext h.symm)) h0 ⟨_, h1.symm⟩
    rw [← hs, h2, c₂.arc.source, ← hseam]

/-- A point of a cylinder on a based link lies on the arc exactly when the diffeomorphism onto
`Y × [0, 1]` sends it over the basepoint. -/
theorem BasedLinkCobordism.IsCylinder.exists_mem_range_arc_iff {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) :
    ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧
      ∀ p, p ∈ range c.arc ↔ (ψ p).1 = B.basepoint := by
  obtain ⟨ψ, h1, -, h2, -⟩ := h
  refine ⟨ψ, h1, fun p => ?_⟩
  constructor
  · intro hp
    have h3 : ψ p ∈ ({B.basepoint} : Set B.Y) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) :=
      h2 ▸ mem_image_of_mem ψ hp
    exact h3.1
  · intro hp
    have h3 : ψ p ∈ ψ '' range c.arc :=
      h2 ▸ (⟨hp, mem_univ _⟩ : ψ p ∈ ({B.basepoint} : Set B.Y) ×ˢ univ)
    obtain ⟨q, hq, hqp⟩ := h3
    exact ψ.injective hqp ▸ hq

/-- The arc of a cylinder on a based link meets every level of the cylinder exactly once, over
the basepoint. -/
theorem BasedLinkCobordism.IsCylinder.exists_unique_arc_level {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) :
    ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧
      ∀ s : Icc (0 : ℝ) 1, ∃! t, ψ (c.arc t) = (B.basepoint, s) := by
  obtain ⟨ψ, h1, -, h2, -⟩ := h
  refine ⟨ψ, h1, fun s => ?_⟩
  have h3 : ((B.basepoint, s) : B.Y × Icc (0 : ℝ) 1) ∈ ψ '' range c.arc :=
    h2 ▸ (⟨rfl, mem_univ _⟩ : (B.basepoint, s) ∈ ({B.basepoint} : Set B.Y) ×ˢ univ)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h3
  exact ⟨t, ht, fun t' ht' => c.isEmbedding_arc.injective (ψ.injective (ht'.trans ht.symm))⟩

/-- A point of a cylinder on a based link lies on the surface exactly when the diffeomorphism
onto `Y × [0, 1]` sends it over a point of the link. -/
theorem BasedLinkCobordism.IsCylinder.exists_mem_surface_iff {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) :
    ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ∀ p, p ∈ c.surface ↔ (ψ p).1 ∈ B.link := by
  obtain ⟨ψ, h1, h2, -⟩ := h
  refine ⟨ψ, h1, fun p => ?_⟩
  constructor
  · intro hp
    have h3 : ψ p ∈ B.link ×ˢ (univ : Set (Icc (0 : ℝ) 1)) := h2 ▸ mem_image_of_mem ψ hp
    exact h3.1
  · intro hp
    have h3 : ψ p ∈ ψ '' c.surface := h2 ▸ (⟨hp, mem_univ _⟩ : ψ p ∈ B.link ×ˢ univ)
    obtain ⟨q, hq, hqp⟩ := h3
    exact ψ.injective hqp ▸ hq

/-- The diffeomorphism of a cylinder on a based link carries the normal vector field to vectors
that are normal to the link at the basepoint and have no component along the segment. -/
theorem BasedLinkCobordism.IsCylinder.exists_isNormalVector {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) :
    ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ∀ t,
      IsNormalVector (𝓡 3) B.link B.basepoint
        (mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) ψ (c.arc t) (c.normal t)).1 ∧
      (mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) ψ (c.arc t) (c.normal t)).2 = 0 := by
  obtain ⟨ψ, h1, -, -, -, h3⟩ := h
  refine ⟨ψ, h1, fun t => ?_⟩
  rw [h3 t]
  exact ⟨B.isNormal, rfl⟩

end BasedLinkCobordism

section Reparam

variable {B₂ B₁ B₀ : BasedLink}

/-- A cobordism of based links with its arc run at another speed: the arc and the normal vector
field are read through a continuous increasing map `f` of the segment that fixes its two ends.
The four-manifold, the surface, the points of the arc and the normal vectors at them are the
same. -/
def BasedLinkCobordism.reparam (c : BasedLinkCobordism B₁ B₀) (f : unitInterval → unitInterval)
    (hf : Continuous f) (hmono : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    BasedLinkCobordism B₁ B₀ where
  toLinkCobordism := c.toLinkCobordism
  arc := c.arc.reparam f hf h0 h1
  isEmbedding_arc := c.isEmbedding_arc.comp (hf.isClosedEmbedding hmono.injective).isEmbedding
  range_arc := (Path.range_reparam _ hf h0 h1).subset.trans c.range_arc
  arc_not_mem_range_incl := fun t ht0 ht1 =>
    c.arc_not_mem_range_incl (f t)
      (by
        have h2 := hmono (show (0 : unitInterval) < t from ht0)
        rw [h0] at h2
        exact h2)
      (by
        have h2 := hmono (show t < (1 : unitInterval) from ht1)
        rw [h1] at h2
        exact h2)
  normal := fun t => c.normal (f t)
  continuous_normal := c.continuous_normal.comp hf
  isNormal := fun t => c.isNormal (f t)
  normal_zero := by
    have h : ∀ s : unitInterval, s = 0 → c.normal s =
        mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (Sum.inl B₁.basepoint) B₁.normal := by
      rintro s rfl
      exact c.normal_zero
    exact h _ h0
  normal_one := by
    have h : ∀ s : unitInterval, s = 1 → c.normal s =
        mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (Sum.inr B₀.basepoint) B₀.normal := by
      rintro s rfl
      exact c.normal_one
    exact h _ h1
  isSmooth_arc := fun t => by
    obtain ⟨φ, hφ, hpφ, hφy⟩ := c.isSmooth_arc (f t)
    exact ⟨φ, hφ, hpφ, fun y hy => ⟨(hφy y hy).1,
      (Set.ext_iff.1 (Path.range_reparam _ hf h0 h1) y).trans (hφy y hy).2⟩⟩
  smooth_normal := by
    obtain ⟨U, V, hU, hsub, hV, hVn⟩ := c.smooth_normal
    exact ⟨U, V, hU, (Path.range_reparam _ hf h0 h1).subset.trans hsub, hV, fun t => hVn (f t)⟩
  circles := c.circles
  isClosed_circles := c.isClosed_circles
  circles_subset := c.circles_subset
  disjoint_circles := (Path.range_reparam c.arc hf h0 h1).symm ▸ c.disjoint_circles
  isSmooth_circles := c.isSmooth_circles
  circleNormal := c.circleNormal
  isNormal_circleNormal := c.isNormal_circleNormal
  smooth_circleNormal := c.smooth_circleNormal

/-- The surface of a cobordism of based links has points off the arc: around a point of the arc
a chart shows the surface as a plane and the arc as a line in it. -/
theorem BasedLinkCobordism.exists_mem_surface_notMem_range_arc (c : BasedLinkCobordism B₁ B₀) :
    ∃ p ∈ c.surface, p ∉ range c.arc := by
  obtain ⟨φ, -, hxφ, hφ⟩ := c.isSmooth_arc 0
  let γ : ℝ → EuclideanHalfSpace (3 + 1) := fun ε =>
    ⟨(φ (c.arc 0)).1 + ε • EuclideanSpace.single 1 1, by simpa using (φ (c.arc 0)).2⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 = φ (c.arc 0) := Subtype.ext (by simp [γ])
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), γ ε ∈ φ.target :=
    (hγ0 ▸ hγ.tendsto 0 : Tendsto γ (𝓝 0) (𝓝 (φ (c.arc 0)))).eventually
      (φ.open_target.mem_nhds (φ.map_source hxφ))
  obtain ⟨ε, hε, hεt⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually hev).exists
  have hys : φ.symm (γ ε) ∈ φ.source := φ.map_target hεt
  have hy : φ (φ.symm (γ ε)) = γ ε := φ.right_inv hεt
  obtain ⟨h2, h3⟩ := ((hφ _ hxφ).2.1 (mem_range_self 0)).2
  have hc : ∀ i : Fin (3 + 1), (γ ε).1 i =
      (φ (c.arc 0)).1 i + ε * (EuclideanSpace.single (1 : Fin (3 + 1)) (1 : ℝ)) i := fun _ => rfl
  refine ⟨φ.symm (γ ε), (hφ _ hys).1.2 ?_, fun hmem => ?_⟩
  · rw [hy, hc, hc, h2, h3]
    simp
  · have h1 := ((hφ _ hys).2.1 hmem).1
    rw [hy, hc, ((hφ _ hxφ).2.1 (mem_range_self 0)).1] at h1
    simp at h1
    exact hε.ne' h1

variable (c : BasedLinkCobordism B₁ B₀) (f : unitInterval → unitInterval) (hf : Continuous f)
  (hmono : StrictMono f) (h0 : f 0 = 0) (h1 : f 1 = 1)

/-- Running the arc at another speed does not change its points. -/
theorem BasedLinkCobordism.range_reparam_arc :
    range (c.reparam f hf hmono h0 h1).arc = range c.arc :=
  Path.range_reparam _ hf h0 h1

/-- A continuous map of the segment that fixes its two ends is onto. -/
theorem unitInterval_surjective_of_continuous (f : unitInterval → unitInterval)
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) : Function.Surjective f := fun s => by
  have h := intermediate_value_univ (0 : unitInterval) 1 hf
  rw [h0, h1] at h
  exact h ⟨s.2.1, s.2.2⟩

/-- A cobordism of based links with its arc run at another speed is a cylinder exactly when the
cobordism is: being a cylinder does not depend on the speed of the arc. -/
theorem BasedLinkCobordism.reparam_isCylinder_iff {B : BasedLink} (c : BasedLinkCobordism B B)
    (f : unitInterval → unitInterval) (hf : Continuous f) (hmono : StrictMono f) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : (c.reparam f hf hmono h0 h1).IsCylinder ↔ c.IsCylinder := by
  have hsurj := unitInterval_surjective_of_continuous f hf h0 h1
  constructor
  · rintro ⟨ψ, hψ, hS, harc, hc, hn⟩
    refine ⟨ψ, hψ, hS, (c.range_reparam_arc f hf hmono h0 h1) ▸ harc, hc, fun t => ?_⟩
    obtain ⟨s, rfl⟩ := hsurj t
    exact hn s
  · rintro ⟨ψ, hψ, hS, harc, hc, hn⟩
    exact ⟨ψ, hψ, hS, (c.range_reparam_arc f hf hmono h0 h1).symm ▸ harc, hc, fun t => hn (f t)⟩

/-- Three cobordisms of based links with their arcs run at other speeds form a composite exactly
when the cobordisms do: being a composite does not depend on the speeds of the arcs. -/
theorem BasedLinkCobordism.reparam_isGluing_iff (c₁ : BasedLinkCobordism B₂ B₁)
    (c₂ : BasedLinkCobordism B₁ B₀) (c : BasedLinkCobordism B₂ B₀)
    (f₁ f₂ f : unitInterval → unitInterval) (hf₁ : Continuous f₁) (hm₁ : StrictMono f₁)
    (h₁0 : f₁ 0 = 0) (h₁1 : f₁ 1 = 1) (hf₂ : Continuous f₂) (hm₂ : StrictMono f₂)
    (h₂0 : f₂ 0 = 0) (h₂1 : f₂ 1 = 1) (hf : Continuous f) (hm : StrictMono f) (h0 : f 0 = 0)
    (h1 : f 1 = 1) :
    (c₁.reparam f₁ hf₁ hm₁ h₁0 h₁1).IsGluing (c₂.reparam f₂ hf₂ hm₂ h₂0 h₂1)
      (c.reparam f hf hm h0 h1) ↔ c₁.IsGluing c₂ c := by
  have hs₁ := unitInterval_surjective_of_continuous f₁ hf₁ h₁0 h₁1
  have hs₂ := unitInterval_surjective_of_continuous f₂ hf₂ h₂0 h₂1
  have hs := unitInterval_surjective_of_continuous f hf h0 h1
  have e₁ := c₁.range_reparam_arc f₁ hf₁ hm₁ h₁0 h₁1
  have e₂ := c₂.range_reparam_arc f₂ hf₂ hm₂ h₂0 h₂1
  have e := c.range_reparam_arc f hf hm h0 h1
  constructor
  · rintro ⟨j₁, j₂, hj, hS₁, hS₂, harc, hc, hc₁, hc₂, hn₁, hn₂⟩
    refine ⟨j₁, j₂, hj, hS₁, hS₂, ?_, hc, hc₁, hc₂, fun s t hst => ?_, fun s t hst => ?_⟩
    · rw [← e, ← e₁, ← e₂]
      exact harc
    · obtain ⟨s', rfl⟩ := hs₁ s
      obtain ⟨t', rfl⟩ := hs t
      exact hn₁ s' t' hst
    · obtain ⟨s', rfl⟩ := hs₂ s
      obtain ⟨t', rfl⟩ := hs t
      exact hn₂ s' t' hst
  · rintro ⟨j₁, j₂, hj, hS₁, hS₂, harc, hc, hc₁, hc₂, hn₁, hn₂⟩
    refine ⟨j₁, j₂, hj, hS₁, hS₂, ?_, hc, hc₁, hc₂, fun s t hst => hn₁ (f₁ s) (f t) hst,
      fun s t hst => hn₂ (f₂ s) (f t) hst⟩
    rw [e, e₁, e₂]
    exact harc

end Reparam

/-! ### A surface with a second piece -/

section Split

/-- Normality is a local condition: adding to a set a closed set that misses the point does not
change the vectors normal to the set at the point. -/
theorem isNormalVector_union_iff {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {L T : Set M} {x : M} (hT : IsClosed T) (hx : x ∉ T) (v : TangentSpace I x) :
    IsNormalVector I (L ∪ T) x v ↔ IsNormalVector I L x v := by
  unfold IsNormalVector
  rw [Manifold.setOf_velocity_union hT hx]

/-- The product cobordism of based links with a closed two-torus added to its surface: the
cylinder `[0, 1] × ℝ³ / ℤ³` with the surface `[0, 1] × K ∪ T`, for the coordinate circle `K`
through the origin and the two-torus `T` given by `t = 3/4, q₁ = 1/2` in the interior of the
cylinder, with the vertical arc through the origin and the second coordinate vector of the torus
as normal vector field along it.  Its ends, its arc and its normal vector field are those of the
product cobordism `torusBasedLinkCobordism`; its surface has a second piece. -/
noncomputable def torusSplitCobordism : BasedLinkCobordism torusBasedLink torusBasedLink where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver (range (TorusAxis.circle 0 0)) ∪ TorusAxis.sideTorus
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_union_sideTorus
  preimage_incl := TorusAxis.preimage_incl_union_sideTorus
  arc := TorusAxis.arc (Manifold.FlatTorus.proj 0)
  isEmbedding_arc := TorusAxis.isEmbedding_arc _
  range_arc := TorusAxis.range_arc_subset_union_sideTorus
  arc_not_mem_range_incl := TorusAxis.arc_notMem_range_incl _
  normal := fun t => TorusAxis.vertical (EuclideanSpace.single 1 1)
    (TorusAxis.arc (Manifold.FlatTorus.proj 0) t)
  continuous_normal := (TorusAxis.contMDiff_vertical _).continuous.comp
    (TorusAxis.arc (Manifold.FlatTorus.proj 0)).continuous
  isNormal := TorusAxis.vertical_notMem_span_union_sideTorus
  normal_zero := (TorusAxis.mfderiv_cylinder_incl_inl _ _).symm
  normal_one := (TorusAxis.mfderiv_cylinder_incl_inr _ _).symm
  isSmooth_arc := TorusAxis.exists_chart_arc_union_sideTorus
  smooth_normal := ⟨univ, TorusAxis.vertical (EuclideanSpace.single 1 1), isOpen_univ,
    subset_univ _, (TorusAxis.contMDiff_vertical _).contMDiffOn, fun _ => rfl⟩
  circles := ∅
  isClosed_circles := isClosed_empty
  circles_subset := empty_subset _
  disjoint_circles := empty_disjoint _
  isSmooth_circles := fun _ h => h.elim
  circleNormal := fun x => x.2.elim
  isNormal_circleNormal := fun x => x.2.elim
  smooth_circleNormal := ⟨∅, fun _ => 0, isOpen_empty, Subset.rfl, fun _ h => h.elim,
    fun x => x.2.elim⟩

/-- The surface of the cobordism with a second piece is the union of the product of the segment
with the knot and the two-torus. -/
theorem torusSplitCobordism_surface :
    torusSplitCobordism.surface =
      torusBasedLinkCobordism.surface ∪ TorusAxis.sideTorus :=
  rfl

/-- The surface of the cobordism with a second piece is not connected. -/
theorem not_isPreconnected_torusSplitCobordism_surface :
    ¬ IsPreconnected torusSplitCobordism.surface :=
  TorusAxis.not_isPreconnected_union_sideTorus

/-- The surface of a cylinder on a based link with a connected link is connected: it is carried
onto the product of the link with the segment by a homeomorphism. -/
theorem BasedLinkCobordism.IsCylinder.isPreconnected_surface {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) (hB : IsPreconnected B.link) :
    IsPreconnected c.surface := by
  obtain ⟨ψ, -, hs, -⟩ := h
  have h1 : IsPreconnected (ψ '' c.surface) := hs ▸ hB.prod isPreconnected_univ
  have h2 : c.surface = ψ.symm '' (ψ '' c.surface) := by
    rw [← image_comp]
    simp
  rw [h2]
  exact h1.image _ ψ.symm.continuous.continuousOn

/-- The link of the torus based link, a coordinate circle, is connected. -/
theorem isPreconnected_torusBasedLink_link : IsPreconnected torusBasedLink.link :=
  TorusAxis.isPreconnected_range_circle 0 0

/-- **A cobordism of based links between equal ends that is not a cylinder.**  The cobordism
with a second piece has the four-manifold, the ends, the arc and the normal vector field of the
product cobordism, which is a cylinder; but no diffeomorphism onto `ℝ³ / ℤ³ × [0, 1]` carries
its surface onto the product of the knot with the segment, which is connected. -/
theorem not_isCylinder_torusSplitCobordism : ¬ torusSplitCobordism.IsCylinder := fun h =>
  not_isPreconnected_torusSplitCobordism_surface
    (h.isPreconnected_surface isPreconnected_torusBasedLink_link)

/-- The surface of a composite of two cobordisms of based links with connected surfaces is
connected: it is the union of the images of the two surfaces, which meet at the basepoint of
the middle based link. -/
theorem BasedLinkCobordism.IsGluing.isPreconnected_surface {B₂ B₁ B₀ : BasedLink}
    {c₁ : BasedLinkCobordism B₂ B₁} {c₂ : BasedLinkCobordism B₁ B₀}
    {c : BasedLinkCobordism B₂ B₀} (h : c₁.IsGluing c₂ c) (h₁ : IsPreconnected c₁.surface)
    (h₂ : IsPreconnected c₂.surface) : IsPreconnected c.surface := by
  obtain ⟨j₁, j₂, hg, hs₁, hs₂, -⟩ := h
  have hcov : range j₁ ∪ range j₂ = univ := hg.2.2.2.2.2.2.2.2.1
  have hseam : ∀ y, j₁ (c₁.incl (Sum.inr y)) = j₂ (c₂.incl (Sum.inl y)) :=
    hg.2.2.2.2.2.2.2.2.2.2.1
  have hS : c.surface = j₁ '' c₁.surface ∪ j₂ '' c₂.surface := by
    rw [← hs₁, ← hs₂, image_preimage_eq_inter_range, image_preimage_eq_inter_range,
      ← inter_union_distrib_left, hcov, inter_univ]
  rw [hS]
  refine (h₁.image _ hg.1.continuous.continuousOn).union (j₁ (c₁.incl (Sum.inr B₁.basepoint)))
    ⟨_, (c₁.incl_inr_mem_surface_iff _).2 B₁.basepoint_mem, rfl⟩ ?_
    (h₂.image _ hg.2.2.2.2.1.continuous.continuousOn)
  rw [hseam]
  exact ⟨_, (c₂.incl_inl_mem_surface_iff _).2 B₁.basepoint_mem, rfl⟩

/-- The surface of the product cobordism of based links is connected. -/
theorem isPreconnected_torusBasedLinkCobordism_surface :
    IsPreconnected torusBasedLinkCobordism.surface :=
  (TorusAxis.isConnected_cylinderOver 0).isPreconnected

/-- **A cobordism of based links that is not the composite of two given ones.**  The cobordism
with a second piece is not a composite of two copies of the product cobordism, although its
four-manifold is glued from two copies of the cylinder, its arc is the union of the two arcs and
its normal vectors are theirs: no pair of gluing maps pulls its surface back to the surfaces of
the two copies, whose union would be connected. -/
theorem not_isGluing_torusSplitCobordism :
    ¬ torusBasedLinkCobordism.IsGluing torusBasedLinkCobordism torusSplitCobordism := fun h =>
  not_isPreconnected_torusSplitCobordism_surface
    (h.isPreconnected_surface isPreconnected_torusBasedLinkCobordism_surface
      isPreconnected_torusBasedLinkCobordism_surface)

/-- The cobordism with a second piece and the product cobordism differ only in their surfaces:
they have the same arc and the same normal vector field. -/
theorem torusSplitCobordism_arc (t : unitInterval) :
    torusSplitCobordism.arc t = torusBasedLinkCobordism.arc t ∧
      torusSplitCobordism.normal t = torusBasedLinkCobordism.normal t :=
  ⟨rfl, rfl⟩

/-- The cobordism with a second piece, with a closed component added to its curve: the circle
`q₂ = 0` on the two-torus `t = 3/4, q₁ = 1/2`, carrying the second coordinate vector of the torus
as normal vector field. -/
noncomputable def torusCircleCobordism : BasedLinkCobordism torusBasedLink torusBasedLink :=
  { torusSplitCobordism with
    circles := TorusAxis.sideCircle
    isClosed_circles := TorusAxis.isClosed_sideCircle
    circles_subset := TorusAxis.sideCircle_subset
    disjoint_circles := TorusAxis.disjoint_sideCircle
    isSmooth_circles := fun _ hx => TorusAxis.exists_chart_sideCircle hx
    circleNormal := fun x => TorusAxis.vertical (EuclideanSpace.single 1 1) x.1
    isNormal_circleNormal := fun x => TorusAxis.vertical_notMem_span_sideCircle x.2
    smooth_circleNormal := ⟨univ, TorusAxis.vertical (EuclideanSpace.single 1 1), isOpen_univ,
      subset_univ _, (TorusAxis.contMDiff_vertical _).contMDiffOn, fun _ => rfl⟩ }

/-- **The curve of a cobordism of based links may have closed components**, with their own
normal vectors: some cobordism has a point of its curve off the arc. -/
theorem exists_mem_circles_notMem_range_arc :
    ∃ p ∈ torusCircleCobordism.circles, p ∈ torusCircleCobordism.surface ∧
      p ∉ range torusCircleCobordism.arc ∧ p ∉ range torusCircleCobordism.incl := by
  obtain ⟨p, hp⟩ := TorusAxis.sideCircle_nonempty
  exact ⟨p, hp, torusCircleCobordism.circles_subset hp,
    fun h => disjoint_left.1 torusCircleCobordism.disjoint_circles hp (Or.inl h),
    fun h => disjoint_left.1 torusCircleCobordism.disjoint_circles hp (Or.inr h)⟩

/-- The whole curve of a cylinder of based links is connected: it is the segment over the base
point, with no closed component. -/
theorem BasedLinkCobordism.IsCylinder.isPreconnected_curve {B : BasedLink}
    {c : BasedLinkCobordism B B} (h : c.IsCylinder) :
    IsPreconnected (range c.arc ∪ c.circles) := by
  obtain ⟨-, -, -, -, hc, -⟩ := h
  rw [hc, union_empty]
  exact isPreconnected_range c.arc.continuous

/-- The whole curve of the cobordism with a closed component is not connected. -/
theorem not_isPreconnected_torusCircleCobordism_curve :
    ¬ IsPreconnected (range torusCircleCobordism.arc ∪ torusCircleCobordism.circles) := by
  intro h
  obtain ⟨p, hp, -⟩ := exists_mem_circles_notMem_range_arc
  obtain ⟨z, -, hz1, hz2⟩ := (isPreconnected_closed_iff.1 h) _ _
    (isCompact_range torusCircleCobordism.arc.continuous).isClosed
    torusCircleCobordism.isClosed_circles Subset.rfl ⟨_, Or.inl ⟨0, rfl⟩, 0, rfl⟩
    ⟨p, Or.inr hp, hp⟩
  exact disjoint_left.1 torusCircleCobordism.disjoint_circles hz2 (Or.inl hz1)

/-- A cobordism with a closed component is not a cylinder. -/
theorem not_isCylinder_torusCircleCobordism : ¬ torusCircleCobordism.IsCylinder := fun h =>
  not_isPreconnected_torusCircleCobordism_curve h.isPreconnected_curve

/-- A composite has a closed component exactly when one of the two pieces has one. -/
theorem BasedLinkCobordism.IsGluing.circles_nonempty_iff {B₂ B₁ B₀ : BasedLink}
    {c₁ : BasedLinkCobordism B₂ B₁} {c₂ : BasedLinkCobordism B₁ B₀}
    {c : BasedLinkCobordism B₂ B₀} (h : c₁.IsGluing c₂ c) :
    c.circles.Nonempty ↔ c₁.circles.Nonempty ∨ c₂.circles.Nonempty := by
  obtain ⟨j₁, j₂, -, -, -, -, hc, -⟩ := h
  rw [hc, union_nonempty, image_nonempty, image_nonempty]

/-- Two product cobordisms do not compose to a cobordism with a closed component. -/
theorem not_isGluing_torusCircleCobordism :
    ¬ torusBasedLinkCobordism.IsGluing torusBasedLinkCobordism torusCircleCobordism := fun h => by
  obtain ⟨p, hp, -⟩ := exists_mem_circles_notMem_range_arc
  rcases h.circles_nonempty_iff.1 ⟨p, hp⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
  exacts [hq, hq]

/-- The normal vectors of a composite along a closed component are the images of those of its
piece, at every point of that component. -/
theorem BasedLinkCobordism.IsGluing.exists_circleNormal_eq {B₂ B₁ B₀ : BasedLink}
    {c₁ : BasedLinkCobordism B₂ B₁} {c₂ : BasedLinkCobordism B₁ B₀}
    {c : BasedLinkCobordism B₂ B₀} (h : c₁.IsGluing c₂ c) :
    ∀ y : c.circles,
      (∃ (j : c₁.W → c.W) (x : c₁.circles), j x = y ∧
        c.circleNormal y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j x (c₁.circleNormal x)) ∨
      ∃ (j : c₂.W → c.W) (x : c₂.circles), j x = y ∧
        c.circleNormal y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j x (c₂.circleNormal x) := by
  obtain ⟨j₁, j₂, -, -, -, -, hc, h₁, h₂, -⟩ := h
  intro y
  have hy : (y : c.W) ∈ j₁ '' c₁.circles ∪ j₂ '' c₂.circles := hc ▸ y.2
  rcases hy with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
  · exact Or.inl ⟨j₁, ⟨x, hx⟩, hxy, h₁ ⟨x, hx⟩ y hxy.symm⟩
  · exact Or.inr ⟨j₂, ⟨x, hx⟩, hxy, h₂ ⟨x, hx⟩ y hxy.symm⟩

end Split

/-! ### Bundles of planes -/

/-- A product of planes is a bundle of planes: an embedding of `C × ℂ`. -/
theorem isPlaneBundle_of_isEmbedding {C W : Type} [TopologicalSpace C] [TopologicalSpace W]
    {D : C × ℂ → W} (h : IsEmbedding D) : IsPlaneBundle D := by
  refine ⟨⟨fun w => (h.toHomeomorph.symm w).1, continuous_fst.comp h.toHomeomorph.symm.continuous,
    fun p => ?_⟩, fun x => ⟨univ, univ_mem, fun p => D (p.1, p.2), ?_, fun y => .inl fun z => rfl⟩⟩
  · exact congrArg Prod.fst (h.toHomeomorph.symm_apply_apply p)
  · exact h.comp (IsEmbedding.subtypeVal.prodMap .id)

/-- The planes of a bundle of planes are disjoint, and each of them is parametrised injectively. -/
theorem IsPlaneBundle.injective {C W : Type} [TopologicalSpace C] [TopologicalSpace W]
    {D : C × ℂ → W} (h : IsPlaneBundle D) : Function.Injective D := by
  obtain ⟨⟨π, -, hπ⟩, h2⟩ := h
  rintro ⟨x, z⟩ ⟨y, w⟩ hxy
  obtain rfl : x = y :=
    (hπ (x, z)).symm.trans ((congrArg π (Subtype.ext hxy)).trans (hπ (y, w)))
  obtain ⟨U, hU, E, hE, h3⟩ := h2 x
  let a : U := ⟨x, mem_of_mem_nhds hU⟩
  rcases h3 a with h3 | h3
  · exact Prod.ext rfl (congrArg (fun p : U × ℂ => p.2) (hE.injective (a₁ := (a, z)) (a₂ := (a, w))
      (by rw [h3, h3]; exact hxy)))
  · refine Prod.ext rfl ((starRingEnd ℂ).injective (congrArg (fun p : U × ℂ => p.2)
      (hE.injective (a₁ := (a, starRingEnd ℂ z)) (a₂ := (a, starRingEnd ℂ w))
        (by rw [h3, h3]; simpa using hxy))))

/-- The planes in `ℝ × ℂ` spanned by the first axis and by a line of `ℂ` that makes half a turn
while the base point runs once round the circle are a bundle of planes: after one round a plane
comes back reflected in its real axis. -/
theorem isPlaneBundle_halfTurn : IsPlaneBundle fun p : Circle × ℂ =>
    ((p.1, p.2.re, p.2.im * Circle.exp (Complex.arg p.1 / 2)) : Circle × ℝ × ℂ) := by
  refine ⟨⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val, fun p => rfl⟩, fun u => ?_⟩
  let s : Circle → Circle := fun v => Circle.exp (Complex.arg v / 2)
  let t : Circle → Circle := fun v => s u * s (u⁻¹ * v)
  let U : Set Circle := {v : Circle | ((u⁻¹ * v : Circle) : ℂ) ∈ Complex.slitPlane}
  have hs : ∀ v, s v * s v = v := fun v => by
    show Circle.exp _ * Circle.exp _ = v
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]
  have hU : U ∈ 𝓝 u :=
    (Complex.isOpen_slitPlane.preimage (by fun_prop)).mem_nhds (by simp)
  have ht : Continuous fun v : U => t v :=
    continuous_const.mul (Circle.exp.continuous.comp
      ((continuous_iff_continuousAt.2 fun v : U => (Complex.continuousAt_arg v.2).comp
        (f := fun v : U => ((u⁻¹ * v : Circle) : ℂ)) (by fun_prop)).div_const 2))
  have hts : ∀ v, (t v : ℂ) = s v ∨ (t v : ℂ) = -s v := fun v => by
    have h1 : t v * t v = v := by
      show s u * s (u⁻¹ * v) * (s u * s (u⁻¹ * v)) = v
      rw [mul_mul_mul_comm, hs, hs, mul_inv_cancel_left]
    refine mul_self_eq_mul_self_iff.1 ?_
    rw [← Circle.coe_mul, ← Circle.coe_mul, h1, hs]
  have hc : Continuous ((↑) : Circle → ℂ) := by fun_prop
  refine ⟨U, hU, fun p => (p.1, p.2.re, p.2.im * t p.1), ?_, fun v => ?_⟩
  · have hE : IsEmbedding fun p : U × ℂ => ((p.1, p.2.re, p.2.im * (t p.1 : ℂ)) : U × ℝ × ℂ) := by
      refine Function.LeftInverse.isEmbedding (f := fun q : U × ℝ × ℂ =>
        (q.1, (⟨q.2.1, (q.2.2 * ((t q.1)⁻¹ : Circle)).re⟩ : ℂ))) (fun p => ?_) ?_ ?_
      · have h1 : (p.2.im * (t p.1 : ℂ)) * ((t p.1)⁻¹ : Circle) = p.2.im := by
          rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
        exact Prod.ext rfl (Complex.ext rfl (by simp only [h1, Complex.ofReal_re]))
      · refine continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk (Complex.continuous_re.comp
            ((continuous_snd.comp continuous_snd).mul
              (hc.comp (ht.inv.comp continuous_fst))))))
      · exact continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
          ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
            (hc.comp (ht.comp continuous_fst))))
    exact (IsEmbedding.subtypeVal.prodMap .id).comp hE
  · rcases hts v with h | h
    · exact .inl fun z => by simp [h, s]
    · exact .inr fun z => by simp [h, s]

/-! ### Cobordisms of pairs with a curve -/

section CurveLinkCobordism

variable {X₂ X₁ X₀ : LinkWithCurve}

/-- The curve of a cobordism of pairs with a curve is a closed subset of the cobordism. -/
theorem CurveLinkCobordism.isClosed_curve (c : CurveLinkCobordism X₁ X₀) : IsClosed c.curve :=
  c.isCobordismCurve.1

/-- The curve of a cobordism of pairs with a curve is compact. -/
theorem CurveLinkCobordism.isCompact_curve (c : CurveLinkCobordism X₁ X₀) : IsCompact c.curve :=
  c.isClosed_curve.isCompact

/-- A point of the incoming end of a cobordism of pairs with a curve lies on the curve of the
cobordism exactly when it lies on the curve of the incoming end. -/
theorem CurveLinkCobordism.incl_inl_mem_curve_iff (c : CurveLinkCobordism X₁ X₀) (y : X₁.Y) :
    c.incl (Sum.inl y) ∈ c.curve ↔ y ∈ X₁.curve := by
  have h : Sum.inl y ∈ c.incl ⁻¹' c.curve ↔
      Sum.inl y ∈ (Sum.inl '' X₁.curve ∪ Sum.inr '' X₀.curve : Set (X₁.Y ⊕ X₀.Y)) := by
    rw [c.isCobordismCurve.2.2.1]
  simpa using h

/-- A point of the outgoing end of a cobordism of pairs with a curve lies on the curve of the
cobordism exactly when it lies on the curve of the outgoing end. -/
theorem CurveLinkCobordism.incl_inr_mem_curve_iff (c : CurveLinkCobordism X₁ X₀) (y : X₀.Y) :
    c.incl (Sum.inr y) ∈ c.curve ↔ y ∈ X₀.curve := by
  have h : Sum.inr y ∈ c.incl ⁻¹' c.curve ↔
      Sum.inr y ∈ (Sum.inl '' X₁.curve ∪ Sum.inr '' X₀.curve : Set (X₁.Y ⊕ X₀.Y)) := by
    rw [c.isCobordismCurve.2.2.1]
  simpa using h

/-- The curve of a cobordism of pairs with a curve meets the boundary of the cobordism exactly in
the curves of the two ends: its boundary in the ends is made of `ω₁` and `ω₀`. -/
theorem CurveLinkCobordism.curve_inter_boundary (c : CurveLinkCobordism X₁ X₀) :
    c.curve ∩ (𝓡∂ (3 + 1)).boundary c.W =
      c.incl '' (Sum.inl '' X₁.curve ∪ Sum.inr '' X₀.curve) := by
  rw [← c.range_incl, ← c.isCobordismCurve.2.2.1, image_preimage_eq_inter_range]

/-- If the curve of one of the two ends is not empty, the curve of a cobordism of pairs with a
curve between them is not empty. -/
theorem CurveLinkCobordism.curve_nonempty (c : CurveLinkCobordism X₁ X₀)
    (h : X₁.curve.Nonempty ∨ X₀.curve.Nonempty) : c.curve.Nonempty := by
  rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨_, (c.incl_inl_mem_curve_iff y).2 hy⟩
  · exact ⟨_, (c.incl_inr_mem_curve_iff y).2 hy⟩

/-- The curve of a cobordism of pairs with a curve meets the surface, apart from the arcs where
it ends on the surface normally, in finitely many points: the points of the curve on the
surface near which the curve is not a half-plane ending on the surface form a finite set. -/
theorem CurveLinkCobordism.finite_transverse_points (c : CurveLinkCobordism X₁ X₀) :
    {x ∈ c.curve ∩ c.surface | ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ c.W,
      x ∈ φ.source ∧ ∀ y ∈ φ.source, (y ∈ c.surface ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ c.curve ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2)}.Finite := by
  obtain ⟨F, hF⟩ := c.isCobordismCurve.2.2.2
  refine F.finite_toSet.subset fun x hx => ?_
  rcases hF x hx.1 with h | h
  · exact h.1
  · exact absurd h.2 hx.2

/-- The curve of a cobordism of pairs with a curve has no interior point: it is a surface in a
four-manifold. -/
theorem CurveLinkCobordism.interior_curve (c : CurveLinkCobordism X₁ X₀) :
    interior c.curve = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hxC : x ∈ c.curve := interior_subset hx
  have hU : interior c.curve ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  by_cases hxS : x ∈ c.surface
  · obtain ⟨F, hF⟩ := c.isCobordismCurve.2.2.2
    rcases hF x ⟨hxC, hxS⟩ with ⟨-, φ, -, hxφ, hφ⟩ | ⟨-, φ, -, hxφ, hφ⟩
    · obtain ⟨y, hy, hyU, hlt, -⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 1 hU
      exact hlt.ne' ((hφ y hy).2.1 (interior_subset hyU)).2
    · obtain ⟨y, hy, hyU, hlt, -⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 1 hU
      have h1 := ((hφ y hy).2.1 (interior_subset hyU)).1
      have h2 := ((hφ x hxφ).2.1 hxC).1
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
  · obtain ⟨φ, -, hxφ, hφ⟩ := c.isCobordismCurve.2.1 x ⟨hxC, hxS⟩
    obtain ⟨y, hy, hyU, hlt, -⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 2 hU
    have h1 := ((hφ y hy).1 (interior_subset hyU)).1
    have h2 := ((hφ x hxφ).1 hxC).1
    rw [h1, h2] at hlt
    exact lt_irrefl _ hlt

/-- The curve of a cobordism of pairs with a curve contains no open piece of the surface: every
point of the surface is a limit of points of the surface that do not lie on the curve. -/
theorem CurveLinkCobordism.surface_subset_closure_diff_curve (c : CurveLinkCobordism X₁ X₀) :
    c.surface ⊆ closure (c.surface \ c.curve) := by
  intro x hxS
  by_cases hxC : x ∈ c.curve
  · refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨F, hF⟩ := c.isCobordismCurve.2.2.2
    rcases hF x ⟨hxC, hxS⟩ with ⟨-, φ, -, hxφ, hφ⟩ | ⟨-, φ, -, hxφ, hφ⟩
    · obtain ⟨y, hy, hyU, hlt, heq⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 1 hU
      have hS := (hφ x hxφ).1.1 hxS
      exact ⟨y, hyU, (hφ y hy).1.2 ⟨(heq 2 (by decide)).trans hS.1,
        (heq 3 (by decide)).trans hS.2⟩, fun hyC => hlt.ne' ((hφ y hy).2.1 hyC).2⟩
    · obtain ⟨y, hy, hyU, hlt, heq⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 1 hU
      have hS := (hφ x hxφ).1.1 hxS
      refine ⟨y, hyU, (hφ y hy).1.2 ⟨(heq 2 (by decide)).trans hS.1,
        (heq 3 (by decide)).trans hS.2⟩, fun hyC => ?_⟩
      have h1 := ((hφ y hy).2.1 hyC).1
      have h2 := ((hφ x hxφ).2.1 hxC).1
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
  · exact subset_closure ⟨hxS, hxC⟩

/-- The surface of a cobordism of pairs with a curve between objects of which one has a link
that is not empty cannot serve as its curve. -/
theorem CurveLinkCobordism.curve_ne_surface (c : CurveLinkCobordism X₁ X₀)
    (h : X₁.link.Nonempty ∨ X₀.link.Nonempty) : c.curve ≠ c.surface := by
  intro heq
  obtain ⟨x, hx⟩ := LinkCobordism.surface_nonempty c.toLinkCobordism h
  have hmem := c.surface_subset_closure_diff_curve hx
  rw [heq, sdiff_self, closure_empty] at hmem
  exact hmem

/-! #### Isomorphic triples -/

/-- A cobordism of pairs with a curve is isomorphic to itself, by the identity. -/
theorem CurveLinkCobordism.Equiv.refl (c : CurveLinkCobordism X₁ X₀) : c.Equiv c :=
  ⟨OrientedCobordism.Iso.refl _, image_id _, image_id _⟩

/-- The inverse of an isomorphism of triples `(W, S, ω)` is an isomorphism. -/
theorem CurveLinkCobordism.Equiv.symm {c c' : CurveLinkCobordism X₁ X₀} (h : c.Equiv c') :
    c'.Equiv c := by
  obtain ⟨ψ, h1, h2⟩ := h
  refine ⟨ψ.symm, ?_, ?_⟩
  · rw [← h1]
    exact ψ.toDiffeomorph.toEquiv.symm_image_image _
  · rw [← h2]
    exact ψ.toDiffeomorph.toEquiv.symm_image_image _

/-- The composite of two isomorphisms of triples `(W, S, ω)` is an isomorphism. -/
theorem CurveLinkCobordism.Equiv.trans {c c' c'' : CurveLinkCobordism X₁ X₀} (h : c.Equiv c')
    (h' : c'.Equiv c'') : c.Equiv c'' := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨ψ', h1', h2'⟩ := h'
  refine ⟨ψ.trans ψ', ?_, ?_⟩
  · rw [← h1', ← h1, image_image]
    rfl
  · rw [← h2', ← h2, image_image]
    rfl

/-- Isomorphism of triples `(W, S, ω)` is an equivalence relation on the cobordisms of pairs with
a curve between two objects. -/
theorem CurveLinkCobordism.equivalence_equiv :
    Equivalence fun c c' : CurveLinkCobordism X₁ X₀ => c.Equiv c' :=
  ⟨CurveLinkCobordism.Equiv.refl, CurveLinkCobordism.Equiv.symm, CurveLinkCobordism.Equiv.trans⟩

/-- Two cobordisms of pairs with a curve give the same morphism of `wink`, the same class, exactly
when they are isomorphic as triples `(W, S, ω)`. -/
theorem CurveLinkCobordismClass.mk_eq_mk_iff (c c' : CurveLinkCobordism X₁ X₀) :
    (Quot.mk _ c : CurveLinkCobordismClass X₁ X₀) = Quot.mk _ c' ↔ c.Equiv c' :=
  ⟨fun h => CurveLinkCobordism.equivalence_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every morphism of `wink` is the class of a cobordism of pairs with a curve. -/
theorem CurveLinkCobordismClass.exists_mk_eq (f : CurveLinkCobordismClass X₁ X₀) :
    ∃ c : CurveLinkCobordism X₁ X₀, Quot.mk _ c = f :=
  Quot.exists_rep f

/-- Isomorphic triples have homeomorphic curves: an isomorphism carries the curve of one onto
the curve of the other, and the surface onto the surface. -/
theorem CurveLinkCobordism.Equiv.exists_homeomorph {c c' : CurveLinkCobordism X₁ X₀}
    (h : c.Equiv c') : ∃ e : c.W ≃ₜ c'.W, e '' c.surface = c'.surface ∧ e '' c.curve = c'.curve ∧
      ∀ y, e (c.incl y) = c'.incl y := by
  obtain ⟨ψ, h1, h2⟩ := h
  exact ⟨ψ.toDiffeomorph.toHomeomorph, h1, h2, ψ.comp_incl⟩

/-- Whether the curve is empty depends only on the class of a cobordism of pairs with a
curve. -/
theorem CurveLinkCobordism.Equiv.curve_eq_empty_iff {c c' : CurveLinkCobordism X₁ X₀}
    (h : c.Equiv c') : c.curve = ∅ ↔ c'.curve = ∅ := by
  obtain ⟨ψ, -, h2⟩ := h
  rw [← h2, image_eq_empty]

/-! #### Composition and identities -/

/-- When a cobordism of pairs with a curve is glued from two, its surface is the union of the
surfaces of the two pieces and its curve is the union of their curves. -/
theorem CurveLinkCobordism.IsGluing.exists_union_eq {c₁ : CurveLinkCobordism X₂ X₁}
    {c₂ : CurveLinkCobordism X₁ X₀} {c : CurveLinkCobordism X₂ X₀} (h : c₁.IsGluing c₂ c) :
    ∃ (j₁ : c₁.W → c.W) (j₂ : c₂.W → c.W), Function.Injective j₁ ∧ Function.Injective j₂ ∧
      c.surface = j₁ '' c₁.surface ∪ j₂ '' c₂.surface ∧
      c.curve = j₁ '' c₁.curve ∪ j₂ '' c₂.curve := by
  obtain ⟨j₁, j₂, hj, hs₁, hs₂, hc₁, hc₂⟩ := h
  have hcover : ∀ s : Set c.W, s = j₁ '' (j₁ ⁻¹' s) ∪ j₂ '' (j₂ ⁻¹' s) := fun s => by
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
      hj.2.2.2.2.2.2.2.2.1, inter_univ]
  refine ⟨j₁, j₂, hj.1.injective, hj.2.2.2.2.1.injective, ?_, ?_⟩
  · rw [← hs₁, ← hs₂]
    exact hcover _
  · rw [← hc₁, ← hc₂]
    exact hcover _

/-- Being a composite depends only on the isomorphism class of the composite: a cobordism of
pairs with a curve that is isomorphic to a composite of two cobordisms is a composite of
them. -/
theorem CurveLinkCobordism.IsGluing.of_equiv {c₁ : CurveLinkCobordism X₂ X₁}
    {c₂ : CurveLinkCobordism X₁ X₀} {c c' : CurveLinkCobordism X₂ X₀} (h : c₁.IsGluing c₂ c)
    (he : c.Equiv c') : c₁.IsGluing c₂ c' := by
  obtain ⟨j₁, j₂, hj, hs₁, hs₂, hc₁, hc₂⟩ := h
  obtain ⟨ψ, h1, h2⟩ := he
  have hpre : ∀ (s : Set c.W) (s' : Set c'.W), ψ.toDiffeomorph '' s = s' →
      ψ.toDiffeomorph ⁻¹' s' = s := by
    rintro s _ rfl
    exact preimage_image_eq _ ψ.toDiffeomorph.injective
  refine ⟨ψ.toDiffeomorph ∘ j₁, ψ.toDiffeomorph ∘ j₂, hj.comp_iso ψ, ?_, ?_, ?_, ?_⟩
  · rw [preimage_comp, hpre _ _ h1, hs₁]
  · rw [preimage_comp, hpre _ _ h1, hs₂]
  · rw [preimage_comp, hpre _ _ h2, hc₁]
  · rw [preimage_comp, hpre _ _ h2, hc₂]

/-- A cobordism of pairs with a curve that is isomorphic to a cylinder is a cylinder. -/
theorem CurveLinkCobordism.IsCylinder.of_equiv {X : LinkWithCurve} {c c' : CurveLinkCobordism X X}
    (hc : c.IsCylinder) (h : c.Equiv c') : c'.IsCylinder := by
  obtain ⟨ψ, hψ, hs, hk⟩ := hc
  obtain ⟨χ, h1, h2⟩ := h
  refine ⟨χ.toDiffeomorph.symm.trans ψ, hψ.of_iso χ, ?_, ?_⟩
  · rw [← hs, ← h1, image_image]
    exact congrArg (fun f => f '' c.surface)
      (funext fun w => congrArg ψ (χ.toDiffeomorph.symm_apply_apply w))
  · rw [← hk, ← h2, image_image]
    exact congrArg (fun f => f '' c.curve)
      (funext fun w => congrArg ψ (χ.toDiffeomorph.symm_apply_apply w))

/-- The curve of a cylinder is empty exactly when the curve of its object is empty. -/
theorem CurveLinkCobordism.IsCylinder.curve_eq_empty_iff {X : LinkWithCurve}
    {c : CurveLinkCobordism X X} (hc : c.IsCylinder) : c.curve = ∅ ↔ X.curve = ∅ := by
  obtain ⟨ψ, -, -, hk⟩ := hc
  rw [← image_eq_empty (f := ψ), hk, prod_eq_empty_iff]
  simp

end CurveLinkCobordism

/-! #### The product cobordism over the flat three-torus -/

/-- The flat three-torus with a link `K` and a curve `C`, as an object of `wink`. -/
noncomputable def torusCurveObject (K C : Set (FlatTorus 3)) (hK : IsSmoothLink K)
    (h : IsLinkCurve K C) : LinkWithCurve :=
  ⟨⟨TorusAxis.manifold, K, hK⟩, C, h⟩

/-- The product cobordism of pairs with a curve: the cylinder `[0, 1] × ℝ³ / ℤ³` with the
surface `[0, 1] × K` and the curve `[0, 1] × C`, from the torus with the link `K` and the curve
`C` to itself. -/
noncomputable def torusCurveCylinder (K C : Set (FlatTorus 3)) (hK : IsSmoothLink K)
    (h : IsLinkCurve K C) (hS : IsSmoothSubmanifold (𝓡 3) K) :
    CurveLinkCobordism (torusCurveObject K C hK h) (torusCurveObject K C hK h) where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver K
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_cylinderOver hS
  preimage_incl := TorusAxis.preimage_incl_cylinderOver K
  curve := TorusAxis.cylinderOver C
  isCobordismCurve := isCobordismCurve_cylinderOver TorusAxis.closedManifold h.1.1 h.1.2.1 h.1.2.2

section TorusCurveCylinder

variable (K C : Set (FlatTorus 3)) (hK : IsSmoothLink K) (h : IsLinkCurve K C)
  (hS : IsSmoothSubmanifold (𝓡 3) K)

/-- A point `(t, y)` of the cylinder lies on the curve of the product cobordism exactly when `y`
lies on the curve `C`, whatever the level `t`. -/
theorem ofProd_mem_torusCurveCylinder_curve (t : Icc (0 : ℝ) 1) (y : FlatTorus 3) :
    (ofProd (t, y) : OrientedCylinder.Space 3 (FlatTorus 3)) ∈
      (torusCurveCylinder K C hK h hS).curve ↔ y ∈ C :=
  Iff.rfl

/-- A point `(t, y)` of the cylinder lies on the surface of the product cobordism exactly when
`y` lies on the link `K`, whatever the level `t`. -/
theorem ofProd_mem_torusCurveCylinder_surface (t : Icc (0 : ℝ) 1) (y : FlatTorus 3) :
    (ofProd (t, y) : OrientedCylinder.Space 3 (FlatTorus 3)) ∈
      (torusCurveCylinder K C hK h hS).surface ↔ y ∈ K :=
  Iff.rfl

/-- The product cobordism is the identity of its object: a diffeomorphism onto
`ℝ³ / ℤ³ × [0, 1]` carries its ends to the two ends of the product, its surface onto
`K × [0, 1]` and its curve onto `C × [0, 1]`. -/
theorem torusCurveCylinder_isCylinder : (torusCurveCylinder K C hK h hS).IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver K,
    TorusAxis.image_cylinderOver C⟩

/-- The product cobordism is glued from two copies of itself: the first goes onto the lower half
`[0, 1/2] × ℝ³ / ℤ³` by `(t, y) ↦ (t / 2, y)`, the second onto the upper half by
`(t, y) ↦ ((1 + t) / 2, y)`, and each half of the surface and of the curve is again the product
with `K` and with `C`. -/
theorem torusCurveCylinder_isGluing :
    (torusCurveCylinder K C hK h hS).IsGluing (torusCurveCylinder K C hK h hS)
      (torusCurveCylinder K C hK h hS) :=
  ⟨(OrientedCylinder.lowerHalf :
      OrientedCylinder.Space 3 (FlatTorus 3) → OrientedCylinder.Space 3 (FlatTorus 3)),
    (OrientedCylinder.upperHalf :
      OrientedCylinder.Space 3 (FlatTorus 3) → OrientedCylinder.Space 3 (FlatTorus 3)),
    TorusAxis.isGluing_cylinder, TorusAxis.preimage_lowerHalf_cylinderOver K,
    TorusAxis.preimage_upperHalf_cylinderOver K, TorusAxis.preimage_lowerHalf_cylinderOver C,
    TorusAxis.preimage_upperHalf_cylinderOver C⟩

/-- The class of the product cobordism is a morphism of `wink` from the torus with the link `K`
and the curve `C` to itself, and it is the class of every cobordism isomorphic to the product. -/
theorem mk_torusCurveCylinder_eq_iff
    (c : CurveLinkCobordism (torusCurveObject K C hK h) (torusCurveObject K C hK h)) :
    (Quot.mk _ c : CurveLinkCobordismClass (torusCurveObject K C hK h)
      (torusCurveObject K C hK h)) = Quot.mk _ (torusCurveCylinder K C hK h hS) ↔
      c.Equiv (torusCurveCylinder K C hK h hS) :=
  CurveLinkCobordismClass.mk_eq_mk_iff _ _

end TorusCurveCylinder

/-! #### The product cobordism with the empty curve -/

/-- A coordinate circle of the flat three-torus and the empty curve satisfy the conditions on
the link and the curve of an object of `wink`: the empty curve has no end point, and the
coordinate two-torus `{q | q 0 = 0}` meets the circle in one point, transversely, so that the
non-integral condition holds. -/
theorem isLinkCurve_torus_circle_empty :
    IsLinkCurve (range (TorusAxis.circle 0 0)) (∅ : Set (FlatTorus 3)) := by
  obtain ⟨F, hF, hcard⟩ := TorusSlice.isTransverseSurface_circle
  have hodd : Odd F.card := by
    rw [hcard]
    exact odd_one
  exact ⟨⟨isClosed_empty, fun x hx => absurd hx.1 (notMem_empty x),
    fun k hk => absurd hk.1 (notMem_empty k)⟩, _, F, hF, Or.inl hodd⟩

/-- The curve of a cylinder can be empty: the product cobordism over the flat three-torus with a
coordinate circle as its link and the empty curve is a cylinder whose curve is empty. -/
theorem exists_isCylinder_curve_eq_empty :
    ∃ (X : LinkWithCurve) (c : CurveLinkCobordism X X), c.IsCylinder ∧ c.curve = ∅ :=
  ⟨_, torusCurveCylinder _ _ (isSmoothLink_torus_circle 0 0) isLinkCurve_torus_circle_empty
      (TorusAxis.isSmoothSubmanifold_range_circle_zero 0),
    torusCurveCylinder_isCylinder _ _ _ _ _, rfl⟩

/-- A cobordism with empty curve can be glued from two cobordisms: the product cobordism over
the flat three-torus with a coordinate circle as its link and the empty curve is glued from two
copies of itself. -/
theorem exists_isGluing_curve_eq_empty :
    ∃ (X : LinkWithCurve) (c : CurveLinkCobordism X X), c.IsGluing c c ∧ c.curve = ∅ :=
  ⟨_, torusCurveCylinder _ _ (isSmoothLink_torus_circle 0 0) isLinkCurve_torus_circle_empty
      (TorusAxis.isSmoothSubmanifold_range_circle_zero 0),
    torusCurveCylinder_isGluing _ _ _ _ _, rfl⟩

/-! #### The curve is a surface: the product cobordism over a closed curve -/

/-- The empty link and a coordinate circle of the flat three-torus satisfy the conditions on the
link and the curve of an object of `wink`: the circle is a closed curve without end points, and
the coordinate two-torus `{q | q 0 = 0}` misses the empty link and meets the circle in one point,
transversely, so that the non-integral condition holds. -/
theorem isLinkCurve_torus_empty_circle :
    IsLinkCurve (∅ : Set (FlatTorus 3)) (range (TorusAxis.circle 0 0)) := by
  obtain ⟨hcl, hch⟩ := TorusAxis.isSmoothSubmanifold_range_circle_zero 0
  refine ⟨⟨hcl, fun x hx => ?_, fun k hk => absurd hk.2 (notMem_empty k)⟩, ?_⟩
  · obtain ⟨φ, hφ, hxφ, h⟩ := hch x hx.1
    refine ⟨φ, hφ, hxφ, fun y hy => (h y hy).trans ⟨fun hi => ?_, fun hi i hi' => ?_⟩⟩
    · exact ⟨hi 1 (by norm_num), hi 2 (by norm_num)⟩
    · fin_cases i
      · norm_num at hi'
      · exact hi.1
      · exact hi.2
  · obtain ⟨G, hG, hcard⟩ := TorusSlice.isTransverseSurface_circle
    have hodd : Odd G.card := by
      rw [hcard]
      exact odd_one
    have hempty : IsTransverseSurface (∅ : Set (FlatTorus 3)) {q : FlatTorus 3 | q 0 = 0} ∅ :=
      TorusSlice.isTransverseSurface 0 0 (r := 1 / 2) (by norm_num) le_rfl _ _
        fun y s _ _ => by simp
    exact ⟨_, ∅, hempty, Or.inr ⟨rfl, G, hG, hodd⟩⟩

/-- The map of the cylinder `[0, 1] × ℝ³ / ℤ³` to the plane that sends `(t, q)` to the point at
distance `1 + t` from the origin in the direction given by the first coordinate of `q`. -/
noncomputable def torusAnnulusMap (p : OrientedCylinder.Space 3 (FlatTorus 3)) : ℂ :=
  ((1 + ((toProd p).1 : ℝ) : ℝ) : ℂ) * (AddCircle.toCircle ((toProd p).2 0) : ℂ)

/-- The map `(t, q) ↦ (1 + t) e^(2πi q₀)` of the cylinder to the plane is continuous. -/
theorem continuous_torusAnnulusMap : Continuous torusAnnulusMap := by
  have h : Continuous fun p : OrientedCylinder.Space 3 (FlatTorus 3) => toProd p :=
    (Manifold.ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.continuous
  have h0 : Continuous fun q : FlatTorus 3 => q 0 := continuous_apply 0
  unfold torusAnnulusMap
  refine (Complex.continuous_ofReal.comp (continuous_const.add
    (continuous_subtype_val.comp (continuous_fst.comp h)))).mul ?_
  exact continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (h0.comp (continuous_snd.comp h)))

/-- The map `(t, q) ↦ (1 + t) e^(2πi q₀)` is injective on the product of the segment with the
coordinate circle `q₁ = q₂ = 0`, which it carries onto the annulus of the points of the plane at
distance between `1` and `2` from the origin. -/
theorem injOn_torusAnnulusMap :
    InjOn torusAnnulusMap (TorusAxis.cylinderOver (range (TorusAxis.circle 0 0))) := by
  intro p hp p' hp' h
  rw [TorusAxis.mem_cylinderOver, TorusAxis.range_circle_zero] at hp hp'
  have hpos : ∀ r : OrientedCylinder.Space 3 (FlatTorus 3), 0 < 1 + ((toProd r).1 : ℝ) :=
    fun r => add_pos_of_pos_of_nonneg one_pos (toProd r).1.2.1
  have hnorm : ∀ r : OrientedCylinder.Space 3 (FlatTorus 3),
      ‖torusAnnulusMap r‖ = 1 + ((toProd r).1 : ℝ) := fun r => by
    unfold torusAnnulusMap
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hpos r).le]
  have ht : ((toProd p).1 : ℝ) = (toProd p').1 := by
    have := congrArg norm h
    rw [hnorm, hnorm] at this
    linarith
  have hc : AddCircle.toCircle ((toProd p).2 0) = AddCircle.toCircle ((toProd p').2 0) := by
    unfold torusAnnulusMap at h
    rw [ht] at h
    have hne : ((1 + ((toProd p').1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hpos p').ne'
    exact Circle.coe_injective (mul_left_cancel₀ hne h)
  have h0 : (toProd p).2 0 = (toProd p').2 0 := AddCircle.injective_toCircle one_ne_zero hc
  have hq : (toProd p).2 = (toProd p').2 := by
    funext i
    fin_cases i
    · exact h0
    · exact hp.1.trans hp'.1.symm
    · exact hp.2.trans hp'.2.symm
  exact (Manifold.ModelChange.equiv _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.injective
    (Prod.ext (Subtype.ext ht) hq)

/-- The curve of a cobordism is a surface: the curve of the product cobordism over the flat
three-torus with the empty link and a coordinate circle as its curve, which does not meet the
empty surface, has a continuous injective map to the plane, onto an annulus.  So the curve is not
a piece of a hypersurface of the cobordism. -/
theorem exists_injOn_curve :
    ∃ (X : LinkWithCurve) (c : CurveLinkCobordism X X) (Γ : c.W → ℂ),
      ContinuousOn Γ c.curve ∧ InjOn Γ c.curve ∧ (c.curve \ c.surface).Nonempty :=
  ⟨_, torusCurveCylinder _ _ isSmoothLink_empty isLinkCurve_torus_empty_circle
      ⟨isClosed_empty, fun x hx => absurd hx (notMem_empty x)⟩,
    torusAnnulusMap, continuous_torusAnnulusMap.continuousOn, injOn_torusAnnulusMap,
    (ofProd (⊥, Manifold.FlatTorus.proj 0) : OrientedCylinder.Space 3 (FlatTorus 3)),
    (TorusAxis.mem_cylinderOver.2 (by
      change Manifold.FlatTorus.proj 0 ∈ range (TorusAxis.circle 0 0)
      exact TorusAxis.proj_mem_range_circle 0 0)), fun h => h⟩

/-! #### A cobordism with a transverse point -/

/-- A cobordism of pairs with a curve that is not a product: the cylinder over the flat
three-torus with the surface `[0, 1] × {q₁ = 0, q₂ = 0}` and, for its curve, the closed
two-torus `t = 1/2, q₀ = 0` in its interior, from the torus with a coordinate circle as its link
and the empty curve to itself. -/
noncomputable def torusLevelCobordism :
    CurveLinkCobordism
      (torusCurveObject (range (TorusAxis.circle 0 0)) ∅ (isSmoothLink_torus_circle 0 0)
        isLinkCurve_torus_circle_empty)
      (torusCurveObject (range (TorusAxis.circle 0 0)) ∅ (isSmoothLink_torus_circle 0 0)
        isLinkCurve_torus_circle_empty) where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver (range (TorusAxis.circle 0 0))
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_cylinderOver
    (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)
  preimage_incl := TorusAxis.preimage_incl_cylinderOver _
  curve := TorusAxis.levelTorus
  isCobordismCurve := TorusAxis.isCobordismCurve_levelTorus

/-- The curve of the cobordism `torusLevelCobordism` meets its surface in a single point, the
point `(1/2, 0)`: the curve does not end on the surface along an arc. -/
theorem torusLevelCobordism_curve_inter_surface :
    torusLevelCobordism.curve ∩ torusLevelCobordism.surface =
      {(ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), Manifold.FlatTorus.proj 0) :
        OrientedCylinder.Space 3 (FlatTorus 3))} :=
  TorusAxis.levelTorus_inter_cylinderOver

/-- The point where the curve of `torusLevelCobordism` meets the surface is one of the finitely
many transverse points: no chart shows the curve there as a half-plane ending on the surface,
since along the edge of such a half-plane the curve would meet the surface in more than one
point. -/
theorem torusLevelCobordism_transverse_points :
    {x ∈ torusLevelCobordism.curve ∩ torusLevelCobordism.surface |
      ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ torusLevelCobordism.W,
        x ∈ φ.source ∧ ∀ y ∈ φ.source,
          (y ∈ torusLevelCobordism.surface ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
          (y ∈ torusLevelCobordism.curve ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2)} =
      {(ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), Manifold.FlatTorus.proj 0) :
        OrientedCylinder.Space 3 (FlatTorus 3))} := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨?_, ?_⟩
  · rw [← torusLevelCobordism_curve_inter_surface]
    exact hx.1
  · rw [torusLevelCobordism_curve_inter_surface]
    exact hx
  · rintro ⟨φ, -, hxφ, hφ⟩
    have hxm : x ∈ torusLevelCobordism.curve ∩ torusLevelCobordism.surface := by
      rw [torusLevelCobordism_curve_inter_surface]
      exact hx
    obtain ⟨y, hy, -, hlt, heq⟩ := Manifold.exists_mem_source_coord_lt φ hxφ 0 Filter.univ_mem
    have hS := (hφ x hxφ).1.1 hxm.2
    have hC := (hφ x hxφ).2.1 hxm.1
    have hyS : y ∈ torusLevelCobordism.surface :=
      (hφ y hy).1.2 ⟨(heq 2 (by decide)).trans hS.1, (heq 3 (by decide)).trans hS.2⟩
    have hyC : y ∈ torusLevelCobordism.curve :=
      (hφ y hy).2.2 ⟨(heq 1 (by decide)).trans hC.1, (heq 3 (by decide)).trans hC.2.1,
        (heq 2 (by decide)).symm ▸ hC.2.2⟩
    have hsub : (torusLevelCobordism.curve ∩ torusLevelCobordism.surface).Subsingleton := by
      rw [torusLevelCobordism_curve_inter_surface]
      exact subsingleton_singleton
    rw [hsub ⟨hyC, hyS⟩ hxm] at hlt
    exact lt_irrefl _ hlt

/-- The cobordism `torusLevelCobordism` is not a cylinder: its curve is not empty, while the
curve of its object is. -/
theorem not_isCylinder_torusLevelCobordism : ¬ torusLevelCobordism.IsCylinder := fun h => by
  have hne : torusLevelCobordism.curve.Nonempty :=
    ⟨_, (torusLevelCobordism_curve_inter_surface.ge (mem_singleton _)).1⟩
  exact hne.ne_empty (h.curve_eq_empty_iff.2 rfl)

/-- The cobordism `torusLevelCobordism` and the product cobordism, which have the same
four-manifold and the same surface, are not isomorphic as triples `(W, S, ω)`: they are two
different morphisms of `wink` from the torus with a coordinate circle and the empty curve to
itself. -/
theorem mk_torusLevelCobordism_ne :
    (Quot.mk _ torusLevelCobordism : CurveLinkCobordismClass _ _) ≠
      Quot.mk _ (torusCurveCylinder (range (TorusAxis.circle 0 0)) ∅
        (isSmoothLink_torus_circle 0 0) isLinkCurve_torus_circle_empty
        (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)) := fun h => by
  have hne : torusLevelCobordism.curve.Nonempty :=
    ⟨_, (torusLevelCobordism_curve_inter_surface.ge (mem_singleton _)).1⟩
  exact hne.ne_empty
    (((CurveLinkCobordismClass.mk_eq_mk_iff _ _).1 h).curve_eq_empty_iff.2 rfl)

/-- The cobordism `torusLevelCobordism` is not glued from two copies of the product cobordism,
although its four-manifold and its surface are: the curve of a composite is the union of the
curves of the two pieces. -/
theorem not_isGluing_torusLevelCobordism :
    ¬ (torusCurveCylinder (range (TorusAxis.circle 0 0)) ∅ (isSmoothLink_torus_circle 0 0)
        isLinkCurve_torus_circle_empty
        (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)).IsGluing
      (torusCurveCylinder (range (TorusAxis.circle 0 0)) ∅ (isSmoothLink_torus_circle 0 0)
        isLinkCurve_torus_circle_empty (TorusAxis.isSmoothSubmanifold_range_circle_zero 0))
      torusLevelCobordism := fun h => by
  have hne : torusLevelCobordism.curve.Nonempty :=
    ⟨_, (torusLevelCobordism_curve_inter_surface.ge (mem_singleton _)).1⟩
  obtain ⟨j₁, j₂, -, -, -, hc⟩ := h.exists_union_eq
  have he : (torusCurveCylinder (range (TorusAxis.circle 0 0)) ∅ (isSmoothLink_torus_circle 0 0)
      isLinkCurve_torus_circle_empty
      (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)).curve = ∅ := rfl
  rw [he, image_empty, image_empty, union_self] at hc
  exact hne.ne_empty hc

/-- The curve of a cobordism can cross its surface: some cobordism of pairs with a curve has a
transverse point, a point of the curve on the surface near which the curve is not a half-plane
ending on the surface. -/
theorem exists_transverse_point :
    ∃ (X : LinkWithCurve) (c : CurveLinkCobordism X X),
      {x ∈ c.curve ∩ c.surface | ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ c.W,
        x ∈ φ.source ∧ ∀ y ∈ φ.source, (y ∈ c.surface ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
          (y ∈ c.curve ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2)}.Nonempty :=
  ⟨_, torusLevelCobordism, _, torusLevelCobordism_transverse_points.ge (mem_singleton _)⟩

/-! ### Links with a curve -/

section LinkLocus

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The empty set has the local form of a curve ending on any link: there is nothing to check.
Whether a link with the empty curve is an object is decided by the non-integral condition. -/
theorem isLinkLocus_empty (K : Set Y) : IsLinkLocus K ∅ :=
  ⟨isClosed_empty, fun x hx => absurd hx.1 (notMem_empty x),
    fun k hk => absurd hk.1 (notMem_empty k)⟩

/-- A point where a curve meets the link is an end point of the curve: no other point near it
lies on both. -/
theorem IsLinkLocus.exists_isOpen_inter_eq_singleton {K C : Set Y} (h : IsLinkLocus K C) {k : Y}
    (hk : k ∈ C ∩ K) : ∃ U : Set Y, IsOpen U ∧ U ∩ (C ∩ K) = {k} := by
  obtain ⟨φ, -, hkφ, hφ⟩ := h.2.2 k hk
  refine ⟨φ.source, φ.open_source, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hyC, hyK⟩
    have h1 := (hφ y hy).1.1 hyK
    have h2 := (hφ y hy).2.1 hyC
    have h3 := (hφ k hkφ).1.1 hk.2
    have h4 := (hφ k hkφ).2.1 hk.1
    refine φ.injOn hy hkφ ?_
    ext i
    fin_cases i
    · exact h2.1.trans h4.1.symm
    · exact h1.1.trans h3.1.symm
    · exact h1.2.trans h3.2.symm
  · rintro rfl
    exact ⟨hkφ, hk⟩

/-- In a compact manifold a curve meets a closed link in finitely many points: its end
points. -/
theorem IsLinkLocus.finite_inter [CompactSpace Y] {K C : Set Y} (h : IsLinkLocus K C)
    (hK : IsClosed K) : (C ∩ K).Finite := by
  have hd : DiscreteTopology ↥(C ∩ K) :=
    discreteTopology_subtype_iff'.2 fun k hk => h.exists_isOpen_inter_eq_singleton hk
  exact (h.1.inter hK).isCompact.finite (isDiscrete_iff_discreteTopology.2 hd)

/-- A single point is not a curve, on the link or off it: near each of its points a curve
contains a segment. -/
theorem not_isLinkLocus_singleton (K : Set Y) (x : Y) : ¬ IsLinkLocus K {x} := by
  rintro ⟨-, h1, h2⟩
  have key : ∀ (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)))
      (v : EuclideanSpace ℝ (Fin 3)), v ≠ 0 → x ∈ φ.source →
      (∀ u : ℝ, 0 < u → φ x + u • v ∈ φ.target → φ.symm (φ x + u • v) ∈ ({x} : Set Y)) →
      False := by
    intro φ v hv hx hline
    have ht : φ.target ∈ 𝓝 (φ x) := φ.open_target.mem_nhds (φ.map_source hx)
    have hc : ContinuousAt (fun u : ℝ => φ x + u • v) 0 := by fun_prop
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), φ x + u • v ∈ φ.target :=
      hc.preimage_mem_nhds (by simpa using ht)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hu : φ x + (ε / 2) • v ∈ φ.target :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hmem := hline (ε / 2) (half_pos hε) hu
    rw [mem_singleton_iff] at hmem
    have h3 := congrArg φ hmem
    rw [φ.right_inv hu] at h3
    have hz : (ε / 2) • v = 0 := by simpa using h3
    rcases smul_eq_zero.1 hz with h | h
    · linarith
    · exact hv h
  by_cases hxK : x ∈ K
  · obtain ⟨φ, -, hxφ, hφ⟩ := h2 x ⟨rfl, hxK⟩
    have hx1 := (hφ x hxφ).1.1 hxK
    have hx2 := (hφ x hxφ).2.1 rfl
    refine key φ (EuclideanSpace.single 1 1) (by simp) hxφ fun u hu hmem => ?_
    refine (hφ _ (φ.map_target hmem)).2.2 ?_
    rw [φ.right_inv hmem]
    simp [hx2.1, hx2.2.1, hx1.1, hu.le]
  · obtain ⟨φ, -, hxφ, hφ⟩ := h1 x ⟨rfl, hxK⟩
    have hx1 := (hφ x hxφ).1 rfl
    refine key φ (EuclideanSpace.single 0 1) (by simp) hxφ fun u hu hmem => ?_
    refine (hφ _ (φ.map_target hmem)).2 ?_
    rw [φ.right_inv hmem]
    simp [hx1.1, hx1.2]

/-- The non-integral condition fails for the empty link with the empty curve: a closed surface
meets neither in an odd number of points. -/
theorem not_isLinkCurve_empty : ¬ IsLinkCurve (∅ : Set Y) ∅ := by
  rintro ⟨-, S, F, hF, h⟩
  have hempty : ∀ {G : Finset S}, IsTransverseSurface (∅ : Set Y) S G → G = ∅ := by
    intro G hG
    obtain ⟨-, -, -, c, -, -, hc⟩ := hG
    refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
    have h1 : (f, (0 : ℝ)) ∈ c ⁻¹' (∅ : Set Y) := hc ▸ ⟨hf, trivial⟩
    exact h1
  rcases h with h | ⟨-, G, hG, hodd⟩
  · rw [hempty hF] at h
    simp at h
  · rw [hempty hG] at hodd
    simp at hodd

end LinkLocus

/-- The straight arc between two parallel coordinate circles of the flat three-torus has the
local form of a curve ending on the link: a line along its interior, and at its two ends a
half-line at right angles to the circles. -/
theorem isLinkLocus_torusWink : IsLinkLocus TorusWink.link TorusWink.arc :=
  ⟨TorusWink.isClosed_arc, TorusWink.exists_chart_interior, TorusWink.exists_chart_end⟩

/-- The two parallel circles with the arc between them satisfy the non-integral condition: the
two-torus `q₁ = 1/4` misses the circles and crosses the arc once. -/
theorem isLinkCurve_torusWink : IsLinkCurve TorusWink.link TorusWink.arc := by
  obtain ⟨G, hG, hcard⟩ := TorusWink.isTransverseSurface_arc
  exact ⟨isLinkLocus_torusWink, _, ∅, TorusWink.isTransverseSurface_link,
    Or.inr ⟨rfl, G, hG, by rw [hcard]; exact odd_one⟩⟩

/-- The flat three-torus with two parallel coordinate circles and the straight arc joining
them: an object with a link of two components and an arc from one component to the other. -/
noncomputable def torusWink : LinkWithCurve :=
  torusCurveObject TorusWink.link TorusWink.arc isSmoothLink_torus_two_circles
    isLinkCurve_torusWink

/-- The curve of the torus with two circles and an arc meets the link in exactly two points,
the two ends of the arc. -/
theorem torusWink_curve_inter_link :
    torusWink.curve ∩ torusWink.link =
      {(Manifold.FlatTorus.proj (TorusWink.pt 0 0) : FlatTorus 3),
        Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 2))} :=
  TorusWink.arc_inter_link

/-- The middle point of the arc lies on the curve and off the link. -/
theorem torusWink_midpoint :
    (Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 4)) : FlatTorus 3) ∈
      torusWink.curve \ torusWink.link := by
  have hs : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  refine ⟨TorusWink.proj_pt_mem_arc hs, fun h => ?_⟩
  rcases (TorusWink.proj_pt_mem_link_iff hs).1 h with h | h <;> norm_num at h

/-- The torus knot through the origin with the empty curve: an object whose non-integral
condition holds through the link alone, which the two-torus `q₀ = 0` crosses once. -/
noncomputable def torusKnotEmptyCurve : LinkWithCurve :=
  ⟨torusKnot 0, ∅, isLinkCurve_torus_circle_empty⟩

/-- The product cobordism of the torus with two circles and an arc: the cylinder
`[0, 1] × ℝ³ / ℤ³` with the two annuli over the circles as its surface and the square over the
arc as its curve. -/
noncomputable def torusWinkCobordism : CurveLinkCobordism torusWink torusWink :=
  torusCurveCylinder TorusWink.link TorusWink.arc isSmoothLink_torus_two_circles
    isLinkCurve_torusWink TorusWink.isSmoothSubmanifold_link

/-- The product cobordism of the torus with two circles and an arc is the identity of its
object. -/
theorem torusWinkCobordism_isCylinder : torusWinkCobordism.IsCylinder :=
  torusCurveCylinder_isCylinder _ _ _ _ _

/-- The product cobordism of the torus with two circles and an arc is glued from two copies of
itself. -/
theorem torusWinkCobordism_isGluing :
    torusWinkCobordism.IsGluing torusWinkCobordism torusWinkCobordism :=
  torusCurveCylinder_isGluing _ _ _ _ _

/-- The square over the arc ends on the annuli over the circles along two vertical segments:
over each end point of the arc, every level of the cylinder lies on the curve and on the
surface. -/
theorem ofProd_end_mem_torusWinkCobordism (t : Icc (0 : ℝ) 1) :
    (ofProd (t, Manifold.FlatTorus.proj (TorusWink.pt 0 0)) :
        OrientedCylinder.Space 3 (FlatTorus 3)) ∈
        torusWinkCobordism.curve ∩ torusWinkCobordism.surface ∧
      (ofProd (t, Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 2))) :
        OrientedCylinder.Space 3 (FlatTorus 3)) ∈
        torusWinkCobordism.curve ∩ torusWinkCobordism.surface := by
  have h := torusWink_curve_inter_link
  have h0 : (Manifold.FlatTorus.proj (TorusWink.pt 0 0) : FlatTorus 3) ∈
      torusWink.curve ∩ torusWink.link := by
    rw [h]
    exact Or.inl rfl
  have h1 : (Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 2)) : FlatTorus 3) ∈
      torusWink.curve ∩ torusWink.link := by
    rw [h]
    exact Or.inr rfl
  exact ⟨h0, h1⟩

/-- Over the middle point of the arc every level of the cylinder lies on the curve and off the
surface. -/
theorem ofProd_midpoint_mem_torusWinkCobordism (t : Icc (0 : ℝ) 1) :
    (ofProd (t, Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 4))) :
      OrientedCylinder.Space 3 (FlatTorus 3)) ∈
      torusWinkCobordism.curve \ torusWinkCobordism.surface :=
  torusWink_midpoint

/-- The curve of a cobordism is a surface.  The hyperplane `z₃ = 0` of the half-space of `ℝ⁴`,
a manifold with boundary with no ends marked and the empty surface, is not a cobordism curve:
the hyperplane separates the two sides `z₃ > 0` and `z₃ < 0` near each of its points, and the
complement of a plane of codimension two in a chart does not. -/
theorem not_isCobordismCurve_hyperplane :
    ¬ IsCobordismCurve
      (Sum.elim Empty.elim Empty.elim : Empty ⊕ Empty → EuclideanHalfSpace (3 + 1)) ∅ ∅ ∅
      {z : EuclideanHalfSpace (3 + 1) | z.1 3 = 0} := by
  rintro ⟨-, h, -⟩
  obtain ⟨φ, -, hxφ, hφ⟩ := h ⟨0, le_rfl⟩ ⟨rfl, notMem_empty _⟩
  exact Manifold.not_exists_chart_slice_hyperplane ⟨φ, hxφ, hφ⟩

/-- A second coordinate circle crossing the first is not a curve ending on it: at the crossing
point the circle continues on both sides of the link, while a curve stops there. -/
theorem not_isLinkLocus_torus_cross :
    ¬ IsLinkLocus {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} := by
  rintro ⟨-, -, h⟩
  obtain ⟨φ, -, h0, hφ⟩ := h 0 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  exact TorusWink.not_exists_chart_cross ⟨φ, h0, hφ⟩

/-- Without the link the arc is not a curve: its two end points would be boundary points of
the curve off the link, and the boundary of a curve lies on the link. -/
theorem not_isLinkLocus_empty_torusArc :
    ¬ IsLinkLocus (∅ : Set (FlatTorus 3)) TorusWink.arc := by
  rintro ⟨-, h, -⟩
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  obtain ⟨φ, -, h0, hφ⟩ := h _ ⟨TorusWink.proj_pt_mem_arc hs, notMem_empty _⟩
  exact TorusWink.not_exists_chart_arc_end ⟨φ, h0, hφ⟩

/-- The curve of an object is a closed subset. -/
theorem LinkWithCurve.isClosed_curve (X : LinkWithCurve) : IsClosed X.curve :=
  X.isLinkCurve.1.1

/-- The curve of an object meets the link in finitely many points. -/
theorem LinkWithCurve.finite_curve_inter_link (X : LinkWithCurve) :
    (X.curve ∩ X.link).Finite :=
  X.isLinkCurve.1.finite_inter X.toThreeManifoldWithLink.isClosed_link

/-- An object has a nonempty link or a nonempty curve: a closed three-manifold with neither
does not satisfy the non-integral condition. -/
theorem LinkWithCurve.link_nonempty_or_curve_nonempty (X : LinkWithCurve) :
    X.link.Nonempty ∨ X.curve.Nonempty := by
  by_contra h
  rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
  have h1 := X.isLinkCurve
  rw [h.1, h.2] at h1
  exact not_isLinkCurve_empty h1

/-- Some object has the empty link: the flat three-torus with a coordinate circle as its curve,
where the curve alone carries the non-integral condition. -/
theorem LinkWithCurve.exists_link_eq_empty : ∃ X : LinkWithCurve, X.link = ∅ :=
  ⟨torusCurveObject ∅ (range (TorusAxis.circle 0 0)) isSmoothLink_empty
    isLinkCurve_torus_empty_circle, rfl⟩

/-- The curve of an object is not a single point. -/
theorem LinkWithCurve.curve_ne_singleton (X : LinkWithCurve) (x : X.Y) : X.curve ≠ {x} :=
  fun h => not_isLinkLocus_singleton X.link x (h ▸ X.isLinkCurve.1)

/-- No object of `wink` on the flat three-torus has the first coordinate circle as its link and
the second coordinate circle as its curve: the two circles cross, and a curve stops where it
meets the link. -/
theorem LinkWithCurve.not_exists_curve_eq_cross :
    ¬ ∃ X : LinkWithCurve, ∃ h : X.toOrientedThreeManifold = TorusAxis.manifold,
      h ▸ X.link = ({q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} : Set TorusAxis.manifold.Y) ∧
        h ▸ X.curve = ({q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} : Set TorusAxis.manifold.Y) := by
  rintro ⟨⟨⟨M, K, hK⟩, C, hC⟩, h, h12⟩
  cases h
  obtain ⟨h1, h2⟩ := h12
  have h1' : K = {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := h1
  have h2' : C = {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} := h2
  subst h1' h2'
  exact not_isLinkLocus_torus_cross hC.1

/-! ### Cobordisms of pairs with a curve that ends on the surface -/

/-- The curve of a cobordism can end on its surface along arcs: the curve of the product
cobordism of the torus with two circles and an arc meets the surface in infinitely many points,
the two vertical segments over the end points of the arc. -/
theorem exists_infinite_curve_inter_surface :
    ∃ (X : LinkWithCurve) (c : CurveLinkCobordism X X), (c.curve ∩ c.surface).Infinite := by
  refine ⟨torusWink, torusWinkCobordism, ?_⟩
  have hinj : Function.Injective fun t : Icc (0 : ℝ) 1 =>
      (ofProd (t, Manifold.FlatTorus.proj (TorusWink.pt 0 0)) :
        OrientedCylinder.Space 3 (FlatTorus 3)) := fun t t' h =>
    congrArg Prod.fst ((Manifold.ModelChange.equiv _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).injective h)
  have : Infinite (Icc (0 : ℝ) 1) := infinite_coe_iff.2 (Icc_infinite zero_lt_one)
  exact infinite_of_injective_forall_mem hinj fun t => (ofProd_end_mem_torusWinkCobordism t).1

/-! ### Oriented links in Euclidean three-space -/

/-- A unit circle of the plane `z = 0` is a link of Euclidean three-space. -/
theorem isSmoothLink_planeCircle (c : ℝ) : IsSmoothLink (PlaneUnknot.circle c) :=
  ⟨1, fun _ => PlaneUnknot.circleMap c, fun _ => PlaneUnknot.isSmoothEmbedding_circleMap c,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    by rw [iUnion_const, PlaneUnknot.range_circleMap]⟩

/-- A link has no corners: the boundary of a square in the plane `z = 0` is a closed curve without
self-intersections and is not a smooth link. -/
theorem not_isSmoothLink_square :
    ¬ IsSmoothLink {p : EuclideanSpace ℝ (Fin 3) | max |p 0| |p 1| = 1 ∧ p 2 = 0} := by
  rintro ⟨n, e, he, -, h⟩
  have hc : (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ ⋃ i, range (e i) := by
    rw [h]
    simp
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨hf, -, hne, -⟩ := (he i).comp_circleExp (by simp)
  refine hne t ?_
  rw [mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
  have hmax : IsLocalMax (EuclideanSpace.proj (𝕜 := ℝ) k ∘ e i ∘ Circle.exp) t :=
    Eventually.of_forall fun s => by
      obtain ⟨h1, h2⟩ : e i (Circle.exp s) ∈
        {p : EuclideanSpace ℝ (Fin 3) | max |p 0| |p 1| = 1 ∧ p 2 = 0} :=
        h ▸ mem_iUnion.2 ⟨i, _, rfl⟩
      change e i (Circle.exp s) k ≤ e i (Circle.exp t) k
      rw [hz]
      fin_cases k
      · exact (le_abs_self _).trans ((le_max_left _ _).trans h1.le)
      · exact (le_abs_self _).trans ((le_max_right _ _).trans h1.le)
      · exact h2.le
  have hk := hmax.fderiv_eq_zero
  rw [fderiv_comp t (ContinuousLinearMap.differentiableAt _)
    (hf.contDiff.differentiable (by simp) t), ContinuousLinearMap.fderiv] at hk
  exact DFunLike.congr_fun hk v

/-- The oriented unknot: the unit circle of the plane `z = 0`, run counterclockwise. -/
noncomputable def planeUnknot : OrientedClassicalLink where
  link := PlaneUnknot.circle 0
  isSmoothLink := isSmoothLink_planeCircle 0
  tangent x := PlaneUnknot.turn 0 x
  continuous_tangent := (PlaneUnknot.continuous_turn 0).comp continuous_subtype_val
  norm_tangent x := PlaneUnknot.norm_turn x.2
  isTangent x := ⟨PlaneUnknot.rot 0 x, PlaneUnknot.rot_zero 0 x,
    range_subset_iff.2 (PlaneUnknot.rot_mem_circle x.2), PlaneUnknot.hasDerivAt_rot 0 x⟩

/-- The link of the oriented unknot is the unit circle of the plane `z = 0`. -/
theorem planeUnknot_link :
    planeUnknot.link = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  ext p
  simp [planeUnknot, PlaneUnknot.circle]

/-- The tangent vector of the oriented unknot at the point `(x, y, 0)` is `(-y, x, 0)`. -/
theorem planeUnknot_tangent (x : planeUnknot.link) :
    planeUnknot.tangent x = !₂[-(x : EuclideanSpace ℝ (Fin 3)) 1, (x : EuclideanSpace ℝ (Fin 3)) 0,
      0] := by
  simp [planeUnknot, PlaneUnknot.turn]

/-- The oriented unknot passes through `(1, 0, 0)` in the direction `(0, 1, 0)`: it runs
counterclockwise. -/
theorem planeUnknot_tangent_one (h : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeUnknot.link) :
    planeUnknot.tangent ⟨!₂[1, 0, 0], h⟩ = !₂[0, 1, 0] := by
  rw [planeUnknot_tangent]
  simp

section OrientedClassicalLink

/-- The link of an oriented link is compact. -/
theorem OrientedClassicalLink.isCompact_link (K : OrientedClassicalLink) : IsCompact K.link :=
  K.isSmoothLink.isCompact

/-- A straight line is not the link of an oriented link. -/
theorem OrientedClassicalLink.link_ne_line (K : OrientedClassicalLink) :
    K.link ≠ {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} := fun h => by
  have hc := K.isCompact_link
  rw [h] at hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  have hmem : (!₂[|R| + 1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} := ⟨rfl, rfl⟩
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three] at h1
  have h2 : |R| + 1 ≤ R := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) h1
    simp [abs_of_nonneg (add_nonneg (abs_nonneg R) zero_le_one)]
  linarith [le_abs_self R]

/-- The tangent vectors of an oriented link do not vanish. -/
theorem OrientedClassicalLink.tangent_ne_zero (K : OrientedClassicalLink) (x : K.link) :
    K.tangent x ≠ 0 := fun h => by
  have := K.norm_tangent x
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The tangent vector of an oriented link at a point is not normal to the link there. -/
theorem OrientedClassicalLink.not_isNormalVector_tangent (K : OrientedClassicalLink)
    (x : K.link) :
    ¬ IsNormalVector (𝓡 3) K.link (x : EuclideanSpace ℝ (Fin 3)) (K.tangent x) := fun h => by
  obtain ⟨γ, h0, hγ, hd⟩ := K.isTangent x
  refine h (Submodule.subset_span ⟨γ, h0, (image_subset_range _ _).trans hγ, ?_⟩)
  have hf : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (K.tangent x)) 0 := hd
  exact hf.hasMFDerivAt.hasMFDerivWithinAt

/-- Two oriented links with the same link and the same tangent vectors are equal. -/
theorem OrientedClassicalLink.eq_of_tangent_eq {K K' : OrientedClassicalLink}
    (h : K.link = K'.link) (ht : ∀ (x : K.link) (x' : K'.link),
      (x : EuclideanSpace ℝ (Fin 3)) = x' → K.tangent x = K'.tangent x') : K = K' := by
  obtain ⟨L, hL, τ, hc, h1, h2⟩ := K
  obtain ⟨L', hL', τ', hc', h1', h2'⟩ := K'
  obtain rfl : L = L' := h
  obtain rfl : τ = τ' := funext fun x => ht x x rfl
  rfl

/-- The same link with the opposite orientation. -/
def OrientedClassicalLink.reverse (K : OrientedClassicalLink) : OrientedClassicalLink where
  link := K.link
  isSmoothLink := K.isSmoothLink
  tangent x := -K.tangent x
  continuous_tangent := K.continuous_tangent.neg
  norm_tangent x := (norm_neg _).trans (K.norm_tangent x)
  isTangent x := by
    obtain ⟨γ, h0, hγ, hd⟩ := K.isTangent x
    refine ⟨fun s => γ (-s), by simp [h0], ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hγ (mem_range_self _)
    · have hn : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have hd' : HasDerivAt γ (K.tangent x) (-0 : ℝ) := by rwa [neg_zero]
      have h : HasDerivAt (fun s : ℝ => γ (-s)) ((-1 : ℝ) • K.tangent x) 0 :=
        hd'.scomp (0 : ℝ) hn
      exact h.congr_deriv (neg_one_smul ℝ _)

/-- The reverse of an oriented link has the same link. -/
theorem OrientedClassicalLink.reverse_link (K : OrientedClassicalLink) :
    K.reverse.link = K.link :=
  rfl

/-- The tangent vectors of the reverse of an oriented link are the opposite vectors. -/
theorem OrientedClassicalLink.reverse_tangent (K : OrientedClassicalLink) (x : K.link) :
    K.reverse.tangent x = -K.tangent x :=
  rfl

/-- Reversing an oriented link twice gives it back. -/
theorem OrientedClassicalLink.reverse_reverse (K : OrientedClassicalLink) :
    K.reverse.reverse = K :=
  OrientedClassicalLink.eq_of_tangent_eq rfl fun x x' h => by
    obtain rfl : x = x' := Subtype.ext h
    exact neg_neg _

/-- The reverse of an oriented link with a point is a different oriented link. -/
theorem OrientedClassicalLink.reverse_ne (K : OrientedClassicalLink) (h : K.link.Nonempty) :
    K.reverse ≠ K := fun he => by
  obtain ⟨x, hx⟩ := h
  have hs : {v | ∃ h : x ∈ K.reverse.link, K.reverse.tangent ⟨x, h⟩ = v} =
      {v | ∃ h : x ∈ K.link, K.tangent ⟨x, h⟩ = v} :=
    congrArg (fun K' : OrientedClassicalLink =>
      {v | ∃ h : x ∈ K'.link, K'.tangent ⟨x, h⟩ = v}) he
  obtain ⟨_, h1⟩ : K.tangent ⟨x, hx⟩ ∈
      {v | ∃ h : x ∈ K.reverse.link, K.reverse.tangent ⟨x, h⟩ = v} := hs ▸ ⟨hx, rfl⟩
  change -K.tangent ⟨x, hx⟩ = K.tangent ⟨x, hx⟩ at h1
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h1
  exact K.tangent_ne_zero _ (h1.resolve_left two_ne_zero)

/-- An oriented link whose link is the unit circle with centre `(c, 0, 0)` of the plane `z = 0`
runs through the circle counterclockwise or clockwise: its tangent vector at `(x, y, 0)` is
`(-y, x - c, 0)` at every point, or `(y, c - x, 0)` at every point. -/
theorem OrientedClassicalLink.tangent_eq_turn_or_eq_neg_turn (K : OrientedClassicalLink)
    (c : ℝ) (h : K.link = PlaneUnknot.circle c) :
    (∀ x : K.link, K.tangent x = PlaneUnknot.turn c x) ∨
      ∀ x : K.link, K.tangent x = -PlaneUnknot.turn c x := by
  obtain ⟨L, hL, τ, hc, h1, h2⟩ := K
  obtain rfl : L = PlaneUnknot.circle c := h
  exact PlaneUnknot.forall_eq_turn_or_forall_eq_neg_turn hc h1 h2

/-- The unit circle of the plane `z = 0` has exactly two orientations: an oriented link with
this link is the oriented unknot or its reverse. -/
theorem OrientedClassicalLink.eq_planeUnknot_or_eq_reverse (K : OrientedClassicalLink)
    (h : K.link = planeUnknot.link) : K = planeUnknot ∨ K = planeUnknot.reverse := by
  rcases K.tangent_eq_turn_or_eq_neg_turn 0 h with ht | ht
  · exact Or.inl (OrientedClassicalLink.eq_of_tangent_eq h fun x x' hx => by
      rw [ht x, hx]; rfl)
  · exact Or.inr (OrientedClassicalLink.eq_of_tangent_eq h fun x x' hx => by
      rw [ht x, hx]; rfl)

/-- The vertical unit vector is not a tangent vector of an oriented link whose link is a unit
circle of the plane `z = 0`. -/
theorem OrientedClassicalLink.tangent_ne_vertical (K : OrientedClassicalLink) (c : ℝ)
    (h : K.link = PlaneUnknot.circle c) (x : K.link) : K.tangent x ≠ !₂[0, 0, 1] := fun hv => by
  have h2 : K.tangent x 2 = 0 := by
    rcases K.tangent_eq_turn_or_eq_neg_turn c h with ht | ht
    · rw [ht x]; rfl
    · rw [ht x]; exact neg_zero
  rw [hv] at h2
  exact one_ne_zero h2

/-- The field of unit tangent vectors of the unit circle of the plane `z = 0` that points
counterclockwise on the half `y ≥ 0` and clockwise on the other half is not the field of tangent
vectors of an oriented link. -/
theorem OrientedClassicalLink.not_tangent_eq_ite (K : OrientedClassicalLink)
    (h : K.link = PlaneUnknot.circle 0) :
    ¬ ∀ x : K.link, K.tangent x = if 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 1 then
      PlaneUnknot.turn 0 x else -PlaneUnknot.turn 0 x := fun hf => by
  have hN : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ K.link := by
    rw [h]; exact ⟨by simp, rfl⟩
  have hS : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ K.link := by
    rw [h]; exact ⟨by simp, rfl⟩
  have h1 := hf ⟨_, hN⟩
  have h2 := hf ⟨_, hS⟩
  rw [if_pos (by simp)] at h1
  rw [if_neg (by simp)] at h2
  rcases K.tangent_eq_turn_or_eq_neg_turn 0 h with ht | ht
  · exact PlaneUnknot.turn_ne_neg_turn (h ▸ hS) ((ht ⟨_, hS⟩).symm.trans h2)
  · exact PlaneUnknot.turn_ne_neg_turn (h ▸ hN) (h1.symm.trans (ht ⟨_, hN⟩))

end OrientedClassicalLink

/-- The oriented unknot and its reverse are two different oriented links with the same link. -/
theorem planeUnknot_reverse_ne : planeUnknot.reverse ≠ planeUnknot :=
  planeUnknot.reverse_ne ⟨!₂[1, 0, 0], by simp [planeUnknot, PlaneUnknot.circle]⟩

/-- The reverse of the oriented unknot passes through `(1, 0, 0)` in the direction `(0, -1, 0)`:
it runs clockwise. -/
theorem planeUnknot_reverse_tangent_one
    (h : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeUnknot.reverse.link) :
    planeUnknot.reverse.tangent ⟨!₂[1, 0, 0], h⟩ = !₂[0, -1, 0] := by
  change -planeUnknot.tangent ⟨!₂[1, 0, 0], h⟩ = _
  rw [planeUnknot_tangent]
  ext i
  fin_cases i <;> simp

/-- Two coplanar unit circles, the first run counterclockwise and the second counterclockwise
for `b = true` and clockwise for `b = false`: an oriented link with two components. -/
noncomputable def planeUnlink (b : Bool) : OrientedClassicalLink where
  link := PlaneUnknot.circle 0 ∪ PlaneUnknot.circle 3
  isSmoothLink := (isSmoothLink_planeCircle 0).union (isSmoothLink_planeCircle 3)
    (PlaneUnknot.disjoint_circle (by norm_num))
  tangent x := PlaneUnknot.pairTurn b x
  continuous_tangent := (PlaneUnknot.continuousOn_pairTurn b).domRestrict
  norm_tangent x := PlaneUnknot.norm_pairTurn b x.2
  isTangent x := PlaneUnknot.exists_hasDerivAt_pairTurn b x.2

/-- The link of the oriented unlinks is the union of the unit circles with centres `(0, 0, 0)`
and `(3, 0, 0)` of the plane `z = 0`. -/
theorem planeUnlink_link (b : Bool) :
    (planeUnlink b).link = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} ∪
      {p : EuclideanSpace ℝ (Fin 3) | (p 0 - 3) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  ext p
  simp [planeUnlink, PlaneUnknot.circle]

/-- Both oriented unlinks pass through the point `(1, 0, 0)` of the first circle in the
direction `(0, 1, 0)`. -/
theorem planeUnlink_tangent_one (b : Bool)
    (h : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ (planeUnlink b).link) :
    (planeUnlink b).tangent ⟨!₂[1, 0, 0], h⟩ = !₂[0, 1, 0] := by
  change PlaneUnknot.pairTurn b !₂[1, 0, 0] = _
  rw [PlaneUnknot.pairTurn_of_mem_zero b ⟨by simp, rfl⟩]
  simp [PlaneUnknot.turn]

/-- The oriented unlinks pass through the point `(4, 0, 0)` of the second circle in the
direction `(0, 1, 0)` for `b = true` and `(0, -1, 0)` for `b = false`: the two components are
oriented independently. -/
theorem planeUnlink_tangent_four (b : Bool)
    (h : (!₂[4, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ (planeUnlink b).link) :
    (planeUnlink b).tangent ⟨!₂[4, 0, 0], h⟩ = !₂[0, if b then 1 else -1, 0] := by
  change PlaneUnknot.pairTurn b !₂[4, 0, 0] = _
  rw [PlaneUnknot.pairTurn_of_mem_three b ⟨by norm_num, rfl⟩]
  cases b
  · ext i
    fin_cases i
    · simp [PlaneUnknot.turn]
    · simp [PlaneUnknot.turn]
      norm_num
    · simp [PlaneUnknot.turn]
  · ext i
    fin_cases i
    · simp [PlaneUnknot.turn]
    · simp [PlaneUnknot.turn]
      norm_num
    · simp [PlaneUnknot.turn]

/-- The two coplanar circles have more than two orientations: the oriented unlink whose circles
run in opposite senses is neither the one whose circles run counterclockwise nor its reverse. -/
theorem planeUnlink_false_ne :
    planeUnlink false ≠ planeUnlink true ∧ planeUnlink false ≠ (planeUnlink true).reverse := by
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ PlaneUnknot.circle 0 ∪
      PlaneUnknot.circle 3 := Or.inl ⟨by simp, rfl⟩
  have h4 : (!₂[4, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ PlaneUnknot.circle 0 ∪
      PlaneUnknot.circle 3 := Or.inr ⟨by norm_num, rfl⟩
  have key : ∀ (K K' : OrientedClassicalLink) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ K.link)
      (hx' : x ∈ K'.link), K = K' → K.tangent ⟨x, hx⟩ = K'.tangent ⟨x, hx'⟩ := by
    rintro K _ x hx hx' rfl
    rfl
  constructor
  · intro he
    have h := ((planeUnlink_tangent_four false h4).symm.trans (key _ _ _ h4 h4 he)).trans
      (planeUnlink_tangent_four true h4)
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    norm_num at h'
  · intro he
    have h2 : (planeUnlink true).reverse.tangent ⟨_, h1⟩ = -!₂[0, 1, 0] :=
      congrArg Neg.neg (planeUnlink_tangent_one true h1)
    have h := ((planeUnlink_tangent_one false h1).symm.trans (key _ _ _ h1 h1 he)).trans h2
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    norm_num at h'

/-! ### Surfaces between oriented links -/

/-- A smooth link of an oriented three-manifold is a smooth submanifold of codimension two. -/
theorem IsSmoothLink.isSmoothSubmanifold {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {K : Set Y} (h : IsSmoothLink K) :
    IsSmoothSubmanifold (𝓡 3) K := by
  obtain ⟨n, e, he, -, hU⟩ := id h
  refine ⟨hU ▸ isClosed_iUnion_of_finite fun i =>
    (isCompact_range (he i).isEmbedding.continuous).isClosed, fun x hx => ?_⟩
  obtain ⟨_, _, -, hφ⟩ := GaugeAnalysis.TwistedLinkAtlas.exists_straightCharts (o := o) h
  obtain ⟨φ, hφ, hxφ⟩ := hφ x hx
  refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn hφ.smooth hφ.smooth_symm, hxφ, fun y hy => ?_⟩
  rw [hφ.mem_iff y hy]
  refine ⟨fun h i hi => ?_, fun h => ⟨h 1 (by simp), h 2 (by simp)⟩⟩
  fin_cases i
  · exact absurd hi (by norm_num)
  · exact h.1
  · exact h.2

/-- The cylinder on an oriented link is a smooth cobordism from the link to itself. -/
theorem isSmoothSurfaceCobordism_product (K : OrientedClassicalLink) :
    IsSmoothSurfaceCobordism K.link K.link (univ ×ˢ K.link) := by
  have hK := K.isSmoothLink.isSmoothSubmanifold (Manifold.Orientation.euclidean 3)
  have hc : IsCompact K.link := by
    obtain ⟨n, e, he, -, hU⟩ := K.isSmoothLink
    exact hU ▸ isCompact_iUnion fun i => isCompact_range (he i).isEmbedding.continuous
  refine ⟨isCompact_univ.prod hc, ?_, .of_forall fun t => by ext; simp,
    .of_forall fun t => by ext; simp⟩
  have := OrientedCylinder.isSmoothSubmanifold_cylinderOver (m := 3) (by norm_num) hK
  have h2 : (Manifold.ProdOverHalfSpace.toProd ⁻¹' (univ ×ˢ K.link) :
      Set (OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)))) =
      OrientedCylinder.cylinderOver K.link := by
    ext p
    simp [OrientedCylinder.mem_cylinderOver]
  rwa [h2]

/-- **A moving link.**  A link of `ℝ³` that is translated along a smooth path, at rest at first and
in the end, sweeps out a smooth cobordism from its first position to its last one. -/
theorem isSmoothSurfaceCobordism_moving (K : OrientedClassicalLink)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v) (h₀ : ∀ᶠ t in 𝓝 0, v t = v 0)
    (h₁ : ∀ᶠ t in 𝓝 1, v t = v 1) :
    IsSmoothSurfaceCobordism {x | x - v 0 ∈ K.link} {x | x - v 1 ∈ K.link}
      {p | p.2 - v p.1 ∈ K.link} := by
  have hc : IsCompact K.link := by
    obtain ⟨n, e, he, -, hU⟩ := K.isSmoothLink
    exact hU ▸ isCompact_iUnion fun i => isCompact_range (he i).isEmbedding.continuous
  exact AdditionalLemmas.isSmoothSubmanifold_moving_and_eventually (by norm_num)
    (K.isSmoothLink.isSmoothSubmanifold (Manifold.Orientation.euclidean 3)) hc hv h₀ h₁

/-- A subset of `[0, 1] × ℝ³` that contains segments from one of its points in three independent
directions of `ℝ³` is not a smooth surface. -/
theorem not_isSmoothSubmanifold_of_segments {S : Set (unitInterval × EuclideanSpace ℝ (Fin 3))}
    (t : unitInterval) (y : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : LinearIndependent ℝ v)
    (hS : ∀ i, ∀ᶠ s : ℝ in 𝓝[≥] 0, (t, y + s • v i) ∈ S) :
    ¬ IsSmoothSubmanifold (𝓡∂ (3 + 1)) (Manifold.ProdOverHalfSpace.toProd ⁻¹' S :
      Set (OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  let j : EuclideanSpace ℝ (Fin 3) → OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)) :=
    fun x => ofProd (t, x)
  let Φ := Manifold.ProdOverHalfSpace.diffeomorph 3 (unitInterval × EuclideanSpace ℝ (Fin 3)) ∞
  have hj : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ j :=
    Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hr : ContMDiff (𝓡∂ (3 + 1)) (𝓡 3) ∞
      fun q : OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)) => (toProd q).2 :=
    contMDiff_snd.comp Φ.symm.contMDiff
  have hy : j y ∈ (Manifold.ProdOverHalfSpace.toProd ⁻¹' S :
      Set (OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)))) := by
    have := (hS 0).self_of_nhdsWithin (by simp : (0 : ℝ) ∈ Ici 0)
    simpa [j] using this
  obtain ⟨φ, hφ, hyφ, hφS⟩ := h.2 _ hy
  have hφd : φ.MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  -- the coordinates of the chart along the slice
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin (3 + 1)) := fun x => (φ (j x)).1
  have hφj : MDifferentiableAt (𝓡 3) (𝓡∂ (3 + 1)) (φ ∘ j) y :=
    (hφd.mdifferentiableAt hyφ).comp y (hj.mdifferentiableAt (by simp))
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (φ ∘ j) y) := by
    rw [mfderiv_comp y (hφd.mdifferentiableAt hyφ) (hj.mdifferentiableAt (by simp))]
    refine (hφd.mfderiv_injective hyφ).comp ?_
    have h1 := mfderiv_comp y (hr.mdifferentiableAt (by simp) (x := j y))
      (hj.mdifferentiableAt (by simp))
    have h2 : (fun q : OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)) => (toProd q).2) ∘ j =
      id := rfl
    rw [h2, mfderiv_id] at h1
    exact Function.LeftInverse.injective (g := mfderiv (𝓡∂ (3 + 1)) (𝓡 3) _ (j y)) fun w =>
      (DFunLike.congr_fun h1 w).symm
  obtain ⟨B, hF, hBi⟩ : ∃ B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)),
      HasFDerivAt F B y ∧ Function.Injective B := by
    have h1 := hφj.hasMFDerivAt.2
    simp [writtenInExtChartAt, chartAt_self_eq] at h1
    exact ⟨mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (φ ∘ j) y, hasFDerivWithinAt_univ.1 h1, hinj⟩
  have hB : ∀ i, ∀ c : Fin (3 + 1), 2 ≤ c.val → B (v i) c = 0 := fun i c hc => by
    have h1 : HasDerivAt (fun s : ℝ => y + s • v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add y
    have hF' : HasFDerivAt F B (y + (0 : ℝ) • v i) := by simpa using hF
    have hFi : HasDerivAt (F ∘ fun s : ℝ => y + s • v i) (B (v i)) 0 :=
      hF'.comp_hasDerivAt (0 : ℝ) h1
    have h2 : HasDerivAt (fun s : ℝ => F (y + s • v i) c) (B (v i) c) 0 :=
      (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hFi
    have h3 : ∀ᶠ s : ℝ in 𝓝[≥] 0, F (y + s • v i) c = 0 := by
      have h4 : ∀ᶠ s : ℝ in 𝓝[≥] 0, j (y + s • v i) ∈ φ.source := by
        refine nhdsWithin_le_nhds ?_
        have : ContinuousAt (fun s : ℝ => j (y + s • v i)) 0 :=
          hj.continuous.continuousAt.comp (by fun_prop)
        exact this (φ.open_source.mem_nhds (by simpa using hyφ))
      filter_upwards [h4, hS i] with s hs1 hs2
      exact (hφS _ hs1).1 hs2 c (by omega)
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq h3
        (h3.self_of_nhdsWithin (by simp)))
  have hli : LinearIndependent ℝ fun i => ![B (v i) 0, B (v i) 1] := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    refine hv g (hBi ?_)
    rw [map_zero, map_sum]
    have hg : ∀ c : Fin 2, ∑ i, g i * ![B (v i) 0, B (v i) 1] c = 0 := fun c => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg c
    ext c
    simp only [map_smul, PiLp.zero_apply]
    fin_cases c
    · simpa using hg 0
    · simpa using hg 1
    · simp [hB]
    · simp [hB]
  simpa using hli.fintype_card_le_finrank

/-- The surface of the cube `[-1, 1]³` at the level `1/2` is not the surface of a smooth cobordism,
as it has corners. -/
theorem not_isSmoothSurfaceCobordism_cube (K₁ K₀ : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSmoothSurfaceCobordism K₁ K₀ {p | (p.1 : ℝ) = 1 / 2 ∧ ‖WithLp.ofLp p.2‖ = 1} := by
  refine fun h => not_isSmoothSubmanifold_of_segments ⟨1 / 2, by norm_num, by norm_num⟩
    (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) ![!₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, 1]] ?_ ?_ h.2.1
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i) hg
    fin_cases i <;> simpa [Fin.sum_univ_three] using h1
  · intro i
    filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with s hs
    refine ⟨rfl, le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_) ?_⟩
    · fin_cases i <;> fin_cases k <;> simp [abs_le] <;> constructor <;> linarith [hs.1, hs.2]
    · fin_cases i
      · refine le_trans ?_ (norm_le_pi_norm _ 1)
        simp
      · refine le_trans ?_ (norm_le_pi_norm _ 0)
        simp
      · refine le_trans ?_ (norm_le_pi_norm _ 0)
        simp

/-- Two smooth cobordisms, squeezed into the lower and the upper half of `[0, 1] × ℝ³`, are a smooth
cobordism again. -/
theorem IsSmoothSurfaceCobordism.stack {K₂ K₁ K₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {S₁ S₂ : Set (unitInterval × EuclideanSpace ℝ (Fin 3))}
    (h₁ : IsSmoothSurfaceCobordism K₂ K₁ S₁) (h₂ : IsSmoothSurfaceCobordism K₁ K₀ S₂) :
    IsSmoothSurfaceCobordism K₂ K₀ {p |
      ((p.1 : ℝ) ≤ 1 / 2 ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) ∈ S₁) ∨
        (1 / 2 ≤ (p.1 : ℝ) ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) ∈ S₂)} := by
  obtain ⟨c₁, s₁, a₁, b₁⟩ := h₁
  obtain ⟨c₂, s₂, a₂, b₂⟩ := h₂
  have f₁ : Continuous fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t) :=
    continuous_projIcc.comp (by fun_prop)
  have f₂ : Continuous fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) :=
    continuous_projIcc.comp (by fun_prop)
  have hc : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin 3) => (p.1 : ℝ) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isCompact_univ.prod
      ((c₁.image continuous_snd).union (c₂.image continuous_snd))).of_isClosed_subset
      (((isClosed_le hc continuous_const).inter (c₁.isClosed.preimage
        ((f₁.comp continuous_fst).prodMk continuous_snd))).union
      ((isClosed_le continuous_const hc).inter (c₂.isClosed.preimage
        ((f₂.comp continuous_fst).prodMk continuous_snd)))) ?_
    rintro p (h | h)
    · exact ⟨mem_univ _, .inl ⟨_, h.2, rfl⟩⟩
    · exact ⟨mem_univ _, .inr ⟨_, h.2, rfl⟩⟩
  · obtain ⟨δ₁, hδ₁, e₁⟩ := Metric.eventually_nhds_iff.1 b₁
    obtain ⟨δ₂, hδ₂, e₂⟩ := Metric.eventually_nhds_iff.1 a₂
    refine AdditionalLemmas.isSmoothSubmanifold_stack (K := K₁) (lt_min hδ₁ hδ₂) s₁ s₂ (fun p hp => ?_)
      (fun p hp => ?_) fun p => Iff.rfl
    · refine Set.ext_iff.1 (e₁ (y := p.1) ?_) p.2
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by simpa using p.1.2.2)]
      have := min_le_left δ₁ δ₂
      simp only [Icc.coe_one]
      linarith
    · refine Set.ext_iff.1 (e₂ (y := p.1) ?_) p.2
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg p.1.2.1]
      exact hp.trans_le (min_le_right _ _)
  · have h := f₁.tendsto 0
    rw [show projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 by
      rw [Icc.coe_zero, mul_zero, projIcc_left]; rfl] at h
    filter_upwards [h.eventually a₁, (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (by norm_num : ((0 : unitInterval) : ℝ) < 1 / 2)] with t ht ht2
    rw [← ht]
    ext y
    exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (not_le.2 ht2),
      fun h => .inl ⟨le_of_lt ht2, h⟩⟩
  · have h := f₂.tendsto 1
    rw [show projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 by
      rw [Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]; rfl] at h
    filter_upwards [h.eventually b₂, (isOpen_lt continuous_const continuous_subtype_val).mem_nhds
      (by norm_num : (1 / 2 : ℝ) < ((1 : unitInterval) : ℝ))] with t ht ht2
    rw [← ht]
    ext y
    exact ⟨fun h => h.elim (fun h => absurd h.1 (not_le.2 ht2)) fun h => h.2,
      fun h => .inr ⟨le_of_lt ht2, h⟩⟩

/-- Stacking two smooth cobordisms in the lower and the upper half of `[0, 1] × ℝ³` glues them. -/
theorem isSurfaceGluing_stack {K₂ K₁ K₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {S₁ S₂ : Set (unitInterval × EuclideanSpace ℝ (Fin 3))}
    (h₁ : IsSmoothSurfaceCobordism K₂ K₁ S₁) (h₂ : IsSmoothSurfaceCobordism K₁ K₀ S₂) :
    IsSurfaceGluing K₂ K₁ K₀ S₁ S₂ {p |
      ((p.1 : ℝ) ≤ 1 / 2 ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1), p.2) ∈ S₁) ∨
        (1 / 2 ≤ (p.1 : ℝ) ∧ (projIcc (0 : ℝ) 1 zero_le_one (2 * p.1 - 1), p.2) ∈ S₂)} := by
  have hd₁ : ∀ t, HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := fun t =>
    (hasDerivAt_id t).div_const 2
  have hd₂ : ∀ t, HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) t := fun t =>
    ((hasDerivAt_id t).add_const 1).div_const 2
  refine ⟨h₁, h₂, fun t => t / 2, fun t => (t + 1) / 2, by fun_prop, by fun_prop, fun t =>
    ⟨by norm_num [(hd₁ t).deriv], by norm_num [(hd₂ t).deriv]⟩, by norm_num, by norm_num,
    by norm_num, fun p => ⟨?_, ?_⟩⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · have hm : 2 * (p.1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [p.1.2.1], by linarith⟩
      rw [projIcc_of_mem zero_le_one hm] at h
      exact ⟨(⟨_, hm⟩, p.2), rfl, .inl ⟨h, mul_div_cancel_left₀ _ two_ne_zero⟩⟩
    · have hm : 2 * (p.1 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [p.1.2.2]⟩
      rw [projIcc_of_mem zero_le_one hm] at h
      refine ⟨(⟨_, hm⟩, p.2), rfl, .inr ⟨h, ?_⟩⟩
      change (2 * (p.1 : ℝ) - 1 + 1) / 2 = p.1
      ring
  · rintro ⟨⟨t, x⟩, rfl : x = p.2, ⟨h, ht⟩ | ⟨h, ht⟩⟩
    · refine .inl ⟨?_, ?_⟩
      · rw [← ht]
        change (t : ℝ) / 2 ≤ 1 / 2
        linarith [t.2.2]
      · rw [← ht, mul_div_cancel₀ _ two_ne_zero, projIcc_val]
        exact h
    · refine .inr ⟨?_, ?_⟩
      · rw [← ht]
        change 1 / 2 ≤ ((t : ℝ) + 1) / 2
        linarith [t.2.1]
      · rw [← ht, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, projIcc_val]
        exact h

/-! ### Singular links -/

/-- The flat three-torus with the empty link and, as singular bundle data, the flat
`SO(3)`-bundle whose holonomies along the first two coordinate circles are the half-turns about
the first two axes: a pair with singular bundle data that satisfy the non-integral condition. -/
noncomputable def torusEmptySingularLink : SingularLink :=
  ⟨torusEmpty, TorusBundle.singularData, fun _ hx => hx.elim,
    TorusBundle.nonIntegralCondition_singularData⟩

/-- The flat three-torus with the empty link carries singular bundle data that satisfy the
non-integral condition. -/
theorem exists_singularLink_torusEmpty :
    ∃ Z : SingularLink, Z.toThreeManifoldWithLink = torusEmpty :=
  ⟨torusEmptySingularLink, rfl⟩

/-- There is an object whose link is empty: a closed connected oriented three-manifold with an
`SO(3)`-bundle that satisfies the non-integral condition on a surface. -/
theorem exists_singularLink_link_eq_empty : ∃ Z : SingularLink, Z.link = ∅ :=
  ⟨torusEmptySingularLink, rfl⟩

/-- The surface on which the data of the torus object satisfy the non-integral condition: the
coordinate two-torus `{q | q 2 = 0}`, over which the bundle has no section. -/
theorem isNonIntegralSurface_torusEmptySingularLink :
    IsNonIntegralSurface torusEmptySingularLink.bundleData {q : FlatTorus 3 | q 2 = 0} :=
  TorusBundle.isNonIntegralSurface_singularData

/-- If the bundle of the singular bundle data of an object has a continuous section over the
whole three-manifold, then the non-integral condition holds by its second clause: some closed
bicollared surface meets the link transversely in an odd number of points. -/
theorem SingularLink.exists_odd_card_of_section (Z : SingularLink)
    (σ : Z.Y → Z.bundleData.bundle.E) (hσ : Continuous σ)
    (h : ∀ y, (Z.bundleData.bundle.proj (σ y)).proj = y) :
    ∃ (S : Set Z.Y) (F : Finset S), IsTransverseSurface Z.link S F ∧ Odd F.card := by
  obtain ⟨S, F, hF, ⟨-, hodd⟩ | hodd⟩ := Z.nonIntegral
  · have hempty : {c : ConnectedComponents S |
        ¬ ∃ τ : ConnectedComponents.mk ⁻¹' {c} → Z.bundleData.bundle.E, Continuous τ ∧
          ∀ x, (Z.bundleData.bundle.proj (τ x)).proj = (x.1 : Z.Y)} = ∅ :=
      eq_empty_of_forall_notMem fun c hc => hc ⟨fun x => σ (x.1 : Z.Y),
        hσ.comp (continuous_subtype_val.comp continuous_subtype_val), fun x => h _⟩
    rw [hempty, ncard_empty] at hodd
    exact absurd hodd Nat.not_odd_zero
  · exact ⟨S, F, hF, hodd⟩

/-- **Empty link.**  If the link of an object is empty, the bundle of its singular bundle data
has no continuous section over the three-manifold: no surface meets the empty link, so the
non-integral condition holds by its first clause, and a section would restrict to every
component of every surface. -/
theorem SingularLink.not_exists_section_of_link_eq_empty (Z : SingularLink) (hZ : Z.link = ∅) :
    ¬ ∃ σ : Z.Y → Z.bundleData.bundle.E, Continuous σ ∧
      ∀ y, (Z.bundleData.bundle.proj (σ y)).proj = y := by
  rintro ⟨σ, hσ, h⟩
  obtain ⟨S, F, ⟨-, -, -, c, -, -, hcK⟩, hodd⟩ := Z.exists_odd_card_of_section σ hσ h
  have hF : F = ∅ := Finset.eq_empty_of_forall_notMem fun f hf => by
    have hmem : (f, (0 : ℝ)) ∈ c ⁻¹' Z.link := hcK ▸ ⟨hf, trivial⟩
    rw [hZ] at hmem
    exact hmem
  rw [hF] at hodd
  exact absurd hodd (by simp)

/-- **A pair with bundle data that is not an object.**  The product bundle over the flat
three-torus, read as singular bundle data for the empty link, does not satisfy the non-integral
condition: it is not the singular bundle data of any object over the torus with the empty
link. -/
theorem not_exists_singularLink_torusEmpty_trivial :
    ¬ ∃ Z : SingularLink, ∃ h : Z.toThreeManifoldWithLink = torusEmpty,
      (h ▸ Z.bundleData : SingularBundleData torusEmpty.Y torusEmpty.link) =
        SingularBundleData.ofBundle (PrincipalBundle.trivial (FlatTorus 3) SO3) := by
  rintro ⟨⟨X, D, hs, hD⟩, h, hZ⟩
  change X = torusEmpty at h
  subst h
  change D = _ at hZ
  subst hZ
  exact SingularLink.not_exists_section_of_link_eq_empty ⟨torusEmpty, _, hs, hD⟩ rfl
    ⟨fun y => (((), ((y, 1) : FlatTorus 3 × SO3)) : Unit × (FlatTorus 3 × SO3)),
      continuous_const.prodMk (continuous_id.prodMk continuous_const),
      fun y => SingularBundleData.proj_proj_ofBundle _ _⟩

/-! ### Links in the three-sphere -/

/-- **The unknot in the three-sphere.**  A great circle of the unit sphere of `ℝ⁴`, the image of
the unit circle of `ℂ` under a linear isometry `ℂ → ℝ⁴`, is a smooth link with one component. -/
theorem isSmoothLink_sphere_greatCircle (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsSmoothLink (range (GreatCircle.map j)) :=
  isSmoothLink_range (GreatCircle.isSmoothEmbedding_map j)

/-- The unknot of the three-sphere as a set: the points of the unit sphere of `ℝ⁴` whose last two
coordinates vanish form a smooth link. -/
theorem isSmoothLink_sphere_unknot :
    IsSmoothLink {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  rw [← GreatCircle.range_map_plane_zero_one]
  exact isSmoothLink_sphere_greatCircle _

/-- **The Hopf link in the three-sphere.**  The great circles `x 2 = x 3 = 0` and
`x 0 = x 1 = 0` of the unit sphere of `ℝ⁴` do not meet, and their union is a smooth link with
two components. -/
theorem isSmoothLink_sphere_hopf :
    IsSmoothLink ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  rw [← GreatCircle.range_map_plane_zero_one, ← GreatCircle.range_map_plane_two_three]
  exact (isSmoothLink_sphere_greatCircle _).union (isSmoothLink_sphere_greatCircle _)
    GreatCircle.disjoint_range_map_plane

/-- The unknot in the three-sphere, the pair `(S³, U)`: the unit sphere of `ℝ⁴` with its
standard orientation, outward normal first, and the great circle of the points whose last two
coordinates vanish. -/
noncomputable def sphereUnknot : ThreeManifoldWithLink :=
  ⟨ThreeSphere.manifold,
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0},
    isSmoothLink_sphere_unknot⟩

/-- The Hopf link in the three-sphere, the pair `(S³, H)`: the unit sphere of `ℝ⁴` with its
standard orientation and the two great circles `x 2 = x 3 = 0` and `x 0 = x 1 = 0`. -/
noncomputable def sphereHopf : ThreeManifoldWithLink :=
  ⟨ThreeSphere.manifold,
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0},
    isSmoothLink_sphere_hopf⟩

/-- The Hopf link in the three-sphere carries singular bundle data that satisfy the non-integral
condition: those of its singular flat bundle. -/
theorem exists_singularLink_sphereHopf :
    ∃ Z : SingularLink, Z.toThreeManifoldWithLink = sphereHopf :=
  ⟨hopfSingularLink, rfl⟩

/-- The three-manifold of the unknot is the unit sphere of `ℝ⁴`. -/
theorem sphereUnknot_Y : sphereUnknot.Y = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ThreeSphere.manifold_Y

/-- The unknot is connected: it is a knot, a link with one component. -/
theorem isPreconnected_sphereUnknot_link : IsPreconnected sphereUnknot.link := by
  change IsPreconnected
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
  rw [← GreatCircle.range_map_plane_zero_one]
  exact isPreconnected_range (GreatCircle.continuous_map _)

/-- The Hopf link contains the unknot and more: the point `(0, 0, 1, 0)` lies on its second
circle and not on the unknot. -/
theorem sphereUnknot_link_ssubset_sphereHopf_link :
    (sphereUnknot.link : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊂
      sphereHopf.link := by
  refine ⟨subset_union_left, fun h => ?_⟩
  have hm : (⟨EuclideanSpace.single 2 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (sphereUnknot.link : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    h (Or.inr ⟨by simp, by simp⟩)
  have h2 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) 2 = 0 := hm.1
  simp at h2

/-- The Hopf link is not connected: its two circles are disjoint closed subsets of the
three-sphere. -/
theorem not_isPreconnected_sphereHopf_link : ¬ IsPreconnected sphereHopf.link := fun h' => by
  have h : IsPreconnected
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0}) := h'
  have hc : ∀ i : Fin 4, Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hA : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ x.1 3 = 0} :=
    (isClosed_eq (hc 2) continuous_const).inter (isClosed_eq (hc 3) continuous_const)
  have hB : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 0 = 0 ∧ x.1 1 = 0} :=
    (isClosed_eq (hc 0) continuous_const).inter (isClosed_eq (hc 1) continuous_const)
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 h _ _ hA hB subset_rfl
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Or.inl ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
    ⟨⟨EuclideanSpace.single 2 1, by simp⟩, Or.inr ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  have hx : x.1 = 0 := by
    ext i
    fin_cases i
    · exact hx2.1
    · exact hx2.2
    · exact hx1.1
    · exact hx1.2
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [hx, norm_zero] at hn
  exact zero_ne_one hn

/-- **Normal vectors of the unknot.**  A tangent vector of the three-sphere at a point of the
unknot is normal to it exactly when its image in `ℝ⁴` under the differential of the inclusion
has a component in one of the last two coordinate directions: when it is not a multiple of
the velocity of the great circle. -/
theorem isNormalVector_sphereUnknot_iff
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x ∈ sphereUnknot.link)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsNormalVector (𝓡 3) sphereUnknot.link x v ↔
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
              EuclideanSpace ℝ (Fin 4)) x v) ≠ 0 ∨
        (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
              EuclideanSpace ℝ (Fin 4)) x v) ≠ 0 := by
  obtain ⟨t, rfl⟩ := ThreeSphere.exists_greatCircle_eq hx
  constructor
  · intro h
    by_contra hv
    obtain ⟨h2, h3⟩ := not_or.1 hv
    exact h (ThreeSphere.mem_span_circle t v (not_not.1 h2) (not_not.1 h3))
  · exact fun hv => ThreeSphere.notMem_span_circle _ v hv

/-- The velocity of the great circle at the point `(cos t, sin t, 0, 0)`, which the inclusion
carries to `(-sin t, cos t, 0, 0)`, is not normal to the unknot. -/
theorem not_isNormalVector_sphereUnknot_velocity (t : ℝ) :
    ¬ IsNormalVector (𝓡 3) sphereUnknot.link (ThreeSphere.greatCircle t)
      (ThreeSphere.velocity t) := fun h => by
  have := (isNormalVector_sphereUnknot_iff _ (ThreeSphere.greatCircle_mem t) _).1 h
  rw [ThreeSphere.mfderiv_coe_velocity] at this
  simp at this

/-- The unknot in the three-sphere with the base point `(1, 0, 0, 0)` and, for normal vector,
the tangent vector there that the inclusion carries to `(0, 0, 1, 0)`: the object
`(S³, U, x, v)` of `link*`. -/
noncomputable def sphereBasedUnknot : BasedLink where
  toThreeManifoldWithLink := sphereUnknot
  basepoint := ThreeSphere.basepoint
  basepoint_mem := ThreeSphere.basepoint_mem
  normal := ThreeSphere.normal
  isNormal := (isNormalVector_sphereUnknot_iff _ ThreeSphere.basepoint_mem _).2 (Or.inl (by
    rw [ThreeSphere.mfderiv_coe_normal]
    simp))

/-- The base point of the based unknot is the point `(1, 0, 0, 0)` of the three-sphere. -/
theorem sphereBasedUnknot_basepoint :
    sphereBasedUnknot.basepoint = ThreeSphere.basepoint ∧
      (ThreeSphere.basepoint : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 :=
  ⟨rfl, ThreeSphere.basepoint_coe⟩

/-- The normal vector of the based unknot is the tangent vector at the base point that the
differential of the inclusion of the three-sphere carries to `(0, 0, 1, 0)`, and it is the only
tangent vector there with this image. -/
theorem sphereBasedUnknot_normal (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      ThreeSphere.basepoint v = EuclideanSpace.single 2 1 ↔ v = sphereBasedUnknot.normal :=
  ⟨ThreeSphere.eq_normal_of_mfderiv_coe_eq, fun h => h ▸ ThreeSphere.mfderiv_coe_normal⟩

/-! ### Cobordisms of pairs over the three-sphere -/

section SphereCylinder

open Manifold.ProdOverHalfSpace

/-- The three-sphere as a closed oriented manifold with collared bordisms over it. -/
noncomputable def sphereClosedManifold : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The cylinder over the three-sphere with the surface `[0, 1] × K`, for a closed smooth
submanifold `K` of codimension two that is a smooth link: a cobordism of pairs from `(S³, K)` to
itself. -/
noncomputable def sphereLinkCylinder (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : IsSmoothLink K) (hK : IsSmoothSubmanifold (𝓡 3) K) :
    LinkCobordism ⟨ThreeSphere.manifold, K, h⟩ ⟨ThreeSphere.manifold, K, h⟩ where
  toOrientedCobordism := orientedCylinder sphereClosedManifold ThreeSphere.orientation
  surface := OrientedCylinder.cylinderOver K
  isSmoothSubmanifold := OrientedCylinder.isSmoothSubmanifold_cylinderOver (by norm_num) hK
  preimage_incl := preimage_incl_cylinderOver sphereClosedManifold K

/-- The cylinder over the unknot `(S³, U)`, a cobordism of pairs from the unknot to itself. -/
noncomputable def sphereUnknotCylinder : LinkCobordism sphereUnknot sphereUnknot :=
  sphereLinkCylinder _ isSmoothLink_sphere_unknot
    (SphereSlice.isSmoothSubmanifold_circle (by decide))

/-- The cylinder over the Hopf link `(S³, H)`, a cobordism of pairs from the Hopf link to
itself. -/
noncomputable def sphereHopfCylinder : LinkCobordism sphereHopf sphereHopf :=
  sphereLinkCylinder _ isSmoothLink_sphere_hopf
    (SphereSlice.isSmoothSubmanifold_union (SphereSlice.isSmoothSubmanifold_circle (by decide))
      (SphereSlice.isSmoothSubmanifold_circle (by decide))
      (by rw [← GreatCircle.range_map_plane_zero_one, ← GreatCircle.range_map_plane_two_three]
          exact GreatCircle.disjoint_range_map_plane))

/-- The cylinder over the Hopf link is a cylinder of pairs: a diffeomorphism onto `S³ × [0, 1]`
that is the identity on the two ends carries its surface onto `H × [0, 1]`. -/
theorem sphereHopfCylinder_isCylinder :
    ∃ ψ, Cobordism.IsCylinder sphereHopfCylinder.toOrientedCobordism ψ ∧
      ψ '' sphereHopfCylinder.surface = sphereHopf.link ×ˢ univ :=
  ⟨BordismB.cylinderDiffeomorphSwap sphereClosedManifold,
    isCylinder_orientedCylinder sphereClosedManifold ThreeSphere.orientation,
    image_cylinderOver sphereClosedManifold _⟩

/-- The unknot and the Hopf link have cylinders over the same four-manifold with different
surfaces: the surface is part of the data and is not determined by the cobordism. -/
theorem sphereUnknotCylinder_surface_ssubset :
    (sphereUnknotCylinder.surface : Set (OrientedCylinder.Space 3
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ⊂ sphereHopfCylinder.surface := by
  obtain ⟨hsub, hne⟩ := sphereUnknot_link_ssubset_sphereHopf_link
  refine ⟨fun p hp => hsub hp, fun h => hne fun y hy => ?_⟩
  exact h (show (ofProd ((⊥ : Icc (0 : ℝ) 1), y) : OrientedCylinder.Space 3 _) ∈
    OrientedCylinder.cylinderOver _ from hy)

end SphereCylinder

end InstantonFloer

/-! ### Marked links -/

namespace AdditionalLemmas

open InstantonFloer Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

/-- The origin of the flat three-torus is off the coordinate circle through `(0, 1/2, 0)`. -/
theorem proj_zero_notMem_circle :
    (FlatTorus.proj 0 : FlatTorus 3) ∉
      range (TorusAxis.circle 0 (EuclideanSpace.single 1 (1 / 2))) := by
  rw [TorusAxis.range_circle_zero]
  intro h
  have h1 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa [FlatTorus.proj] using h.1
  obtain ⟨n, hn⟩ :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (h1.symm.trans (QuotientAddGroup.mk_zero _))
  have h2 : (2 * n : ℝ) = 1 := by
    simp at hn
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The flat three-torus with a coordinate circle in the first direction, marked at the origin,
which is off the circle, with the plane of the first two coordinate directions and the first
coordinate vector. -/
noncomputable def torusMarkedLink : MarkedLink where
  toOrientedThreeManifold := TorusAxis.manifold
  link := range (TorusAxis.circle 0 (EuclideanSpace.single 1 (1 / 2)))
  isSmoothLink := ⟨1, fun _ => TorusAxis.circle 0 _,
    fun _ => TorusAxis.isSmoothEmbedding_circle 0 _,
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _⟩
  point := (FlatTorus.proj 0 : FlatTorus 3)
  point_not_mem := proj_zero_notMem_circle
  plane := MarkedTorus.plane
  finrank_plane := by exact MarkedTorus.finrank_plane
  vector := MarkedTorus.direction 0
  vector_mem := MarkedTorus.direction_mem_plane 0
  vector_ne_zero := by exact MarkedTorus.linearIndependent_direction.ne_zero 0

/-- The product cobordism of the marked torus knot: the cylinder `[0, 1] × ℝ³ / ℤ³` with the
product of the segment and the knot, the vertical segment over the marked point, and the plane and
the vector of the marked knot at every point of it. -/
noncomputable def torusMarkedCylinder : MarkedLinkCobordism torusMarkedLink torusMarkedLink where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver torusMarkedLink.link
  isSmoothSubmanifold :=
    TorusAxis.isSmoothSubmanifold_cylinderOver (TorusAxis.isSmoothSubmanifold_range_circle_zero _)
  preimage_incl := TorusAxis.preimage_incl_cylinderOver _
  curve := TorusAxis.cylinderOver {FlatTorus.proj 0}
  isClosed_curve := TorusAxis.range_arc_eq (FlatTorus.proj 0) ▸
    (isCompact_range (TorusAxis.arc _).continuous).isClosed
  disjoint_curve := disjoint_left.2 fun _ hx hx' => proj_zero_notMem_circle (hx ▸ hx')
  preimage_curve := (TorusAxis.preimage_incl_cylinderOver _).trans (by
    rw [image_singleton, image_singleton, singleton_union]
    rfl)
  isSmooth_curve := fun _ hx => MarkedTorus.exists_chart_segment _ hx
  plane := fun _ => MarkedTorus.planeAt
  finrank_plane := fun _ => MarkedTorus.finrank_planeAt
  isTransverse := fun x w hw h0 => by
    obtain ⟨u, -, rfl⟩ := MarkedTorus.mem_planeAt.1 hw
    exact MarkedTorus.notMem_span_segment _ _ fun hu => h0 (by rw [hu]; exact map_zero _)
  vector := fun x => TorusAxis.vertical (MarkedTorus.direction 0) x.1
  vector_ne_zero := fun _ h => MarkedTorus.linearIndependent_direction.ne_zero 0
    (MarkedTorus.lift_injective (h.trans (map_zero _).symm))
  isSmooth_plane := fun x => ⟨univ, fun i => TorusAxis.vertical (MarkedTorus.direction i),
    isOpen_univ, mem_univ _, fun i => (TorusAxis.contMDiff_vertical _).contMDiffOn,
    fun y _ => ⟨rfl, MarkedTorus.span_vertical _⟩⟩
  plane_inl := fun _ w => MarkedTorus.mem_planeAt.trans
    ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inl _ u).trans h⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inl _ u).symm.trans h⟩⟩
  plane_inr := fun _ w => MarkedTorus.mem_planeAt.trans
    ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inr _ u).trans h⟩,
      fun ⟨u, hu, h⟩ => ⟨u, hu, (TorusAxis.mfderiv_cylinder_incl_inr _ u).symm.trans h⟩⟩
  vector_inl := fun _ => (TorusAxis.mfderiv_cylinder_incl_inl _ _).symm
  vector_inr := fun _ => (TorusAxis.mfderiv_cylinder_incl_inr _ _).symm

/-- The product cobordism of the marked torus knot is its cylinder. -/
theorem torusMarkedCylinder_isCylinder : torusMarkedCylinder.IsCylinder :=
  ⟨TorusAxis.cylinderDiffeomorph, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver _,
    TorusAxis.image_cylinderOver _, fun x =>
      ⟨TorusAxis.mfderiv_cylinderDiffeomorph _ (0, _), fun w => by
        obtain ⟨z, rfl⟩ := (modelEquiv 3).surjective w
        have h := TorusAxis.mfderiv_cylinderDiffeomorph x.1 z
        refine MarkedTorus.mem_planeAt.trans ⟨fun ⟨u, hu, hz⟩ => ⟨u, hu, h.trans ?_⟩,
          fun ⟨u, hu, hz⟩ => ⟨u, hu, congrArg _ ?_⟩⟩
        · rw [← (modelEquiv 3).injective hz]
        · exact congrArg Prod.swap (hz.symm.trans h)⟩⟩

/-- The product cobordism of the marked torus knot is glued from two copies of itself. -/
theorem torusMarkedCylinder_isGluing :
    torusMarkedCylinder.IsGluing torusMarkedCylinder torusMarkedCylinder :=
  ⟨OrientedCylinder.lowerHalf, OrientedCylinder.upperHalf, TorusAxis.isGluing_cylinder,
    TorusAxis.preimage_lowerHalf_cylinderOver _, TorusAxis.preimage_upperHalf_cylinderOver _,
    TorusAxis.preimage_lowerHalf_cylinderOver _, TorusAxis.preimage_upperHalf_cylinderOver _,
    fun x _ _ => ⟨(TorusAxis.mfderiv_lowerHalf_vertical _ _).symm, fun _ =>
      MarkedTorus.mem_planeAt_iff_of_fixed fun u => TorusAxis.mfderiv_lowerHalf_vertical x.1 u⟩,
    fun x _ _ => ⟨(TorusAxis.mfderiv_upperHalf_vertical _ _).symm, fun _ =>
      MarkedTorus.mem_planeAt_iff_of_fixed fun u => TorusAxis.mfderiv_upperHalf_vertical x.1 u⟩⟩

/-- The planes of a cobordism of marked links are transverse to its one-manifold: a velocity of a
curve in the one-manifold that lies in the plane is zero. -/
theorem MarkedLinkCobordism.eq_zero_of_hasMFDerivWithinAt {X₁ X₀ : MarkedLink}
    (c : MarkedLinkCobordism X₁ X₀) (x : c.curve) (γ : ℝ → c.W) (h0 : γ 0 = x)
    (hγ : γ '' Ici 0 ⊆ c.curve) (w : TangentSpace (𝓡∂ (3 + 1)) (x : c.W)) (hw : w ∈ c.plane x)
    (hd : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w = 0 :=
  by_contra fun h => c.isTransverse x w hw h (Submodule.subset_span ⟨γ, h0, hγ, hd⟩)

/-- The plane of a marked link is not the whole tangent space at the marked point. -/
theorem MarkedLink.exists_notMem_plane (M : MarkedLink) :
    ∃ u : TangentSpace (𝓡 3) M.point, u ∉ M.plane := by
  by_contra! h
  have h1 := M.finrank_plane
  rw [(Submodule.eq_top_iff'.2 h : M.plane = ⊤), finrank_top] at h1
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  exact absurd (h2.symm.trans h1) (by norm_num)

/-- The one-manifold of a cobordism of marked links is not empty. -/
theorem MarkedLinkCobordism.nonempty_curve {X₁ X₀ : MarkedLink} (c : MarkedLinkCobordism X₁ X₀) :
    c.curve.Nonempty :=
  have h : Sum.inl X₁.point ∈ c.incl ⁻¹' c.curve := c.preimage_curve ▸ mem_insert _ _
  ⟨_, h⟩

/-- The one-manifold of a cobordism of marked links is compact. -/
theorem MarkedLinkCobordism.isCompact_curve {X₁ X₀ : MarkedLink} (c : MarkedLinkCobordism X₁ X₀) :
    IsCompact c.curve :=
  c.isClosed_curve.isCompact

end AdditionalLemmas

/-! ### Cobordisms with singular bundle data -/

namespace AdditionalLemmas

open InstantonFloer Set Topology SingularCobordism
open Manifold.ProdOverHalfSpace

/-- **Identities.**  Every link with singular bundle data has an identity cobordism, the product
with the unit interval.  It is glued from two copies of itself. -/
theorem SingularLink.exists_isCylinder (Z : SingularLink) :
    ∃ c : SingularLinkCobordism Z Z, c.IsCylinder ∧ c.IsGluing c c :=
  ⟨cylinder Z, isCylinder_cylinder Z, isGluing_cylinder Z⟩

/-- **An identity whose double cover is not trivial.**  For the Hopf link with its singular flat
bundle the double cover of the surface of the identity cobordism has no section. -/
theorem exists_singularLinkCobordism_hopf :
    ∃ c : SingularLinkCobordism hopfSingularLink hopfSingularLink, c.IsCylinder ∧
      ¬ ∃ s : c.surface → c.bundleData.Δ, Continuous s ∧ ∀ x, c.bundleData.cover (s x) = x := by
  refine ⟨cylinder hopfSingularLink, isCylinder_cylinder _, ?_⟩
  rintro ⟨s, hs, hc⟩
  let j : hopfSingularLink.link → (cylinder hopfSingularLink).surface := fun k =>
    ⟨(ofProd (⊥, k.1) : OrientedCylinder.Space 3 hopfSingularLink.Y), k.2⟩
  have hj : Continuous j := Continuous.subtype_mk
    ((toProdHomeomorph hopfSingularLink.Y).symm.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)) _
  have h1 : ∀ k, hopfSingularLink.bundleData.cover (s (j k)).2 = k := fun k => Subtype.ext <|
    congrArg (fun x : OrientedCylinder.Space 3 hopfSingularLink.Y => (toProd x).2)
      (congrArg Subtype.val (hc (j k)))
  have h2 : Continuous fun k => (s (j k)).2 := continuous_snd.comp (hs.comp hj)
  exact HopfSingular.not_exists_section_cover true
    ⟨fun k => (s (j k.1)).2, h2.comp continuous_subtype_val, fun k => h1 k.1⟩

/-- **The sheets are identified with the bundle.**  Two identifications of singular bundle data with
part of other bundle data that agree off the link are equal.  So the two sheets over the link cannot
be exchanged while the identification of the bundles off the link is kept. -/
theorem eq_of_isBundleIdentification {Y X E : Type} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace E] {K : Set Y} {S : Set X} {p : E → S} (hp : IsDoubleCover p)
    (P : SingularBundleData Y K) (Q : SO3Bundle (NonHausdorffDouble S p)) (R : Set Q.E) (f : Y → X)
    (Ψ Ψ' : P.bundle.E → Q.E) (h : IsBundleIdentification P.bundle Q P.reduction R f ∅ Ψ)
    (h' : IsBundleIdentification P.bundle Q P.reduction R f ∅ Ψ')
    (heq : ∀ r, (P.bundle.proj r).proj ∉ K → Ψ r = Ψ' r) : Ψ = Ψ' := by
  have hu : {r | (P.bundle.proj r).proj ∉ (∅ : Set Y)} = univ :=
    eq_univ_of_forall fun r => notMem_empty _
  obtain ⟨hc, hi, hr⟩ := h
  obtain ⟨hc', -, hr'⟩ := h'
  rw [hu] at hc hi hc'
  exact eq_of_eqOn_compl P hp Q (continuousOn_univ.1 hc) (continuousOn_univ.1 hc')
    (injOn_univ.1 hi) (fun r => (hr r (notMem_empty _)).1) (fun r => (hr' r (notMem_empty _)).1)
    (fun g r => (hr r (notMem_empty _)).2.1 g) heq

/-- **The double covers at the ends.**  The identification of the bundles at the ends of a cobordism
carries the sheets over the end links to the sheets over the boundary of the surface: it induces a
continuous bijection of the double covers of the end links with the part of the double cover of the
surface over the ends. -/
theorem CobordismBundleData.exists_coverIncl {X₁ X₀ : ThreeManifoldWithLink}
    {c : LinkCobordism X₁ X₀} {P₁ : SingularBundleData X₁.Y X₁.link}
    {P₀ : SingularBundleData X₀.Y X₀.link}
    (D : CobordismBundleData c P₁ P₀) :
    ∃ d : P₁.E ⊕ P₀.E → D.Δ, Continuous d ∧ Function.Injective d ∧
      (∀ e, (D.cover (d (.inl e)) : c.W) = c.incl (.inl (P₁.cover e))) ∧
      (∀ e, (D.cover (d (.inr e)) : c.W) = c.incl (.inr (P₀.cover e))) ∧
      range d = {δ | (D.cover δ : c.W) ∈ range c.incl} ∧
      (∀ r e, (P₁.bundle.proj r).toSum = .inr e →
        (D.bundle.proj (D.Φ (.inl r))).toSum = .inr (d (.inl e))) ∧
      ∀ r e, (P₀.bundle.proj r).toSum = .inr e →
        (D.bundle.proj (D.Φ (.inr r))).toSum = .inr (d (.inr e)) := by
  have key : ∀ {X : ThreeManifoldWithLink} {P : SingularBundleData X.Y X.link} {i : X.Y → c.W}
      {Ψ : P.bundle.E → D.bundle.E}, Function.Injective i → (∀ y, y ∈ X.link ↔ i y ∈ c.surface) →
      IsBundleIdentification P.bundle D.bundle P.reduction D.reduction i ∅ Ψ →
      ∃ d : P.E → D.Δ, Continuous d ∧ Function.Injective d ∧
        (∀ e, (D.cover (d e) : c.W) = i (P.cover e)) ∧
        (∀ δ, (D.cover δ : c.W) ∈ range i → δ ∈ range d) ∧
        ∀ r e, (P.bundle.proj r).toSum = .inr e → (D.bundle.proj (Ψ r)).toSum = .inr (d e) := by
    intro X P i Ψ hii hi h
    have hu : {r | (P.bundle.proj r).proj ∉ (∅ : Set X.Y)} = univ :=
      eq_univ_of_forall fun r => notMem_empty _
    obtain ⟨hc, hinj, hr⟩ := h
    rw [hu] at hc hinj
    obtain ⟨d, hd, hdi, hdc, hds⟩ := exists_sheet D.isDoubleCover.isCoveringMap.isOpenMap P.bundle
      D.bundle (fun y hy => (hi y).1 hy) (continuousOn_univ.1 hc) (injOn_univ.1 hinj)
      (fun r => (hr r (notMem_empty _)).1) fun g r => (hr r (notMem_empty _)).2.1 g
    refine ⟨d, hd, hdi, hdc, ?_, hds⟩
    rintro δ ⟨y, hy⟩
    obtain ⟨e, e', he, hee⟩ := ncard_eq_two.1 ((Nat.card_coe_set_eq _).symm.trans
      (P.isDoubleCover.card_fiber ⟨y, (hi y).2 (hy ▸ (D.cover δ).2)⟩))
    have h1 : ∀ a ∈ ({e, e'} : Set P.E), D.cover (d a) = D.cover δ := fun a ha => by
      rw [← hee] at ha
      refine Subtype.ext ((hdc a).trans ?_)
      rw [show P.cover a = _ from ha]
      exact hy
    by_contra hδ
    refine he (hdi (Set.eq_of_ne_of_ncard_preimage_eq_two (p := D.cover) (y := δ)
      (fun x => (Nat.card_coe_set_eq _).symm.trans (D.isDoubleCover.card_fiber x))
      (fun h => hδ ⟨e, h⟩) (h1 e (.inl rfl)) (fun h => hδ ⟨e', h⟩) (h1 e' (.inr rfl))))
  have hl : ∀ y, y ∈ X₁.link ↔ c.incl (.inl y) ∈ c.surface := fun y => by
    rw [← mem_preimage (f := c.incl), c.preimage_incl]
    simp
  have hr : ∀ y, y ∈ X₀.link ↔ c.incl (.inr y) ∈ c.surface := fun y => by
    rw [← mem_preimage (f := c.incl), c.preimage_incl]
    simp
  have hci := c.isClosedEmbedding.injective
  obtain ⟨d₁, hd₁, hi₁, hc₁, ho₁, hs₁⟩ :=
    key (hci.comp Sum.inl_injective) hl D.isIdentification_inl
  obtain ⟨d₀, hd₀, hi₀, hc₀, ho₀, hs₀⟩ :=
    key (hci.comp Sum.inr_injective) hr D.isIdentification_inr
  refine ⟨Sum.elim d₁ d₀, hd₁.sumElim hd₀, hi₁.sumElim hi₀ fun e e' h => ?_, hc₁, hc₀,
    Subset.antisymm ?_ ?_, hs₁, hs₀⟩
  · have h1 := (hc₁ e).symm.trans ((congrArg (fun δ => (D.cover δ : c.W)) h).trans (hc₀ e'))
    exact Sum.inl_ne_inr (hci h1)
  · rintro _ ⟨e | e, rfl⟩
    · exact ⟨_, (hc₁ e).symm⟩
    · exact ⟨_, (hc₀ e).symm⟩
  · rintro δ ⟨y | y, hy⟩
    · obtain ⟨e, he⟩ := ho₁ δ ⟨y, hy⟩
      exact ⟨.inl e, he⟩
    · obtain ⟨e, he⟩ := ho₀ δ ⟨y, hy⟩
      exact ⟨.inr e, he⟩

/-- **The doubled space of a cobordism.**  Two points of it lie over each point of the surface, for
all singular bundle data on the cobordism.  This is stated for the product of the Hopf link with the
unit interval, whose surface is not empty. -/
theorem exists_forall_ncard_proj_eq_two :
    ∃ (Z : SingularLink) (c : SingularLinkCobordism Z Z), c.surface.Nonempty ∧
      ∀ (D : CobordismBundleData c.toLinkCobordism Z.bundleData Z.bundleData), ∀ x ∈ c.surface,
        {y : NonHausdorffDouble c.surface D.cover | y.proj = x}.ncard = 2 :=
  ⟨hopfSingularLink, cylinder hopfSingularLink,
    ⟨(ofProd (⊥, HopfSingular.solidTorus true (1, 0)) :
      OrientedCylinder.Space 3 hopfSingularLink.Y), (HopfSingular.sphereCoordinates.mem_iff _).2
        ⟨true, (HopfSingular.coord_solidTorus true (1, 0)).trans (mul_zero _)⟩⟩,
    fun D x hx => ncard_proj_eq_two D.isDoubleCover ⟨x, hx⟩⟩

/-- Two cobordisms with singular bundle data are one morphism exactly when they are equivalent. -/
theorem SingularLinkCobordismClass.mk_eq_mk_iff {Z₁ Z₀ : SingularLink}
    (c c' : SingularLinkCobordism Z₁ Z₀) :
    (Quot.mk _ c : SingularLinkCobordismClass Z₁ Z₀) = Quot.mk _ c' ↔ c.Equiv c' :=
  SingularCobordism.mk_eq_mk_iff c c'

/-- **The identity morphism.**  Every object has exactly one morphism to itself that is represented
by a product with the unit interval. -/
theorem SingularLinkCobordismClass.existsUnique_identity (Z : SingularLink) :
    ∃! m : SingularLinkCobordismClass Z Z,
      ∃ c : SingularLinkCobordism Z Z, c.IsCylinder ∧ Quot.mk _ c = m :=
  ⟨Quot.mk _ (cylinder Z), ⟨_, isCylinder_cylinder Z, rfl⟩, by
    rintro _ ⟨c, hc, rfl⟩
    exact Quot.sound (equiv_cylinder hc)⟩

/-- **Two different morphisms.**  On the flat three-torus with its flat bundle, the cylinder whose
outgoing end is turned round is not a cylinder, and it represents another morphism. -/
theorem SingularLinkCobordismClass.exists_ne :
    ∃ (Z : SingularLink) (c c' : SingularLinkCobordism Z Z), c.IsCylinder ∧ ¬ c'.IsCylinder ∧
      (Quot.mk _ c : SingularLinkCobordismClass Z Z) ≠ Quot.mk _ c' :=
  ⟨torus, cylinder torus, flippedCylinder, isCylinder_cylinder torus,
    fun h => not_equiv_flippedCylinder (equiv_of_isCylinder (isCylinder_cylinder torus) h),
    fun h => not_equiv_flippedCylinder ((mk_eq_mk_iff _ _).1 h)⟩

/-- **Composition.**  There is a cobordism `c'` that is glued from an identity and itself, but not
from two identities. -/
theorem SingularLinkCobordism.exists_isGluing_not_isGluing :
    ∃ (Z : SingularLink) (c c' : SingularLinkCobordism Z Z),
      c.IsCylinder ∧ c.IsGluing c' c' ∧ ¬ c.IsGluing c c' :=
  ⟨torus, cylinder torus, flippedCylinder, isCylinder_cylinder torus, isGluing_flippedCylinder,
    not_isGluing_flippedCylinder⟩

open scoped Manifold in
/-- Orientations do not enter `InstantonFloer.IsFloerExcision`: one half of the three-torus may be
glued back by a reflection, and then no orientations are preserved off the tori. -/
theorem exists_isFloerExcision_forall_not_preservesAt :
    ∃ (C : Set (Manifold.FlatTorus 3)) (c : Fin 2 → (Circle × Circle) × ℝ → Manifold.FlatTorus 3)
      (Φ : Manifold.FlatTorus 3 → Manifold.FlatTorus 3), IsFloerExcision ∅ C ∅ C c c Φ ∧
        ∀ o o' : Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3),
          ∃ y ∉ ⋃ i, range fun p => c i (p, 0), ¬ o.PreservesAt o' Φ y :=
  ⟨_, _, _, TorusReflection.isFloerExcision_flip, TorusReflection.exists_not_preservesAt_flip⟩

/-! ### Gluing surfaces between oriented links -/

section SurfaceGluing

open scoped Manifold ContDiff

variable {K₁ K₀ : OrientedClassicalLink} {S : Set (unitInterval × EuclideanSpace ℝ (Fin 3))}

/-- Every surface cobordism is the cylinder over its first link followed by itself. -/
theorem isSurfaceGluing_left (h : IsSmoothSurfaceCobordism K₁.link K₀.link S) :
    IsSurfaceGluing K₁.link K₁.link K₀.link (univ ×ˢ K₁.link) S S := by
  obtain ⟨δ, hδ, hS⟩ : ∃ δ > (0 : ℝ), ∀ (t : unitInterval) x, t < δ →
      ((t, x) ∈ S ↔ x ∈ K₁.link) := by
    obtain ⟨δ, hδ, hS⟩ := Metric.eventually_nhds_iff.1 h.2.2.1
    refine ⟨δ, hδ, fun t x ht => Set.ext_iff.1 (hS ?_) x⟩
    rwa [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
  obtain ⟨f, hf, hf', h0, h0', hfδ⟩ := exists_timeChange (lt_min hδ one_pos)
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  have h1 : min δ 1 ≤ 1 := min_le_right _ _
  have hδ1 : min δ 1 ≤ δ := min_le_left _ _
  refine ⟨isSmoothSurfaceCobordism_product K₁, h, fun t => f 0 * t, f,
    contDiff_const.mul contDiff_id, hf, fun t => ⟨?_, hf' t⟩, mul_zero _, mul_one _, hfδ 1 h1,
    fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rw [deriv_const_mul_id']
    exact h0
  · obtain ⟨t, x⟩ := p
    rcases le_or_gt (min δ 1) (t : ℝ) with ht | ht
    · exact ⟨(t, x), rfl, .inr ⟨hp, hfδ _ ht⟩⟩
    have hx := (hS t x (ht.trans_le hδ1)).1 hp
    rcases le_or_gt (t : ℝ) (f 0) with ht0 | ht0
    · exact ⟨(⟨t / f 0, div_nonneg t.2.1 h0.le, (div_le_one h0).2 ht0⟩, x), rfl,
        .inl ⟨⟨mem_univ _, hx⟩, mul_div_cancel₀ _ h0.ne'⟩⟩
    · obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (lt_min hδ one_pos).le
        hf.continuous.continuousOn ⟨ht0.le, (hfδ _ le_rfl).symm ▸ ht.le⟩
      refine ⟨(⟨s, hs.1, hs.2.trans h1⟩, x), rfl, .inr ⟨(hS _ x ?_).2 hx, hst⟩⟩
      have : f s < f (min δ 1) := by rwa [hst, hfδ _ le_rfl]
      exact (hm.lt_iff_lt.1 this).trans_le hδ1
  · rintro ⟨⟨s, x⟩, rfl : x = p.2, ⟨hs, hp⟩ | ⟨hs, hp⟩⟩
    · refine (hS p.1 p.2 ?_).2 hs.2
      rw [← hp]
      exact ((mul_le_of_le_one_right h0.le s.2.2).trans_lt h0').trans_le hδ1
    · rcases le_or_gt (min δ 1) (s : ℝ) with h2 | h2
      · have h3 : (s, p.2) = p := Prod.ext (Subtype.ext ((hfδ _ h2).symm.trans hp)) rfl
        exact h3 ▸ hs
      · refine (hS p.1 p.2 ?_).2 ((hS s p.2 (h2.trans_le hδ1)).1 hs)
        rw [← hp]
        exact ((hm h2).trans_eq (hfδ _ le_rfl)).trans_le hδ1

/-- Every surface cobordism is itself followed by the cylinder over its second link. -/
theorem isSurfaceGluing_right (h : IsSmoothSurfaceCobordism K₁.link K₀.link S) :
    IsSurfaceGluing K₁.link K₀.link K₀.link S (univ ×ˢ K₀.link) S := by
  obtain ⟨δ, hδ, hS⟩ : ∃ δ > (0 : ℝ), ∀ (t : unitInterval) x, 1 - δ < t →
      ((t, x) ∈ S ↔ x ∈ K₀.link) := by
    obtain ⟨δ, hδ, hS⟩ := Metric.eventually_nhds_iff.1 h.2.2.2
    refine ⟨δ, hδ, fun t x ht => Set.ext_iff.1 (hS ?_) x⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by simpa using t.2.2)]
    simp only [Icc.coe_one]
    linarith
  obtain ⟨f, hf, hf', h0, h0', hfδ⟩ := exists_timeChange (lt_min hδ one_pos)
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  have h1 : min δ 1 ≤ 1 := min_le_right _ _
  have hδ1 : min δ 1 ≤ δ := min_le_left _ _
  have hd : ∀ t, HasDerivAt (fun t => 1 - f (1 - t)) (deriv f (1 - t)) t := fun t => by
    have h2 := (hf.differentiable (by simp) (1 - t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_sub 1)
    exact (h2.const_sub 1).congr_deriv (by ring)
  have hd' : ∀ t, HasDerivAt (fun t => 1 - f 0 * (1 - t)) (f 0) t := fun t =>
    ((((hasDerivAt_id t).const_sub 1).const_mul (f 0)).const_sub 1).congr_deriv (by ring)
  refine ⟨h, isSmoothSurfaceCobordism_product K₀, fun t => 1 - f (1 - t),
    fun t => 1 - f 0 * (1 - t), by fun_prop, by fun_prop, fun t =>
    ⟨(hf' _).trans_eq (hd t).deriv.symm, h0.trans_eq (hd' t).deriv.symm⟩, ?_, ?_, ?_,
    fun p => ⟨fun hp => ?_, ?_⟩⟩
  · simp [hfδ 1 h1]
  · simp
  · simp
  · obtain ⟨t, x⟩ := p
    rcases le_or_gt (min δ 1) (1 - t : ℝ) with ht | ht
    · refine ⟨(t, x), rfl, .inl ⟨hp, ?_⟩⟩
      change 1 - f (1 - t) = t
      rw [hfδ _ ht]
      ring
    have hx := (hS t x (by linarith)).1 hp
    rcases le_or_gt (1 - t : ℝ) (f 0) with ht0 | ht0
    · refine ⟨(⟨1 - (1 - t) / f 0, sub_nonneg.2 ((div_le_one h0).2 ht0),
        sub_le_self _ (div_nonneg (sub_nonneg.2 t.2.2) h0.le)⟩, x), rfl,
        .inr ⟨⟨mem_univ _, hx⟩, ?_⟩⟩
      change 1 - f 0 * (1 - (1 - (1 - t) / f 0)) = (t : ℝ)
      field_simp
      ring
    · obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (lt_min hδ one_pos).le
        hf.continuous.continuousOn ⟨ht0.le, (hfδ _ le_rfl).symm ▸ ht.le⟩
      have h2 : f s < f (min δ 1) := by rwa [hst, hfδ _ le_rfl]
      have h3 := hm.lt_iff_lt.1 h2
      refine ⟨(⟨1 - s, sub_nonneg.2 (hs.2.trans h1), sub_le_self _ hs.1⟩, x), rfl,
        .inl ⟨(hS _ x ?_).2 hx, ?_⟩⟩
      · change 1 - δ < 1 - s
        linarith
      · change 1 - f (1 - (1 - s)) = (t : ℝ)
        rw [sub_sub_cancel, hst]
        ring
  · rintro ⟨⟨s, x⟩, rfl : x = p.2, ⟨hs, hp⟩ | ⟨hs, hp⟩⟩
    · rcases le_or_gt (min δ 1) (1 - s : ℝ) with h2 | h2
      · have h3 : (s, p.2) = p := Prod.ext (Subtype.ext (Eq.trans (by
          change (s : ℝ) = 1 - f (1 - s)
          rw [hfδ _ h2]
          ring) hp)) rfl
        exact h3 ▸ hs
      · refine (hS p.1 p.2 ?_).2 ((hS s p.2 (by linarith)).1 hs)
        rw [← hp]
        have h3 := (hm h2).trans_eq (hfδ _ le_rfl)
        change 1 - δ < 1 - f (1 - s)
        linarith
    · refine (hS p.1 p.2 ?_).2 hs.2
      rw [← hp]
      have h3 : f 0 * (1 - s) ≤ f 0 := mul_le_of_le_one_right h0.le (by linarith [s.2.1])
      change 1 - δ < 1 - f 0 * (1 - s)
      linarith

end SurfaceGluing

/-! ### The functors on links with a curve and on based links -/

/-- **A section that twists round a line.**  In `ℝ × ℂ` the clutching map is a section of the product
bundle that twists round the line `ℝ × 0`. -/
theorem isTwistingSection_clutchingMap :
    IsTwistingSection ℝ id (PrincipalBundle.trivial (ℝ × ℂ) SO3) {q | q.2 = 0} ∅
      fun q => (q, clutchingMap q.2) := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hσ : ContinuousOn (fun q : ℝ × ℂ => (q, clutchingMap q.2)) {q | q.2 = 0}ᶜ :=
    continuousOn_id.prodMk (continuousOn_clutchingMap.comp continuous_snd.continuousOn fun _ h => h)
  refine ⟨by rwa [union_empty], fun _ _ => rfl, ?_⟩
  rintro e he - t ht ⟨s, hs, hp, h1⟩
  have h0 : (e (t, 0)).2 = 0 := (he _ (ht 0 (by simp))).2 rfl
  refine not_exists_section_of_eq_clutchingMap_smul (PrincipalBundle.trivial (ℝ × ℂ) SO3)
    (τ := fun z => (((e (t, 0)).1, z), 1)) (f := fun z => (((e (t, 0)).1, z), clutchingMap z))
    (by fun_prop) (fun z _ => Prod.ext rfl (one_mul _).symm) ?_
  exact (PrincipalBundle.trivial (ℝ × ℂ) SO3).exists_section_of_crossing hσ (fun _ _ => rfl) e he ht
    hs hp h1 (δ := fun z => ((e (t, 0)).1, z)) (by fun_prop) (Prod.ext rfl h0.symm) fun z _ hz => hz

section Functor

open CategoryTheory

variable {I : SingularFloerData} (J : SingularInstantonFunctorW I)

/-- The map of a glued cobordism of links with a curve is the composite of the maps of its two
pieces. -/
theorem SingularInstantonFunctorW.classMap_gluing {X₂ X₁ X₀ : LinkWithCurve}
    {c₁ : CurveLinkCobordism X₂ X₁} {c₂ : CurveLinkCobordism X₁ X₀} {c : CurveLinkCobordism X₂ X₀}
    (h : c₁.IsGluing c₂ c) :
    J.classMap (Quot.mk _ c) = J.classMap (Quot.mk _ c₁) ≫ J.classMap (Quot.mk _ c₂) :=
  (CategoryTheory.Quotient.sound _ (J.map_gluing c₁ c₂ c h)).trans
    (CategoryTheory.Functor.map_comp _ _ _)

/-- The map of a cylinder over a link with a curve is the identity. -/
theorem SingularInstantonFunctorW.classMap_cylinder {X : LinkWithCurve} {c : CurveLinkCobordism X X}
    (h : c.IsCylinder) : J.classMap (Quot.mk _ c) = 𝟙 (J.obj X) :=
  (CategoryTheory.Quotient.sound _ (J.map_cylinder c h)).trans (CategoryTheory.Functor.map_id _ _)

/-- The map of a cobordism of based links is the map of the cobordism of links with a curve that `♮`
makes of it. -/
theorem SingularInstantonFunctorW.naturalMap_eq (F : NaturalData) {X₁ X₀ : BasedLink}
    (c : BasedLinkCobordism X₁ X₀) : J.naturalMap F c = J.classMap (Quot.mk _ (F.map c)) :=
  rfl

/-- Based links of which `♮` makes one link with a curve have the same reduced homology. -/
theorem SingularInstantonFunctorW.naturalObj_congr (F : NaturalData) {X X' : BasedLink}
    (h : F.obj X = F.obj X') : J.naturalObj F X = J.naturalObj F X' :=
  congrArg J.obj h

/-- **The choices for `♮` exist.**  There are discs for all based links and tubes for all their
cobordisms that satisfy the conditions, and no such disc meets itself. -/
theorem NaturalData.nonempty_and_injective_disc :
    Nonempty NaturalData ∧
      ∀ (F : NaturalData) (X : BasedLink), Function.Injective (F.disc X) :=
  ⟨exists_naturalData, fun F X => (F.isNaturalDisc X).1.isEmbedding.injective⟩

/-- The curve that `♮` adds to a based link meets the link in the base point only. -/
theorem NaturalData.obj_curve_inter_link (F : NaturalData) (X : BasedLink) :
    (F.obj X).curve ∩ X.link = {X.basepoint} := by
  obtain ⟨-, h0, hd, -⟩ := F.isNaturalDisc X
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, ⟨0, by simp, by simp⟩, h0⟩,
    X.basepoint_mem⟩)
  rintro _ ⟨⟨z, -, rfl⟩, hz⟩
  have h1 : z ∈ F.disc X ⁻¹' X.link := hz
  rw [hd] at h1
  rw [h1, h0]
  rfl

/-- The surface of a cobordism of based links is a part of the surface that `♮` makes of it. -/
theorem NaturalData.surface_subset_map (F : NaturalData) {X₁ X₀ : BasedLink}
    (c : BasedLinkCobordism X₁ X₀) : c.surface ⊆ (F.map c).surface :=
  subset_union_left

end Functor

end AdditionalLemmas
