import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.AlgebraicTopology.InstantonFloer.Functor.Widening.FurtherChecks
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.ToCobordism
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.InstantonFloer.BundledCobordismEnds
import Canon.Lemmas.InstantonFloer.BundledEquivSymm
import Canon.Lemmas.InstantonFloer.BundledEquivTrans
import Canon.Lemmas.InstantonFloer.BundledGluing
import Canon.Lemmas.InstantonFloer.ClutchingSection
import Canon.Lemmas.InstantonFloer.CylinderGluing
import Canon.Lemmas.InstantonFloer.EmptyLinkData
import Canon.Lemmas.InstantonFloer.TorusBundleCobordism
import Canon.Lemmas.InstantonFloer.TorusCylinder
import Canon.Lemmas.InstantonFloer.FibreSphere
import Canon.Lemmas.InstantonFloer.GluingIso
import Canon.Lemmas.InstantonFloer.TorusManifold
import Canon.Lemmas.InstantonFloer.TorusTwist
import Mathlib.Algebra.Category.Grp.Basic
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.InstantonFloer.TorusSplitNormal
import Canon.Lemmas.InstantonFloer.TorusWink
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Lemmas.Topology.FiberBundle.TwistedAlong
import Canon.Lemmas.InstantonFloer.CobordismIso
import Canon.Lemmas.Manifold.CodimensionZero
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for cobordisms

A cobordism `InstantonFloer.Cobordism` from `Y₁` to `Y₀` is a compact manifold with boundary `W`
with an identification of the disjoint union of `Y₁` and `Y₀` with the boundary of `W`. The tests
give the examples: the cylinder `Y × [0, 1]` with its two ends, as for the sphere of dimension
three, the interval from a point to a point, the disc from the empty manifold to the circle, and
the cobordism underlying any collared oriented bordism. They show that the identification meets
every boundary point exactly once and is a homeomorphism of the two ends onto the boundary, the
inverse of the map `φ` of the source, that its differential at a point is injective with the
boundary hyperplane as range, that both ends of a cobordism are compact, so that the line is not
an end of any cobordism, that the manifold of a cobordism with two empty ends has no boundary,
and that a continuous real function on the manifold of a cobordism is bounded, as on
`Y × [0, 1]` and not on `Y × [0, 1)`.

# Tests for oriented cobordisms

An oriented cobordism `InstantonFloer.OrientedCobordism` from `Y₁` to `Y₀` is a cobordism whose
manifold carries an orientation that the identification of the ends matches with the reversed
orientation of `Y₁` and the orientation of `Y₀`. The tests take the annulus `ℝ/ℤ × [0, 1]`, the
cylinder on the circle: with all chart signs positive it is an oriented cobordism from the circle
to the circle, since the outward normal followed by the positive tangent of the circle is a
negative frame at height `0` and a positive frame at height `1`. Reversing one circle, or the
annulus alone, destroys this, and no orientation of the annulus makes it an oriented cobordism
from the positive to the negative circle. The interval `[0, 1]` is an oriented cobordism from the
point to the point for exactly one pair of signs of the two points. A cobordism of homotopy
quantum field theory (`HQFT.Cobordism`) is an oriented cobordism from its incoming to its outgoing
end, and conversely for pointed ends. For every cobordism, the boundary determinant does not
vanish, every orientation of the total space orients the cobordism for exactly one choice of signs
on the ends, and reversing all orientations keeps it oriented, while reversing the orientation of
one nonempty end alone, or of the manifold alone, does not.

Composition: `InstantonFloer.OrientedCobordism.IsGluing` says that an oriented cobordism is glued
from two others along their common end. The oriented cylinder over a closed oriented manifold is
glued from two copies of itself along its two halves, and not along the halves in the wrong
order; the two maps of a gluing of two copies of one cobordism are never the same map. In every
gluing the two pieces are parts of the composite that cover it and meet exactly along the common
end, which lies off the boundary; the ends of the composite are the outer ends of the pieces;
the orientation of the composite is determined by those of the pieces; and a gluing stays one
when all orientations are reversed or when it is read backwards. Being a composite depends only
on the isomorphism classes of the three oriented cobordisms, for the isomorphisms
`InstantonFloer.OrientedCobordism.Iso`; these classes are the morphisms of the category of
closed oriented manifolds. A gluing may be followed by an isomorphism of the composite and
preceded by isomorphisms of the two pieces.

# Tests for closed connected oriented three-manifolds

An `InstantonFloer.OrientedThreeManifold` is a compact, Hausdorff, connected smooth manifold of
dimension three with an orientation by chart signs. The tests take the flat torus `ℝ³ / ℤ³`,
whose changes of coordinates are translations, with all chart signs positive, and the same torus
with the opposite orientation. They show that such a manifold has a point, that a continuous
real function on it attains its maximum, that its only open and closed subsets are the empty
set and the whole manifold, and that every point has an open neighbourhood homeomorphic to an
open subset of `ℝ³`; Euclidean space `ℝ³` and the disjoint union of two tori are not the space
of any such manifold.

# Tests for the category of three-manifolds with non-integral bundles

An object `InstantonFloer.BundledThreeManifold` is a closed connected oriented three-manifold
with an `SO(3)`-bundle that satisfies the non-integral condition. The tests take the flat torus
`ℝ³ / ℤ³` with the flat bundle whose holonomy along the first two coordinate circles consists of
the half-turns about the first two axes and is trivial along the third: its frames over the
points `(x, y, z)` are multiplied by these half-turns when `x` or `y` is raised by one, and it
has no section over the coordinate two-torus `{q | q 2 = 0}`. A bundle with a section, such as
a product bundle, is not non-integral over any space, so the bundle of an object never has a
section. A closed connected oriented three-manifold with an `SO(3)`-bundle is an object exactly
when the bundle, read as singular bundle data with the empty link, satisfies the non-integral
condition `InstantonFloer.NonIntegralCondition` of Definition 3.1.

An `InstantonFloer.BundledCobordism` is an oriented cobordism with a bundle and an identification
of the bundles of the two ends with the restriction of that bundle to the boundary. The tests
take the cylinder over the torus with the product bundle and three identifications of the ends:
the plain one, the one whose outgoing end goes through the flip
`(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the torus and complex conjugation of the bundle, and the one
twisted at both ends by the bundle map `(q, M) ↦ (q, diag(1, -1, -1) M)`. For every bundled
cobordism the identification is a bijection of the bundles of the two ends onto the part of the
bundle over the boundary, the two ends have disjoint images, and the bundle has no section.

Morphisms: `InstantonFloer.BundledCobordismClass` is the quotient by
`InstantonFloer.BundledCobordism.Equiv`, which is an equivalence relation, so two bundled
cobordisms have the same class exactly when they are equivalent, and then their oriented
cobordisms are isomorphic. The twisted cylinder is a different triple with the class of the
cylinder; the flipped cylinder has another class.

Identities and composition: the cylinder and the twisted cylinder satisfy
`InstantonFloer.BundledCobordism.IsCylinder` and the flipped cylinder does not; the bundle of
every cylinder maps to the bundle of its object by a map that is bijective on each fibre and
inverts the identifications of the two ends. The cylinder is glued, in the sense of
`InstantonFloer.BundledCobordism.IsGluing`, from two copies of itself, and the flipped cylinder
from the cylinder followed by the flipped cylinder but not from two cylinders; in every gluing
the bundles of the pieces map injectively into the bundle of the composite, cover it, and meet
exactly in the bundle of the common end.

# Tests for bundles with second Stiefel–Whitney class dual to a locus

The second Stiefel–Whitney class of an `SO(3)`-bundle over `X` is dual to a locus `L` of codimension
two when off `L` the bundle has a section that extends over no disc normal to `L`. The flat bundle
of the torus `ℝ³ / ℤ³` above, which has no section, is dual to the coordinate circle on which the
first two coordinates are `1/2` and not to the empty locus. Every closed locus with a trivial normal
bundle is dual to the class of some bundle. A bundle is dual to the empty locus exactly when it has
a section, and it has none along a sphere that meets the locus once; the product bundle over the
two-sphere is not dual to a single point, since its class is zero; no bundle is dual to the whole
space, whose codimension is zero. It is enough to look at one normal disc at each point of the
locus. A constant section of a product bundle twists around nothing.
-/

namespace InstantonFloer.CobordismSanity

open scoped Manifold ContDiff

open Set

variable {n : ℕ} {Y₁ Y₀ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]

/-! ### Examples -/

/-- The cylinder over a closed manifold `Y` is a cobordism from `Y` to `Y`: its manifold is
diffeomorphic to `Y × [0, 1]`, with the incoming end at `Y × {0}` and the outgoing end at
`Y × {1}`. -/
theorem exists_cylinder (M : BordismB.ClosedOrientedManifold n) :
    ∃ (c : Cobordism n M.carrier M.carrier)
      (ψ : c.W ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ M.carrier × Icc (0 : ℝ) 1),
      ∀ y, ψ (c.incl (.inl y)) = (y, ⊥) ∧ ψ (c.incl (.inr y)) = (y, ⊤) :=
  ⟨(BordismB.cylinder M).toCobordism, BordismB.cylinderDiffeomorphSwap M,
    BordismB.cylinderDiffeomorphSwap_toCobordism_incl M⟩

/-- In the dimension of the source: the cylinder over the sphere of dimension three is a
cobordism from the sphere to itself whose manifold is the compact manifold `S³ × [0, 1]` of
dimension four. -/
theorem exists_cylinder_sphere :
    ∃ (c : Cobordism 3 (BordismB.unitSphere 3).carrier (BordismB.unitSphere 3).carrier)
      (ψ : c.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ (BordismB.unitSphere 3).carrier × Icc (0 : ℝ) 1),
      ∀ y, ψ (c.incl (.inl y)) = (y, ⊥) ∧ ψ (c.incl (.inr y)) = (y, ⊤) :=
  exists_cylinder (BordismB.unitSphere 3)

/-- The segment `[0, 1]` is a cobordism from a point to a point: the incoming point is the end
point `0` and the outgoing point is the end point `1`. -/
theorem exists_cobordism_segment :
    ∃ (c : Cobordism 0 (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)))
      (e : c.W ≃ₜ Icc (0 : ℝ) 1), e (c.incl (Sum.inl 0)) = ⊥ ∧ e (c.incl (Sum.inr 0)) = ⊤ := by
  refine ⟨BordismB.interval.toCobordism, Homeomorph.refl _, Subtype.ext ?_, Subtype.ext ?_⟩
  · show ((BordismB.cylinderInCollar (EuclideanSpace ℝ (Fin 0)) (Manifold.halfLineMk 0, 0)).1 : ℝ)
      = 0
    simp [BordismB.cylinderInCollar, BordismB.collarProfile]
  · show ((BordismB.cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) (Manifold.halfLineMk 0, 0)).1 : ℝ)
      = 1
    simp [BordismB.cylinderOutCollar, BordismB.collarProfile]

/-- The disc is a cobordism from the empty manifold to the circle. -/
theorem nonempty_cobordism_empty_circle :
    Nonempty (Cobordism 1 (BordismB.ClosedOrientedManifold.empty 1).carrier
      BordismB.circle.carrier) :=
  ⟨BordismB.disc.toCobordism⟩

/-- Every collared oriented bordism from `M` to `N` gives a cobordism from `M` to `N` with the
same manifold, which identifies the points of `M` and `N` with the points of the two collars at
time zero. -/
theorem exists_cobordism_of_bordism {M N : BordismB.ClosedOrientedManifold n}
    (W : BordismB M N) :
    ∃ (c : Cobordism n M.carrier N.carrier) (e : c.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.carrier),
      (∀ x, e (c.incl (Sum.inl x)) = W.inCollar (Manifold.halfLineMk 0, x)) ∧
        ∀ y, e (c.incl (Sum.inr y)) = W.outCollar (Manifold.halfLineMk 0, y) :=
  ⟨W.toCobordism, Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩

/-! ### The identification of the ends with the boundary -/

/-- Every boundary point of the manifold of a cobordism is the image of exactly one point of the
two ends. -/
theorem existsUnique_incl_eq (c : Cobordism n Y₁ Y₀) {w : c.W}
    (hw : w ∈ (𝓡∂ (n + 1)).boundary c.W) : ∃! y, c.incl y = w := by
  rw [← c.range_incl] at hw
  obtain ⟨y, rfl⟩ := hw
  exact ⟨y, rfl, fun _ h => c.isClosedEmbedding.injective h⟩

/-- The diffeomorphism `φ` of the source, as a homeomorphism: the boundary of the manifold of a
cobordism is homeomorphic to the disjoint union of the two ends, by the inverse of the
identification. -/
theorem exists_homeomorph_boundary (c : Cobordism n Y₁ Y₀) :
    ∃ φ : (𝓡∂ (n + 1)).boundary c.W ≃ₜ Y₁ ⊕ Y₀, ∀ y, (φ.symm y : c.W) = c.incl y :=
  ⟨(c.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr c.range_incl)).symm, fun _ => rfl⟩

/-- The points of the two ends go to boundary points, and different points go to different
points. -/
theorem incl_mem_boundary_and_injective (c : Cobordism n Y₁ Y₀) :
    (∀ y, c.incl y ∈ (𝓡∂ (n + 1)).boundary c.W) ∧ Function.Injective c.incl :=
  ⟨fun y => c.range_incl ▸ mem_range_self y, c.isClosedEmbedding.injective⟩

/-- A point of the incoming end and a point of the outgoing end go to different boundary
points. -/
theorem incl_inl_ne_incl_inr (c : Cobordism n Y₁ Y₀) (y₁ : Y₁) (y₀ : Y₀) :
    c.incl (Sum.inl y₁) ≠ c.incl (Sum.inr y₀) := fun h =>
  Sum.inl_ne_inr (c.isClosedEmbedding.injective h)

/-- The differential of the identification at a point of the ends is injective, and its range
is the boundary hyperplane, the tangent vectors with zeroth coordinate zero. -/
theorem range_mfderiv_incl (c : Cobordism n Y₁ Y₀) (y : Y₁ ⊕ Y₀) :
    Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y) ∧
      range (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y) =
        {v : EuclideanSpace ℝ (Fin (n + 1)) | v 0 = 0} :=
  ⟨c.injective_mfderiv y, c.range_mfderiv_incl y⟩

/-! ### Compactness -/

/-- Both ends of a cobordism are compact. -/
theorem compactSpace_ends (c : Cobordism n Y₁ Y₀) : CompactSpace Y₁ ∧ CompactSpace Y₀ := by
  have h : CompactSpace (Y₁ ⊕ Y₀) := c.isClosedEmbedding.compactSpace
  exact ⟨(Topology.IsClosedEmbedding.inl (X := Y₁) (Y := Y₀)).compactSpace,
    (Topology.IsClosedEmbedding.inr (X := Y₁) (Y := Y₀)).compactSpace⟩

/-- A manifold that is not compact is not the incoming end of any cobordism. -/
theorem isEmpty_of_noncompactSpace [NoncompactSpace Y₁] : IsEmpty (Cobordism n Y₁ Y₀) :=
  ⟨fun c => not_compactSpace_iff.2 ‹NoncompactSpace Y₁› (compactSpace_ends c).1⟩

/-- The line is not the incoming end of any cobordism. -/
theorem isEmpty_cobordism_line {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] :
    IsEmpty (Cobordism 1 (EuclideanSpace ℝ (Fin 1)) Y) :=
  isEmpty_of_noncompactSpace

/-- A continuous real function on the manifold of a cobordism is bounded above: the manifold is
compact, as `Y × [0, 1]` is and `Y × [0, 1)` is not. -/
theorem exists_forall_le (c : Cobordism n Y₁ Y₀) (f : C(c.W, ℝ)) : ∃ C : ℝ, ∀ w, f w ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous).bddAbove
  exact ⟨C, fun w => hC (mem_range_self w)⟩

/-! ### Empty ends -/

/-- The manifold of a cobordism between two empty manifolds has no boundary: it is a closed
manifold. -/
theorem boundary_eq_empty_of_isEmpty [IsEmpty Y₁] [IsEmpty Y₀] (c : Cobordism n Y₁ Y₀) :
    (𝓡∂ (n + 1)).boundary c.W = ∅ := by
  rw [← c.range_incl]
  exact range_eq_empty _

/-- The manifold of a cobordism with a nonempty end has a boundary point. -/
theorem boundary_nonempty_of_nonempty [Nonempty Y₁] (c : Cobordism n Y₁ Y₀) :
    ((𝓡∂ (n + 1)).boundary c.W).Nonempty := by
  rw [← c.range_incl]
  exact range_nonempty _

end InstantonFloer.CobordismSanity

noncomputable section

namespace InstantonFloer.OrientedCobordismSanity

open Canon.Models.Annulus Bordism.HQFTBridge Set
open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### Cobordisms of homotopy quantum field theory -/

/-- The cobordism under a cobordism of homotopy quantum field theory: the same total space, with
the incoming and the outgoing end joined into one map from their disjoint union. -/
def ofHQFT (W : HQFT.Cobordism.{0} n) : Cobordism n W.base₀.M W.base₁.M where
  W := W.W
  incl := Sum.elim W.incl₀ W.incl₁
  isClosedEmbedding := W.isClosedEmbedding_sumElim_incl
  contMDiff := W.contMDiff_sumElim_incl
  injective_mfderiv := W.injective_mfderiv_sumElim_incl
  range_incl := W.range_sumElim_incl

/-- A cobordism of homotopy quantum field theory is oriented, from its incoming to its outgoing
end, by its own chart signs. -/
theorem isOrientedBy_ofHQFT (W : HQFT.Cobordism.{0} n) :
    (ofHQFT W).IsOrientedBy W.orientation.sign W.base₀.orientation.sign
      W.base₁.orientation.sign := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have h := W.orientation₀ m
    rw [← W.mfderiv_sumElim_incl_inl m] at h
    exact h
  · have h := W.orientation₁ m
    rw [← W.mfderiv_sumElim_incl_inr m] at h
    exact h

/-- A cobordism of homotopy quantum field theory as an oriented cobordism from its incoming end
to its outgoing end. -/
def orientedOfHQFT (W : HQFT.Cobordism.{0} n) :
    OrientedCobordism n W.base₀.orientation W.base₁.orientation :=
  { ofHQFT W with
    orientation := W.orientation
    isOriented := isOrientedBy_ofHQFT W }

/-- An oriented cobordism between pointed closed manifolds as a cobordism of homotopy quantum
field theory: the map from the disjoint union of the ends is split into its two restrictions. -/
def toHQFT (P Q : HQFT.PointedClosedManifold.{0} n)
    (c : OrientedCobordism n P.orientation Q.orientation) : HQFT.Cobordism.{0} n where
  W := c.W
  orientation := c.orientation
  base₀ := P
  base₁ := Q
  incl₀ := c.incl ∘ Sum.inl
  incl₁ := c.incl ∘ Sum.inr
  isClosedEmbedding₀ := c.isClosedEmbedding.comp Topology.IsClosedEmbedding.inl
  isClosedEmbedding₁ := c.isClosedEmbedding.comp Topology.IsClosedEmbedding.inr
  contMDiff₀ := c.contMDiff.comp ContMDiff.inl
  contMDiff₁ := c.contMDiff.comp ContMDiff.inr
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact Sum.inr_ne_inl (c.isClosedEmbedding.injective h)
  range_union := by
    rw [← c.range_incl, Set.range_comp, Set.range_comp, ← Set.image_union,
      Set.range_inl_union_range_inr, Set.image_univ]
  orientation₀ m := by
    have h := c.isOriented.1 m
    rwa [← mfderiv_comp_inl (c.contMDiff.mdifferentiableAt (by simp))] at h
  orientation₁ m := by
    have h := c.isOriented.2 m
    rwa [← mfderiv_comp_inr (c.contMDiff.mdifferentiableAt (by simp))] at h

/-- From a cobordism of homotopy quantum field theory to an oriented cobordism and back. -/
theorem toHQFT_orientedOfHQFT (W : HQFT.Cobordism.{0} n) :
    toHQFT W.base₀ W.base₁ (orientedOfHQFT W) = W :=
  rfl

/-- From an oriented cobordism between pointed closed manifolds to a cobordism of homotopy
quantum field theory and back: the same map from the disjoint union of the ends. -/
theorem ofHQFT_toHQFT_incl (P Q : HQFT.PointedClosedManifold.{0} n)
    (c : OrientedCobordism n P.orientation Q.orientation) :
    (ofHQFT (toHQFT P Q c)).incl = c.incl := by
  funext y
  cases y <;> rfl

/-! ### The cylinder on the circle -/

/-- The cylinder `[0, 1] × S¹` as a cobordism from the circle to the circle: the annulus
`ℝ/ℤ × [0, 1]`, with incoming end the circle at height `0` and outgoing end the circle at
height `1`. -/
def annulus : Cobordism 1 Circ Circ := ofHQFT oddRowAnnulus

/-- The incoming end of the annulus is the circle at height `0`. -/
theorem annulus_incl_inl (θ : Circ) : annulus.incl (.inl θ) = ((θ, 0) : Ann) := rfl

/-- The outgoing end of the annulus is the circle at height `1`. -/
theorem annulus_incl_inr (θ : Circ) : annulus.incl (.inr θ) = ((θ, 1) : Ann) := rfl

/-- The identity map of the annulus to the product `S¹ × [0, 1]` carries the incoming end to the
bottom face and the outgoing end to the top face. -/
theorem annulus_prdDiffeo_incl (θ : Circ) :
    prdDiffeo.symm (annulus.incl (.inl θ)) = (θ, ⊥) ∧
      prdDiffeo.symm (annulus.incl (.inr θ)) = (θ, ⊤) := ⟨rfl, rfl⟩

/-- The chart of the annulus at a point of height less than `1 / 2` is
`(θ, s) ↦ (s, θ + const)`: the height is the first coordinate and the angle the second. -/
theorem chartAt_annulus_of_lt (p q : Ann) (hp : (p.2 : ℝ) < 1 / 2) :
    (chartAt (H := EuclideanHalfSpace (1 + 1)) (M := annulus.W) p q).1 =
      vec q.2 (L (base p.1) q.1 + 1 - base p.1) := by
  have hs : side p = false := decide_eq_false (not_le.2 hp)
  show vec (fs (side p) q.2) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) = _
  rw [hs]
  rfl

/-- The chart of the annulus at a point of height at least `1 / 2` is
`(θ, s) ↦ (1 - s, -(θ + const))`: it differs from the charts at smaller heights by minus the
identity of the plane, of determinant `1`. -/
theorem chartAt_annulus_of_le (p q : Ann) (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    (chartAt (H := EuclideanHalfSpace (1 + 1)) (M := annulus.W) p q).1 =
      vec (1 - q.2) (-(L (base p.1) q.1 + 1 - base p.1)) := by
  have hs : side p = true := decide_eq_true hp
  show vec (fs (side p) q.2) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) = _
  rw [hs]
  rfl

/-- The points at height `1 / 2` are not in the image of the ends. -/
theorem notMem_range_annulus_incl (θ : Circ) :
    ((θ, ⟨1 / 2, by norm_num, by norm_num⟩) : Ann) ∉ range annulus.incl := by
  rintro ⟨y | y, h⟩
  · have := congrArg (fun p : Ann => (p.2 : ℝ)) h
    norm_num [annulus_incl_inl] at this
  · have := congrArg (fun p : Ann => (p.2 : ℝ)) h
    norm_num [annulus_incl_inr] at this

/-- In the charts of the annulus, the differential of the incoming end sends the unit tangent
vector of the circle to the second basis vector. -/
theorem mfderiv_annulus_incl_inl (θ : Circ) :
    mfderiv (𝓡 1) (𝓡∂ (1 + 1)) annulus.incl (.inl θ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (vec 0 1)).comp (EuclideanSpace.proj (0 : Fin 1)) :=
  (oddRowAnnulus.mfderiv_sumElim_incl_inl θ).trans (incl_affine false θ).2

/-- In the charts of the annulus, the differential of the outgoing end sends the unit tangent
vector of the circle to minus the second basis vector: the chart at height `1` is
`(θ, s) ↦ (1 - s, -θ)`. -/
theorem mfderiv_annulus_incl_inr (θ : Circ) :
    mfderiv (𝓡 1) (𝓡∂ (1 + 1)) annulus.incl (.inr θ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (vec 0 (-1))).comp
        (EuclideanSpace.proj (0 : Fin 1)) :=
  (oddRowAnnulus.mfderiv_sumElim_incl_inr θ).trans (incl_affine true θ).2

/-- At the incoming end of the annulus the boundary determinant is `-1`. -/
theorem boundaryOrientationDet_annulus_inl (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) annulus.incl (.inl θ)) = -1 :=
  boundaryOrientationDet_oddRowAnnulus_inl θ

/-- At the outgoing end of the annulus the boundary determinant is `1`. -/
theorem boundaryOrientationDet_annulus_inr (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) annulus.incl (.inr θ)) = 1 :=
  boundaryOrientationDet_oddRowAnnulus_inr θ

/-- The annulus is oriented by chart signs `s` of the total space and `s₁`, `s₀` of the two
circles exactly when each circle has, at every point, the chart sign of the annulus there. -/
theorem annulus_isOrientedBy_iff (s : Ann → ℤˣ) (s₁ s₀ : Circ → ℤˣ) :
    annulus.IsOrientedBy s s₁ s₀ ↔ (∀ θ, s₁ θ = s (θ, 0)) ∧ ∀ θ, s₀ θ = s (θ, 1) := by
  refine and_congr (forall_congr' fun θ => ?_) (forall_congr' fun θ => ?_)
  · rw [boundaryOrientationDet_annulus_inl, mul_neg_one, neg_lt_zero]
    exact Int.units_cast_mul_pos_iff _ _
  · rw [boundaryOrientationDet_annulus_inr, mul_one]
    exact Int.units_cast_mul_pos_iff _ _

/-- The annulus with all chart signs positive is oriented from the circle to the circle. -/
theorem annulus_isOrientedBy :
    annulus.IsOrientedBy (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
  (annulus_isOrientedBy_iff _ _ _).2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- The annulus with all chart signs negative is oriented from the circle to the circle. -/
theorem annulus_isOrientedBy_neg :
    annulus.IsOrientedBy (fun _ => -1) (fun _ => -1) (fun _ => -1) :=
  (annulus_isOrientedBy_iff _ _ _).2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- The positive annulus is not oriented when its incoming circle is reversed. -/
theorem annulus_not_isOrientedBy_in :
    ¬ annulus.IsOrientedBy (fun _ => 1) (fun _ => -1) (fun _ => 1) := fun h =>
  absurd (((annulus_isOrientedBy_iff _ _ _).1 h).1 0) (by decide)

/-- The positive annulus is not oriented when its outgoing circle is reversed. -/
theorem annulus_not_isOrientedBy_out :
    ¬ annulus.IsOrientedBy (fun _ => 1) (fun _ => 1) (fun _ => -1) := fun h =>
  absurd (((annulus_isOrientedBy_iff _ _ _).1 h).2 0) (by decide)

/-- The negative annulus is not oriented between positive circles. -/
theorem annulus_not_isOrientedBy_total :
    ¬ annulus.IsOrientedBy (fun _ => -1) (fun _ => 1) (fun _ => 1) := fun h =>
  absurd (((annulus_isOrientedBy_iff _ _ _).1 h).1 0) (by decide)

/-- The cylinder `[0, 1] × S¹` with the product orientation, as an oriented cobordism from the
circle to the circle. -/
def cylinder : OrientedCobordism 1 oddRowCircOrientation oddRowCircOrientation :=
  orientedOfHQFT oddRowAnnulus

/-- The cobordism under the cylinder is the annulus. -/
theorem cylinder_toCobordism : cylinder.toCobordism = annulus := rfl

/-- All chart signs of the cylinder are positive. -/
theorem cylinder_sign (p : Ann) : cylinder.orientation.sign p = 1 := rfl

/-- The incoming end of the cylinder is the circle at height `0`. -/
theorem cylinder_incl_inl (θ : Circ) : cylinder.incl (.inl θ) = ((θ, 0) : Ann) := rfl

/-- The outgoing end of the cylinder is the circle at height `1`. -/
theorem cylinder_incl_inr (θ : Circ) : cylinder.incl (.inr θ) = ((θ, 1) : Ann) := rfl

/-- At the incoming end of the cylinder, the outward normal followed by the image of the positive
tangent of the circle is a negative frame: the identification of the incoming circle with its
boundary circle reverses orientation. -/
theorem boundaryOrientationDet_cylinder_inl (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) cylinder.incl (.inl θ)) = -1 :=
  boundaryOrientationDet_annulus_inl θ

/-- At the outgoing end of the cylinder, the outward normal followed by the image of the positive
tangent of the circle is a positive frame: the identification of the outgoing circle with its
boundary circle preserves orientation. -/
theorem boundaryOrientationDet_cylinder_inr (θ : Circ) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) cylinder.incl (.inr θ)) = 1 :=
  boundaryOrientationDet_annulus_inr θ

/-- An orientation which makes the annulus an oriented cobordism from the positive circle to the
positive circle has all chart signs positive. -/
theorem sign_eq_one_of_toCobordism_eq_annulus
    (c : OrientedCobordism 1 oddRowCircOrientation oddRowCircOrientation)
    (h : c.toCobordism = annulus) (p : c.W) : c.orientation.sign p = 1 := by
  obtain ⟨c₀, o, ho⟩ := c
  change c₀ = annulus at h
  subst h
  have h0 : o.sign ((0 : Circ), (0 : unitInterval)) = 1 :=
    (((annulus_isOrientedBy_iff _ _ _).1 ho).1 0).symm
  exact (sign_manifoldOrientation_ann o p _).trans h0

/-- No orientation makes the annulus an oriented cobordism from the positive circle to the
negative circle. -/
theorem not_exists_toCobordism_eq_annulus_reverse_out :
    ¬ ∃ c : OrientedCobordism 1 oddRowCircOrientation oddRowCircOrientation.reverse,
      c.toCobordism = annulus := by
  rintro ⟨⟨c₀, o, ho⟩, h⟩
  change c₀ = annulus at h
  subst h
  obtain ⟨h1, h0⟩ := (annulus_isOrientedBy_iff _ _ _).1 ho
  have e := sign_manifoldOrientation_ann o ((0 : Circ), (0 : unitInterval)) ((0 : Circ), 1)
  have h1' : (1 : ℤˣ) = o.sign ((0 : Circ), (0 : unitInterval)) := h1 0
  have h0' : (-1 : ℤˣ) = o.sign ((0 : Circ), (1 : unitInterval)) := h0 0
  rw [← h1', ← h0'] at e
  exact absurd e (by decide)

/-- No orientation makes the annulus an oriented cobordism from the negative circle to the
positive circle. -/
theorem not_exists_toCobordism_eq_annulus_reverse_in :
    ¬ ∃ c : OrientedCobordism 1 oddRowCircOrientation.reverse oddRowCircOrientation,
      c.toCobordism = annulus := by
  rintro ⟨⟨c₀, o, ho⟩, h⟩
  change c₀ = annulus at h
  subst h
  obtain ⟨h1, h0⟩ := (annulus_isOrientedBy_iff _ _ _).1 ho
  have e := sign_manifoldOrientation_ann o ((0 : Circ), (0 : unitInterval)) ((0 : Circ), 1)
  have h1' : (-1 : ℤˣ) = o.sign ((0 : Circ), (0 : unitInterval)) := h1 0
  have h0' : (1 : ℤˣ) = o.sign ((0 : Circ), (1 : unitInterval)) := h0 0
  rw [← h1', ← h0'] at e
  exact absurd e (by decide)

/-! ### The interval -/

/-- The interval `[0, 1]` as a cobordism from the point to the point, with incoming end `0` and
outgoing end `1`. -/
def interval : Cobordism 0 (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1))
  { W := Icc (0 : ℝ) 1
    incl := Sum.elim (fun _ => ⊥) (fun _ => ⊤)
    isClosedEmbedding := continuous_of_discreteTopology.isClosedEmbedding (by
      rintro (a | a) (b | b) h
      · rw [Subsingleton.elim a b]
      · exact absurd (congrArg Subtype.val h) (by norm_num)
      · exact absurd (congrArg Subtype.val h) (by norm_num)
      · rw [Subsingleton.elim a b])
    contMDiff := contMDiff_of_discreteTopology
    injective_mfderiv := fun _ a b _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b
    range_incl := by
      rw [Sum.elim_range, range_const, range_const]
      exact (boundary_Icc (x := (0 : ℝ)) (y := 1)).symm }

/-- The incoming end of the interval is `0`. -/
theorem interval_incl_inl (y : EuclideanSpace ℝ (Fin 0)) :
    interval.incl (.inl y) = (⊥ : Icc (0 : ℝ) 1) := rfl

/-- The outgoing end of the interval is `1`. -/
theorem interval_incl_inr (y : EuclideanSpace ℝ (Fin 0)) :
    interval.incl (.inr y) = (⊤ : Icc (0 : ℝ) 1) := rfl

/-- At both ends of the interval the boundary determinant is `-1`: in dimension zero the frame
is the outward normal alone. -/
theorem boundaryOrientationDet_interval
    (y : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 0) (𝓡∂ (0 + 1)) interval.incl y) = -1 :=
  HQFT.boundaryOrientationDet_zero _

/-- The interval is oriented by chart signs `s` of `[0, 1]` and signs `s₁`, `s₀` of the two
points exactly when the incoming point has the chart sign of the interval at `0` and the
outgoing point has minus the chart sign of the interval at `1`: the chart of `[0, 1]` at `1`
is `t ↦ 1 - t`, and in it the interval runs backwards. -/
theorem interval_isOrientedBy_iff (s : Icc (0 : ℝ) 1 → ℤˣ)
    (s₁ s₀ : EuclideanSpace ℝ (Fin 0) → ℤˣ) :
    interval.IsOrientedBy s s₁ s₀ ↔ s₁ 0 = s ⊥ ∧ s₀ 0 = -s ⊤ := by
  refine and_congr ⟨fun h => ?_, fun h y => ?_⟩ ⟨fun h => ?_, fun h y => ?_⟩
  · have := h 0
    rw [boundaryOrientationDet_interval, mul_neg_one, neg_lt_zero] at this
    exact (Int.units_cast_mul_pos_iff _ _).1 this
  · rw [boundaryOrientationDet_interval, mul_neg_one, neg_lt_zero, Subsingleton.elim y 0]
    exact (Int.units_cast_mul_pos_iff _ _).2 h
  · have := h 0
    rw [boundaryOrientationDet_interval, mul_neg_one, neg_pos] at this
    exact (Int.units_cast_mul_neg_iff _ _).1 this
  · rw [boundaryOrientationDet_interval, mul_neg_one, neg_pos, Subsingleton.elim y 0]
    exact (Int.units_cast_mul_neg_iff _ _).2 h

/-! ### Properties of all cobordisms -/

section General

variable {Y₁ Y₀ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]

/-- The boundary determinant of a cobordism is not zero at any point of its ends: the
differential of the ends is injective into the boundary hyperplane. -/
theorem boundaryOrientationDet_ne_zero (c : Cobordism n Y₁ Y₀) (y : Y₁ ⊕ Y₀) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl y) ≠ 0 :=
  HQFT.boundaryOrientationDet_ne_zero_of_injective _ (c.injective_mfderiv y)
    (c.mfderiv_incl_apply_zero y)

/-- Reversing the orientation of the total space and of both ends keeps a cobordism
oriented. -/
theorem isOrientedBy_neg_iff (c : Cobordism n Y₁ Y₀) (s : c.W → ℤˣ) (s₁ : Y₁ → ℤˣ)
    (s₀ : Y₀ → ℤˣ) :
    c.IsOrientedBy (fun p => -s p) (fun y => -s₁ y) (fun y => -s₀ y) ↔
      c.IsOrientedBy s s₁ s₀ := by
  simp only [Cobordism.IsOrientedBy, neg_mul_neg]

/-- The orientation of the total space determines those of the ends. -/
theorem eq_of_isOrientedBy (c : Cobordism n Y₁ Y₀) {s : c.W → ℤˣ} {s₁ s₁' : Y₁ → ℤˣ}
    {s₀ s₀' : Y₀ → ℤˣ} (h : c.IsOrientedBy s s₁ s₀) (h' : c.IsOrientedBy s s₁' s₀') :
    s₁ = s₁' ∧ s₀ = s₀' := by
  have key : ∀ (u v v' : ℤˣ) (D : ℝ), (((u * v : ℤˣ) : ℤ) : ℝ) * D < 0 →
      (((u * v' : ℤˣ) : ℤ) : ℝ) * D < 0 → v = v' := by
    intro u v v' D h1 h2
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      rcases Int.units_eq_one_or v' with rfl | rfl <;>
      first
        | rfl
        | (exfalso; norm_num at h1 h2; linarith)
  refine ⟨funext fun y => key _ _ _ _ (h.1 y) (h'.1 y), funext fun y =>
    key (s (c.incl (.inr y))) _ _ (-HQFT.boundaryOrientationDet
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inr y))) ?_ ?_⟩
  · rw [mul_neg, neg_lt_zero]
    exact h.2 y
  · rw [mul_neg, neg_lt_zero]
    exact h'.2 y

/-- Every orientation of the total space of a cobordism orients it, for suitable signs on the
ends: at each point of the ends the boundary determinant is positive or negative. -/
theorem exists_isOrientedBy (c : Cobordism n Y₁ Y₀) (s : c.W → ℤˣ) :
    ∃ s₁ s₀, c.IsOrientedBy s s₁ s₀ := by
  refine ⟨fun y => if 0 < HQFT.boundaryOrientationDet
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inl y)) then -s (c.incl (.inl y))
      else s (c.incl (.inl y)),
    fun y => if 0 < HQFT.boundaryOrientationDet
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inr y)) then s (c.incl (.inr y))
      else -s (c.incl (.inr y)), fun y => ?_, fun y => ?_⟩
  · have hD := boundaryOrientationDet_ne_zero c (.inl y)
    by_cases hpos : 0 < HQFT.boundaryOrientationDet
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inl y))
    · simp only [hpos, if_true, mul_neg, Int.units_mul_self, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_lt_zero]
    · simp only [hpos, if_false, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
      exact lt_of_le_of_ne (not_lt.1 hpos) hD
  · have hD := boundaryOrientationDet_ne_zero c (.inr y)
    by_cases hpos : 0 < HQFT.boundaryOrientationDet
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inr y))
    · simp only [hpos, if_true, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    · simp only [hpos, if_false, mul_neg, Int.units_mul_self, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_mul, one_mul, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.1 hpos) hD

variable [IsManifold (𝓡 n) ∞ Y₁] [IsManifold (𝓡 n) ∞ Y₀]
  {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁} {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- An oriented cobordism with the orientations of the total space and of both ends reversed is
an oriented cobordism between the reversed ends. -/
def reverse (c : OrientedCobordism n o₁ o₀) : OrientedCobordism n o₁.reverse o₀.reverse :=
  { c.toCobordism with
    orientation := c.orientation.reverse
    isOriented := (isOrientedBy_neg_iff _ _ _ _).2 c.isOriented }

/-- An oriented cobordism from `Y₁` to `Y₀` read backwards: with the orientation of the total
space reversed, the same manifold is an oriented cobordism from `Y₀` to `Y₁`. -/
def flip (c : OrientedCobordism n o₁ o₀) : OrientedCobordism n o₀ o₁ where
  W := c.W
  incl := c.incl ∘ Sum.swap
  isClosedEmbedding := c.isClosedEmbedding.comp (Homeomorph.sumComm Y₀ Y₁).isClosedEmbedding
  contMDiff := c.contMDiff.comp ContMDiff.swap
  injective_mfderiv y := by
    cases y with
    | inl y =>
      rw [mfderiv_comp_swap_inl (c.contMDiff.mdifferentiableAt (by simp))]
      exact c.injective_mfderiv (.inr y)
    | inr y =>
      rw [mfderiv_comp_swap_inr (c.contMDiff.mdifferentiableAt (by simp))]
      exact c.injective_mfderiv (.inl y)
  range_incl := ((Equiv.sumComm Y₀ Y₁).surjective.range_comp c.incl).trans c.range_incl
  orientation := c.orientation.reverse
  isOriented := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have h := c.isOriented.2 y
      rw [mfderiv_comp_swap_inl (c.contMDiff.mdifferentiableAt (by simp))]
      show ((((-c.orientation.sign (c.incl (.inr y)) * o₀.sign y : ℤˣ) : ℤ) : ℝ)) * _ < 0
      rw [neg_mul, Units.val_neg, Int.cast_neg, neg_mul]
      linarith
    · have h := c.isOriented.1 y
      rw [mfderiv_comp_swap_inr (c.contMDiff.mdifferentiableAt (by simp))]
      show 0 < ((((-c.orientation.sign (c.incl (.inl y)) * o₁.sign y : ℤˣ) : ℤ) : ℝ)) * _
      rw [neg_mul, Units.val_neg, Int.cast_neg, neg_mul]
      linarith

/-- The incoming end of the cobordism read backwards is the outgoing end. -/
theorem flip_incl_inl (c : OrientedCobordism n o₁ o₀) (y : Y₀) :
    (flip c).incl (.inl y) = c.incl (.inr y) := rfl

/-- The outgoing end of the cobordism read backwards is the incoming end. -/
theorem flip_incl_inr (c : OrientedCobordism n o₁ o₀) (y : Y₁) :
    (flip c).incl (.inr y) = c.incl (.inl y) := rfl

/-- The chart signs of the cobordism read backwards are the opposite signs. -/
theorem flip_sign (c : OrientedCobordism n o₁ o₀) (p : c.W) :
    (flip c).orientation.sign p = -c.orientation.sign p := rfl

/-- An oriented cobordism and the same cobordism with its manifold oriented the other way (as
happens when a component has no boundary) are not isomorphic by the identity map: an isomorphism
between them moves some point. -/
theorem exists_iso_apply_ne (c : OrientedCobordism n o₁ o₀) [Nonempty c.W]
    (h : c.toCobordism.IsOrientedBy c.orientation.reverse.sign o₁.sign o₀.sign)
    (ψ : c.Iso ⟨c.toCobordism, c.orientation.reverse, h⟩) : ∃ w, ψ.toDiffeomorph w ≠ w := by
  by_contra hne
  push Not at hne
  obtain ⟨w⟩ := ‹Nonempty c.W›
  have hp := ψ.isPreserving w
  have e : (ψ.toDiffeomorph : c.W → c.W) = id := funext hne
  rw [e, mfderiv_id] at hp
  have e1 : LinearMap.det ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toLinearMap)
      = 1 := by simp
  change 0 < (((c.orientation.sign w * -c.orientation.sign w : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toLinearMap) at hp
  rw [e1, mul_neg, Int.units_mul_self] at hp
  norm_num at hp

/-- The orientations of the two ends of an oriented cobordism are the only chart signs of the
ends for which the cobordism, with the orientation of its manifold, is oriented. -/
theorem sign_eq_of_isOrientedBy (c : OrientedCobordism n o₁ o₀) {s₁ : Y₁ → ℤˣ} {s₀ : Y₀ → ℤˣ}
    (h : c.toCobordism.IsOrientedBy c.orientation.sign s₁ s₀) : s₁ = o₁.sign ∧ s₀ = o₀.sign :=
  eq_of_isOrientedBy c.toCobordism h c.isOriented

/-- An oriented cobordism with a nonempty incoming end is not oriented any more when the
orientation of the incoming end alone is reversed. -/
theorem not_isOrientedBy_reverse_in [Nonempty Y₁] (c : OrientedCobordism n o₁ o₀) :
    ¬ c.toCobordism.IsOrientedBy c.orientation.sign o₁.reverse.sign o₀.sign := fun h => by
  obtain ⟨y⟩ := ‹Nonempty Y₁›
  exact neg_units_ne_self (o₁.sign y) (congrFun (sign_eq_of_isOrientedBy c h).1 y)

/-- An oriented cobordism with a nonempty outgoing end is not oriented any more when the
orientation of the outgoing end alone is reversed. -/
theorem not_isOrientedBy_reverse_out [Nonempty Y₀] (c : OrientedCobordism n o₁ o₀) :
    ¬ c.toCobordism.IsOrientedBy c.orientation.sign o₁.sign o₀.reverse.sign := fun h => by
  obtain ⟨y⟩ := ‹Nonempty Y₀›
  exact neg_units_ne_self (o₀.sign y) (congrFun (sign_eq_of_isOrientedBy c h).2 y)

/-- An oriented cobordism with a nonempty end is not oriented any more when the orientation of
its manifold alone is reversed. -/
theorem not_isOrientedBy_reverse_total [Nonempty (Y₁ ⊕ Y₀)] (c : OrientedCobordism n o₁ o₀) :
    ¬ c.toCobordism.IsOrientedBy c.orientation.reverse.sign o₁.sign o₀.sign := fun h => by
  obtain ⟨y | y⟩ := ‹Nonempty (Y₁ ⊕ Y₀)›
  · have h1 := h.1 y
    have h2 := c.isOriented.1 y
    change ((((-c.orientation.sign (c.incl (.inl y)) * o₁.sign y : ℤˣ) : ℤ) : ℝ)) * _ < 0 at h1
    rw [neg_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1
    linarith
  · have h1 := h.2 y
    have h2 := c.isOriented.2 y
    change 0 < ((((-c.orientation.sign (c.incl (.inr y)) * o₀.sign y : ℤˣ) : ℤ) : ℝ)) * _ at h1
    rw [neg_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1
    linarith

/-- **Every closed oriented manifold has an identity**: the oriented cylinder `[0, 1] × M` is the
cylinder on `(M, o)`, for either orientation `o`. -/
theorem exists_isCylinder (M : BordismB.ClosedOrientedManifold n)
    (o : HQFT.ManifoldOrientation (𝓡 n) M.carrier) :
    ∃ (c : OrientedCobordism n o o)
      (ψ : c.W ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ M.carrier × Icc (0 : ℝ) 1),
      Cobordism.IsCylinder c ψ :=
  ⟨orientedCylinder M o, BordismB.cylinderDiffeomorphSwap M, isCylinder_orientedCylinder M o⟩

/-- In the dimension of the source: the identity of the flat three-torus is the cylinder
`[0, 1] × ℝ³ / ℤ³` with the product orientation. -/
theorem torus_isCylinder : Cobordism.IsCylinder TorusAxis.cylinder TorusAxis.cylinderDiffeomorph :=
  TorusAxis.isCylinder_cylinder

/-- The cylinder whose outgoing end is flipped by the orientation-preserving involution
`(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` is an oriented cobordism from the torus to itself that is not
its identity, by any diffeomorphism: the identifications of both ends matter. -/
theorem not_isCylinder_flipCylinder
    (ψ : TorusAxis.flipCylinder.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯
      Manifold.FlatTorus 3 × Icc (0 : ℝ) 1) :
    ¬ Cobordism.IsCylinder TorusAxis.flipCylinder ψ :=
  TorusAxis.not_isCylinder_flipCylinder ψ

end General

/-! ### Gluing of oriented cobordisms -/

section Gluing

open Manifold.ProdOverHalfSpace OrientedCylinder

/-- The oriented cylinder over a closed oriented manifold is a composite of two copies of
itself: it is glued from the first along `(t, y) ↦ (t / 2, y)` and from the second along
`(t, y) ↦ ((1 + t) / 2, y)`. -/
theorem orientedCylinder_isGluing_halves (M : BordismB.ClosedOrientedManifold n)
    (o : HQFT.ManifoldOrientation (𝓡 n) M.carrier) :
    ∃ j₁ j₂ : Space n M.carrier → Space n M.carrier,
      (orientedCylinder M o).IsGluing (orientedCylinder M o) (orientedCylinder M o) j₁ j₂ ∧
      (∀ p, ((toProd (j₁ p)).1 : ℝ) = ((toProd p).1 : ℝ) / 2 ∧ (toProd (j₁ p)).2 = (toProd p).2) ∧
      ∀ p, ((toProd (j₂ p)).1 : ℝ) = (1 + ((toProd p).1 : ℝ)) / 2 ∧
        (toProd (j₂ p)).2 = (toProd p).2 :=
  ⟨lowerHalf, upperHalf, orientedCylinder_isGluing M o,
    fun p => ⟨coe_fst_toProd_lowerHalf p, snd_toProd_lowerHalf p⟩,
    fun p => ⟨coe_fst_toProd_upperHalf p, snd_toProd_upperHalf p⟩⟩

/-- Some oriented cobordism from a nonempty closed oriented manifold to itself is a composite of
two copies of itself: the cylinder over the flat three-torus. -/
theorem exists_isGluing_nonempty :
    ∃ (n : ℕ) (M : BordismB.ClosedOrientedManifold n)
      (o : HQFT.ManifoldOrientation (𝓡 n) M.carrier) (c : OrientedCobordism n o o)
      (j₁ j₂ : c.W → c.W), Nonempty M.carrier ∧ c.IsGluing c c j₁ j₂ :=
  ⟨3, TorusAxis.closedManifold, TorusAxis.orientation, TorusAxis.cylinder, lowerHalf, upperHalf,
    ⟨Manifold.FlatTorus.proj 0⟩, orientedCylinder_isGluing TorusAxis.closedManifold _⟩

variable {Y₂ Y₁ Y₀ : Type} [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₂]
  [IsManifold (𝓡 n) ∞ Y₂] [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀] {o₂ : HQFT.ManifoldOrientation (𝓡 n) Y₂}
  {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁} {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}
  {c₁ : OrientedCobordism n o₂ o₁} {c₂ : OrientedCobordism n o₁ o₀}
  {c : OrientedCobordism n o₂ o₀} {j₁ : c₁.W → c.W} {j₂ : c₂.W → c.W}

/-- The two maps of a gluing are injective: each piece is a part of the composite. -/
theorem isGluing_injective (h : c₁.IsGluing c₂ c j₁ j₂) :
    Function.Injective j₁ ∧ Function.Injective j₂ :=
  ⟨h.1.injective, h.2.2.2.2.1.injective⟩

/-- Every point of a composite lies in one of the two pieces. -/
theorem isGluing_exists_eq (h : c₁.IsGluing c₂ c j₁ j₂) (w : c.W) :
    (∃ x, j₁ x = w) ∨ ∃ x, j₂ x = w := by
  have hw : w ∈ range j₁ ∪ range j₂ := h.2.2.2.2.2.2.2.2.1 ▸ mem_univ w
  exact hw

/-- The two pieces of a composite meet exactly along the common end: a point of the first piece
and a point of the second go to the same point of the composite exactly when they are the two
copies of one point of the middle manifold. -/
theorem isGluing_eq_iff (h : c₁.IsGluing c₂ c j₁ j₂) (x₁ : c₁.W) (x₂ : c₂.W) :
    j₁ x₁ = j₂ x₂ ↔ ∃ y : Y₁, x₁ = c₁.incl (.inr y) ∧ x₂ = c₂.incl (.inl y) := by
  obtain ⟨hj₁, -, -, -, hj₂, -, -, -, -, hinter, hseam, -, -⟩ := h
  constructor
  · intro he
    have hm : j₁ x₁ ∈ range j₁ ∩ range j₂ := ⟨mem_range_self _, he ▸ mem_range_self _⟩
    rw [hinter] at hm
    obtain ⟨y, hy⟩ := hm
    refine ⟨y, (hj₁.injective hy).symm, hj₂.injective ?_⟩
    rw [← he, ← hseam y]
    exact hy.symm
  · rintro ⟨y, rfl, rfl⟩
    exact hseam y

/-- The ends of a composite are the incoming end of the first piece and the outgoing end of the
second. -/
theorem isGluing_incl (h : c₁.IsGluing c₂ c j₁ j₂) (y : Y₂ ⊕ Y₀) :
    c.incl y = Sum.elim (fun y => j₁ (c₁.incl (.inl y))) (fun y => j₂ (c₂.incl (.inr y))) y := by
  cases y with
  | inl y => exact (h.2.2.2.2.2.2.2.2.2.2.2.1 y).symm
  | inr y => exact (h.2.2.2.2.2.2.2.2.2.2.2.2 y).symm

/-- The common end of the two pieces lies inside the composite: none of its points goes to the
boundary. -/
theorem isGluing_seam_notMem_boundary (h : c₁.IsGluing c₂ c j₁ j₂) (y : Y₁) :
    j₁ (c₁.incl (.inr y)) ∉ (𝓡∂ (n + 1)).boundary c.W := by
  rw [← c.range_incl]
  rintro ⟨z, hz⟩
  rw [isGluing_incl h z] at hz
  cases z with
  | inl z =>
    have h1 := c₁.isClosedEmbedding.injective ((isGluing_injective h).1 hz)
    exact Sum.inl_ne_inr h1
  | inr z =>
    obtain ⟨y', h1, h2⟩ := (isGluing_eq_iff h _ _).1 hz.symm
    exact Sum.inl_ne_inr (c₂.isClosedEmbedding.injective h2).symm

/-- Of the points of the first piece, exactly those of its incoming end go to the boundary of
the composite. -/
theorem isGluing_preimage_boundary_left (h : c₁.IsGluing c₂ c j₁ j₂) :
    j₁ ⁻¹' (𝓡∂ (n + 1)).boundary c.W = range fun y : Y₂ => c₁.incl (.inl y) := by
  ext x
  rw [mem_preimage, ← c.range_incl]
  constructor
  · rintro ⟨z, hz⟩
    rw [isGluing_incl h z] at hz
    cases z with
    | inl z => exact ⟨z, (isGluing_injective h).1 hz⟩
    | inr z =>
      obtain ⟨y', -, h2⟩ := (isGluing_eq_iff h _ _).1 hz.symm
      exact absurd (c₂.isClosedEmbedding.injective h2).symm Sum.inl_ne_inr
  · rintro ⟨y, rfl⟩
    exact ⟨.inl y, (h.2.2.2.2.2.2.2.2.2.2.2.1 y).symm⟩

/-- Of the points of the second piece, exactly those of its outgoing end go to the boundary of
the composite. -/
theorem isGluing_preimage_boundary_right (h : c₁.IsGluing c₂ c j₁ j₂) :
    j₂ ⁻¹' (𝓡∂ (n + 1)).boundary c.W = range fun y : Y₀ => c₂.incl (.inr y) := by
  ext x
  rw [mem_preimage, ← c.range_incl]
  constructor
  · rintro ⟨z, hz⟩
    rw [isGluing_incl h z] at hz
    cases z with
    | inl z =>
      obtain ⟨y', h1, -⟩ := (isGluing_eq_iff h _ _).1 hz
      exact absurd (c₁.isClosedEmbedding.injective h1) Sum.inl_ne_inr
    | inr z => exact ⟨z, (isGluing_injective h).2 hz⟩
  · rintro ⟨y, rfl⟩
    exact ⟨.inr y, (h.2.2.2.2.2.2.2.2.2.2.2.2 y).symm⟩

/-- The orientation of a composite is determined by those of its pieces: an orientation of its
manifold for which both maps of the gluing preserve orientation has the chart signs of the
composite. -/
theorem isGluing_sign_eq (h : c₁.IsGluing c₂ c j₁ j₂)
    {s : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) c.W} (hs₁ : c₁.orientation.IsPreserving s j₁)
    (hs₂ : c₂.orientation.IsPreserving s j₂) : s.sign = c.orientation.sign := by
  have key : ∀ (a u v : ℤˣ) (D : ℝ), 0 < (((a * u : ℤˣ) : ℤ) : ℝ) * D →
      0 < (((a * v : ℤˣ) : ℤ) : ℝ) * D → u = v := by
    intro a u v D hu hv
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul] at hv
      linarith
    · rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul] at hu
      linarith
    · rfl
  funext w
  rcases isGluing_exists_eq h w with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact key _ _ _ _ (hs₁ x) (h.2.2.2.1 x)
  · exact key _ _ _ _ (hs₂ x) (h.2.2.2.2.2.2.2.1 x)

/-- A composite stays a composite when the orientations of the three manifolds and of the three
ends are reversed. -/
theorem isGluing_reverse (h : c₁.IsGluing c₂ c j₁ j₂) :
    (reverse c₁).IsGluing (reverse c₂) (reverse c) j₁ j₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, fun x => ?_, h5, h6, h7, fun x => ?_, h9⟩
  · have := h4 x
    change 0 < (((-c₁.orientation.sign x * -c.orientation.sign (j₁ x) : ℤˣ) : ℤ) : ℝ) * _
    rwa [neg_mul_neg]
  · have := h8 x
    change 0 < (((-c₂.orientation.sign x * -c.orientation.sign (j₂ x) : ℤˣ) : ℤ) : ℝ) * _
    rwa [neg_mul_neg]

/-- A composite read backwards is the composite of the two pieces read backwards, in the other
order. -/
theorem isGluing_flip (h : c₁.IsGluing c₂ c j₁ j₂) :
    (flip c₂).IsGluing (flip c₁) (flip c) j₂ j₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hunion, hinter, hseam, hin, hout⟩ := h
  refine ⟨h5, h6, h7, fun x => ?_, h1, h2, h3, fun x => ?_, ?_, ?_, fun y => (hseam y).symm,
    hout, hin⟩
  · have := h8 x
    change 0 < (((-c₂.orientation.sign x * -c.orientation.sign (j₂ x) : ℤˣ) : ℤ) : ℝ) * _
    rwa [neg_mul_neg]
  · have := h4 x
    change 0 < (((-c₁.orientation.sign x * -c.orientation.sign (j₁ x) : ℤˣ) : ℤ) : ℝ) * _
    rwa [neg_mul_neg]
  · exact (union_comm _ _).trans hunion
  · exact (inter_comm _ _).trans (hinter.trans (congrArg range (funext hseam)))

/-- An oriented cobordism is not glued from two copies of one oriented cobordism between nonempty
manifolds along one and the same map: the outgoing end of the first copy and the incoming end of
the second, which a gluing identifies, are different parts of the copy.  In particular the two
maps are not both the identity. -/
theorem isGluing_maps_ne [Nonempty Y₁] {c₀ c : OrientedCobordism n o₁ o₁} {j₁ j₂ : c₀.W → c.W}
    (h : c₀.IsGluing c₀ c j₁ j₂) : j₁ ≠ j₂ := fun he => by
  obtain ⟨y⟩ := ‹Nonempty Y₁›
  have h1 := h.2.2.2.2.2.2.2.2.2.2.1 y
  rw [he] at h1
  exact Sum.inl_ne_inr (c₀.isClosedEmbedding.injective (h.2.2.2.2.1.injective h1)).symm

/-- The oriented cylinder over a nonempty closed oriented manifold is not glued from two copies
of itself along the two halves in the wrong order: the incoming end of the first copy would go
to the middle level. -/
theorem not_isGluing_halves_swap (M : BordismB.ClosedOrientedManifold n) [Nonempty M.carrier]
    (o : HQFT.ManifoldOrientation (𝓡 n) M.carrier) :
    ¬ (orientedCylinder M o).IsGluing (orientedCylinder M o) (orientedCylinder M o)
      (upperHalf : Space n M.carrier → Space n M.carrier)
      (lowerHalf : Space n M.carrier → Space n M.carrier) := fun h => by
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have h1 := h.2.2.2.2.2.2.2.2.2.2.2.1 y
  have h2 : (orientedCylinder M o).incl (.inl y) = (ofProd (⊥, y) : Space n M.carrier) :=
    InstantonFloer.cylinder_incl_inl M y
  rw [h2] at h1
  have h3 : ((toProd (upperHalf (ofProd (⊥, y) : Space n M.carrier))).1 : ℝ) =
      ((toProd (ofProd (⊥, y) : Space n M.carrier)).1 : ℝ) :=
    congrArg (fun p : Space n M.carrier => ((toProd p).1 : ℝ)) h1
  have h0 : ((toProd (ofProd (⊥, y) : Space n M.carrier)).1 : ℝ) = 0 := rfl
  rw [coe_fst_toProd_upperHalf, h0] at h3
  norm_num at h3

/-- A composite stays a composite when it is replaced by an isomorphic oriented cobordism: the
two gluing maps are followed by the isomorphism. -/
theorem isGluing_comp_iso {c' : OrientedCobordism n o₂ o₀} (h : c₁.IsGluing c₂ c j₁ j₂)
    (ψ : c.Iso c') : c₁.IsGluing c₂ c' (ψ.toDiffeomorph ∘ j₁) (ψ.toDiffeomorph ∘ j₂) :=
  h.comp_iso ψ

/-- A composite stays a composite when its two pieces are replaced by isomorphic oriented
cobordisms: the two gluing maps are preceded by the isomorphisms. -/
theorem isGluing_iso_comp {c₁' : OrientedCobordism n o₂ o₁} {c₂' : OrientedCobordism n o₁ o₀}
    (h : c₁.IsGluing c₂ c j₁ j₂) (φ₁ : c₁'.Iso c₁) (φ₂ : c₂'.Iso c₂) :
    c₁'.IsGluing c₂' c (j₁ ∘ φ₁.toDiffeomorph) (j₂ ∘ φ₂.toDiffeomorph) :=
  (h.iso_comp_left φ₁).iso_comp_right φ₂

/-- **Composition is defined on isomorphism classes.**  Whether an oriented cobordism is a
composite of two others depends only on the isomorphism classes of the three oriented
cobordisms: the morphisms of the category of closed oriented manifolds are the isomorphism
classes, and the gluing of representatives composes them. -/
theorem exists_isGluing_iff_of_iso {c₁' : OrientedCobordism n o₂ o₁}
    {c₂' : OrientedCobordism n o₁ o₀} {c' : OrientedCobordism n o₂ o₀}
    (φ₁ : Nonempty (c₁.Iso c₁')) (φ₂ : Nonempty (c₂.Iso c₂')) (ψ : Nonempty (c.Iso c')) :
    (∃ j₁ j₂, c₁.IsGluing c₂ c j₁ j₂) ↔ ∃ j₁ j₂, c₁'.IsGluing c₂' c' j₁ j₂ := by
  obtain ⟨φ₁⟩ := φ₁
  obtain ⟨φ₂⟩ := φ₂
  obtain ⟨ψ⟩ := ψ
  exact ⟨fun ⟨_, _, h⟩ => ⟨_, _, h.exists_of_iso φ₁.symm φ₂.symm ψ⟩,
    fun ⟨_, _, h⟩ => ⟨_, _, h.exists_of_iso φ₁ φ₂ ψ.symm⟩⟩

/-- The identity of the cylinder `[0, 1] × Y` is an isomorphism of the oriented cylinder with
itself; following the gluing of the cylinder from its two halves by it gives the gluing along
the two halves back. -/
theorem orientedCylinder_isGluing_comp_refl (M : BordismB.ClosedOrientedManifold n)
    (o : HQFT.ManifoldOrientation (𝓡 n) M.carrier) :
    ∃ ψ : (orientedCylinder M o).Iso (orientedCylinder M o), (∀ p, ψ.toDiffeomorph p = p) ∧
      (orientedCylinder M o).IsGluing (orientedCylinder M o) (orientedCylinder M o)
        (ψ.toDiffeomorph ∘ (lowerHalf : Space n M.carrier → Space n M.carrier))
        (ψ.toDiffeomorph ∘ (upperHalf : Space n M.carrier → Space n M.carrier)) :=
  ⟨OrientedCobordism.Iso.refl _, fun _ => rfl,
    (orientedCylinder_isGluing M o).comp_iso (OrientedCobordism.Iso.refl _)⟩

end Gluing

section Class

variable {Y₁ Y₀ : Type} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀] {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁}
  {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- Every morphism of the category of closed oriented manifolds is the class of an oriented
cobordism. -/
theorem class_exists_mk_eq (f : OrientedCobordismClass n o₁ o₀) :
    ∃ c : OrientedCobordism n o₁ o₀, Quot.mk _ c = f :=
  Quot.exists_rep f

/-- Two oriented cobordisms give the same morphism exactly when they are isomorphic. -/
theorem class_mk_eq_mk_iff (c c' : OrientedCobordism n o₁ o₀) :
    (Quot.mk _ c : OrientedCobordismClass n o₁ o₀) = Quot.mk _ c' ↔ Nonempty (c.Iso c') := by
  refine ⟨fun h => Equivalence.eqvGen_iff ?_ |>.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  exact ⟨fun c => ⟨.refl c⟩, fun ⟨ψ⟩ => ⟨ψ.symm⟩, fun ⟨ψ⟩ ⟨ψ'⟩ => ⟨ψ.trans ψ'⟩⟩

end Class

end InstantonFloer.OrientedCobordismSanity

end

namespace InstantonFloer.OrientedThreeManifoldSanity

open Set Topology

open scoped Manifold ContDiff

open Manifold (FlatTorus)

/-! ### Examples -/

/-- The flat three-torus `ℝ³ / ℤ³` is a closed connected oriented three-manifold, with all chart
signs positive. -/
theorem torus_sign (q : FlatTorus 3) : TorusAxis.manifold.orientation.sign q = 1 :=
  rfl

/-- A closed connected oriented three-manifold with the opposite orientation: the same
manifold, with every chart sign reversed. -/
noncomputable def reverse (M : OrientedThreeManifold) : OrientedThreeManifold :=
  { M with orientation := M.orientation.reverse }

/-- The manifold with the opposite orientation has the same points. -/
theorem reverse_Y (M : OrientedThreeManifold) : (reverse M).Y = M.Y :=
  rfl

/-- The chart signs of the manifold with the opposite orientation are the opposite signs. -/
theorem reverse_sign (M : OrientedThreeManifold) (y : M.Y) :
    (reverse M).orientation.sign y = -M.orientation.sign y :=
  rfl

/-- The flat three-torus with the opposite orientation has all chart signs negative: the torus
carries two orientations with constant chart signs. -/
theorem reverse_torus_sign (q : FlatTorus 3) :
    (reverse TorusAxis.manifold).orientation.sign q = -1 :=
  rfl

/-- Reversing the orientation twice gives back every chart sign. -/
theorem reverse_reverse_sign (M : OrientedThreeManifold) (y : M.Y) :
    (reverse (reverse M)).orientation.sign y = M.orientation.sign y :=
  neg_neg (M.orientation.sign y)

/-- The opposite orientation of a closed connected oriented three-manifold is another
orientation: it differs from the given one at every point. -/
theorem reverse_sign_ne (M : OrientedThreeManifold) (y : M.Y) :
    (reverse M).orientation.sign y ≠ M.orientation.sign y := by
  rw [reverse_sign]
  rcases Int.units_eq_one_or (M.orientation.sign y) with h | h <;> rw [h] <;> decide

/-! ### Closed, connected, of dimension three -/

/-- A closed connected oriented three-manifold has a point. -/
theorem nonempty (M : OrientedThreeManifold) : Nonempty M.Y :=
  inferInstance

/-- A continuous real function on a closed connected oriented three-manifold attains its
maximum: the manifold is compact. -/
theorem exists_forall_le (M : OrientedThreeManifold) (f : C(M.Y, ℝ)) : ∃ y₀, ∀ y, f y ≤ f y₀ := by
  obtain ⟨y₀, -, h⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M.Y))
    f.continuous.continuousOn
  exact ⟨y₀, fun y => h (mem_univ y)⟩

/-- A subset of a closed connected oriented three-manifold that is open and closed is empty or
everything: the manifold is connected. -/
theorem isClopen_iff (M : OrientedThreeManifold) (s : Set M.Y) :
    IsClopen s ↔ s = ∅ ∨ s = univ :=
  _root_.isClopen_iff

/-- Every point of a closed connected oriented three-manifold has an open neighbourhood
homeomorphic to an open subset of `ℝ³`: the manifold has dimension three. -/
theorem exists_homeomorph_open (M : OrientedThreeManifold) (y : M.Y) :
    ∃ (U : Set M.Y) (V : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ y ∈ U ∧ IsOpen V ∧
      Nonempty (U ≃ₜ V) :=
  ⟨_, _, (chartAt (EuclideanSpace ℝ (Fin 3)) y).open_source, mem_chart_source _ y,
    (chartAt (EuclideanSpace ℝ (Fin 3)) y).open_target,
    ⟨(chartAt (EuclideanSpace ℝ (Fin 3)) y).toHomeomorphSourceTarget⟩⟩

/-- Euclidean space `ℝ³` is not the space of a closed connected oriented three-manifold: it is
not compact. -/
theorem isEmpty_homeomorph_euclidean (M : OrientedThreeManifold) :
    IsEmpty (M.Y ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun e => (not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3))))
    e.compactSpace⟩

/-- The disjoint union of two flat three-tori is not the space of a closed connected oriented
three-manifold: it is not connected. -/
theorem isEmpty_homeomorph_sum (M : OrientedThreeManifold) :
    IsEmpty (M.Y ≃ₜ FlatTorus 3 ⊕ FlatTorus 3) :=
  ⟨fun e => by
    have hcl : IsClopen (e ⁻¹' range (Sum.inl : FlatTorus 3 → FlatTorus 3 ⊕ FlatTorus 3)) :=
      (isClopen_range_inl).preimage e.continuous
    rcases (isClopen_iff M _).1 hcl with h | h
    · have : e.symm (Sum.inl (Manifold.FlatTorus.proj 0)) ∈
          e ⁻¹' range (Sum.inl : FlatTorus 3 → FlatTorus 3 ⊕ FlatTorus 3) := by
        simp
      rw [h] at this
      exact this
    · have : e.symm (Sum.inr (Manifold.FlatTorus.proj 0)) ∈
          e ⁻¹' range (Sum.inl : FlatTorus 3 → FlatTorus 3 ⊕ FlatTorus 3) := by
        rw [h]
        exact mem_univ _
      simp at this⟩

end InstantonFloer.OrientedThreeManifoldSanity

namespace InstantonFloer.BundledSanity

open Set MulOpposite
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

variable {X₂ X₁ X₀ X : BundledThreeManifold}

/-! ### Objects -/

/-- A bundle with a continuous section is not non-integral, over any space: on every surface,
every connected component carries the restriction of the section, so the number of components
without a section is zero. -/
theorem not_isNonIntegral_of_section {Y : Type} [TopologicalSpace Y] (P : SO3Bundle Y)
    (σ : Y → P.E) (hσ : Continuous σ) (h : ∀ y, P.proj (σ y) = y) : ¬ P.IsNonIntegral := by
  rintro ⟨S, -, hodd⟩
  have hempty : {c : ConnectedComponents S | ¬ ∃ τ : ConnectedComponents.mk ⁻¹' {c} → P.E,
      Continuous τ ∧ ∀ x, P.proj (τ x) = (x.1 : Y)} = ∅ :=
    eq_empty_of_forall_notMem fun c hc => hc ⟨fun x => σ (x.1 : Y),
      hσ.comp (continuous_subtype_val.comp continuous_subtype_val), fun x => h _⟩
  rw [hempty, ncard_empty] at hodd
  exact Nat.not_odd_zero hodd

/-- The product bundle `Y × SO(3)` is not non-integral, over any space `Y`. -/
theorem not_isNonIntegral_trivial (Y : Type) [TopologicalSpace Y] :
    ¬ SO3Bundle.IsNonIntegral (PrincipalBundle.trivial Y SO3) :=
  not_isNonIntegral_of_section _ (fun y => ((y, 1) : Y × SO3))
    (continuous_id.prodMk continuous_const) fun _ => rfl

/-- The bundle of an object of the category has no continuous section: it is not a product
bundle. -/
theorem not_exists_section (X : BundledThreeManifold) :
    ¬ ∃ σ : X.Y → X.P.E, Continuous σ ∧ ∀ y, X.P.proj (σ y) = y :=
  fun ⟨σ, hσ, h⟩ => not_isNonIntegral_of_section X.P σ hσ h X.isNonIntegral

/-- The flat three-torus `ℝ³ / ℤ³` with the flat `SO(3)`-bundle whose holonomy along the first
two coordinate circles consists of the half-turns about the first two axes: an object of the
category. -/
noncomputable def torus : BundledThreeManifold :=
  TorusBundle.bundled

/-- The three-manifold of the object `torus` is the flat three-torus. -/
theorem torus_Y : torus.Y = FlatTorus 3 :=
  rfl

/-- The orientation of the object `torus` has all chart signs positive. -/
theorem torus_orientation_sign (q : FlatTorus 3) : torus.orientation.sign q = 1 :=
  rfl

/-- The point of the bundle of `torus` over the point `(x, y, z)` of the torus with the matrix
`Θ(x, y) = diag(e^{iπy}, e^{iπx}, e^{iπ(x+y)})`. -/
noncomputable def frame (x y z : ℝ) : torus.P.E :=
  (⟨(FlatTorus.proj !₂[x, y, z], TorusBundle.phase x y), x, y, 1, rfl, rfl, by
    rw [TorusBundle.complexify_one, Matrix.mul_one]⟩ : TorusBundle.Total)

/-- The point `frame x y z` lies over the point `(x, y, z)` of the torus. -/
theorem proj_frame (x y z : ℝ) : torus.P.proj (frame x y z) = FlatTorus.proj !₂[x, y, z] :=
  rfl

/-- **Holonomy along the first circle.**  Going once around the first coordinate circle
multiplies the frame by the half-turn `diag(1, -1, -1)` about the first axis. -/
theorem frame_add_one_left (x y z : ℝ) : frame (x + 1) y z = op rotationPi • frame x y z := by
  refine Subtype.ext (Prod.ext ?_ (TorusBundle.phase_add_one_left x y))
  funext i
  fin_cases i
  · exact AddCircle.coe_add_period (1 : ℝ) x
  · rfl
  · rfl

/-- **Holonomy along the second circle.**  Going once around the second coordinate circle
multiplies the frame by the half-turn `diag(-1, 1, -1)` about the second axis. -/
theorem frame_add_one_right (x y z : ℝ) :
    frame x (y + 1) z = op TorusBundle.halfTurn • frame x y z := by
  refine Subtype.ext (Prod.ext ?_ (TorusBundle.phase_add_one_right x y))
  funext i
  fin_cases i
  · rfl
  · exact AddCircle.coe_add_period (1 : ℝ) y
  · rfl

/-- **No holonomy along the third circle.**  Going once around the third coordinate circle
returns the frame. -/
theorem frame_add_one_third (x y z : ℝ) : frame x y (z + 1) = frame x y z := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact AddCircle.coe_add_period (1 : ℝ) z

/-- The two holonomies are the half-turns about the first and the second axis. -/
theorem coe_holonomy :
    (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1] ∧
      (TorusBundle.halfTurn : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1] :=
  ⟨rfl, rfl⟩

/-- The two holonomies are different rotations, neither of them the identity. -/
theorem holonomy_ne :
    rotationPi ≠ 1 ∧ TorusBundle.halfTurn ≠ 1 ∧ rotationPi ≠ TorusBundle.halfTurn := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
    simp [TorusBundle.coe_rotationPi] at h'
    norm_num at h'
  · have h' := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
    simp [TorusBundle.coe_halfTurn] at h'
    norm_num at h'
  · have h' := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
    simp [TorusBundle.coe_halfTurn, TorusBundle.coe_rotationPi] at h'
    norm_num at h'

/-- The bundle of `torus` has no continuous section over the coordinate two-torus
`{q | q 2 = 0}`: this connected surface is the one on which its non-integral condition holds. -/
theorem not_exists_section_slice :
    ¬ ∃ σ : {q : FlatTorus 3 | q 2 = 0} → torus.P.E, Continuous σ ∧
      ∀ x, torus.P.proj (σ x) = (x : FlatTorus 3) :=
  TorusBundle.not_exists_section_slice

/-- **The condition on the objects is Definition 3.1 for the empty link.**  A closed connected
oriented three-manifold `M` with an `SO(3)`-bundle `P` is an object of the category exactly when
`P`, read as singular bundle data on `M` with the empty link (the empty double cover, the bundle
`P` and the empty reduction), satisfies the non-integral condition. -/
theorem exists_bundledThreeManifold_iff (M : OrientedThreeManifold) (P : SO3Bundle M.Y) :
    (∃ X : BundledThreeManifold, ∃ h : X.toOrientedThreeManifold = M, h ▸ X.P = P) ↔
      NonIntegralCondition (SingularBundleData.ofBundle P) := by
  rw [SingularBundleData.nonIntegralCondition_ofBundle_iff]
  constructor
  · rintro ⟨X, rfl, rfl⟩
    exact X.isNonIntegral
  · intro h
    exact ⟨⟨M, P, h⟩, rfl, rfl⟩

/-! ### Cobordisms with bundles -/

/-- The cylinder `[0, 1] × ℝ³ / ℤ³` with the product of the segment and the bundle of `torus`,
and the copies of that bundle at the levels `0` and `1`: a bundled cobordism from `torus` to
`torus`. -/
noncomputable def torusCylinder : BundledCobordism torus torus :=
  TorusBundle.cylinder

/-- The incoming end of `torusCylinder` is the level `0`. -/
theorem torusCylinder_incl_inl (y : FlatTorus 3) :
    torusCylinder.incl (Sum.inl y) = (ofProd (⊥, y) : OrientedCylinder.Space 3 (FlatTorus 3)) :=
  TorusAxis.cylinder_incl_inl y

/-- The outgoing end of `torusCylinder` is the level `1`. -/
theorem torusCylinder_incl_inr (y : FlatTorus 3) :
    torusCylinder.incl (Sum.inr y) = (ofProd (⊤, y) : OrientedCylinder.Space 3 (FlatTorus 3)) :=
  TorusAxis.cylinder_incl_inr y

/-- The total space of the bundle of `torusCylinder` is the product of the segment with the
total space of the bundle of `torus`. -/
theorem torusCylinder_E : torusCylinder.P.E = (Icc (0 : ℝ) 1 × torus.P.E) :=
  rfl

/-- The point `(t, p)` of the bundle of `torusCylinder` lies over the point `(t, y)` of the
cylinder, where `p` lies over `y`. -/
theorem torusCylinder_proj (t : Icc (0 : ℝ) 1) (p : torus.P.E) :
    torusCylinder.P.proj (show torusCylinder.P.E from (t, p)) =
      (ofProd (t, torus.P.proj p) : OrientedCylinder.Space 3 (FlatTorus 3)) :=
  rfl

/-- The rotation group acts on the bundle of `torusCylinder` through the second factor. -/
theorem torusCylinder_smul (g : SO3) (t : Icc (0 : ℝ) 1) (p : torus.P.E) :
    op g • (show torusCylinder.P.E from (t, p)) = (show torusCylinder.P.E from (t, op g • p)) :=
  rfl

/-- The bundle of the incoming end of `torusCylinder` is the copy of the bundle of `torus` at
the level `0`. -/
theorem torusCylinder_Φ_inl (q : torus.P.E) :
    torusCylinder.Φ (Sum.inl q) = (show torusCylinder.P.E from (⊥, q)) :=
  rfl

/-- The bundle of the outgoing end of `torusCylinder` is the copy of the bundle of `torus` at
the level `1`. -/
theorem torusCylinder_Φ_inr (q : torus.P.E) :
    torusCylinder.Φ (Sum.inr q) = (show torusCylinder.P.E from (⊤, q)) :=
  rfl

/-- The bundle map over the boundary of a bundled cobordism takes its values over the
boundary. -/
theorem proj_Φ_mem_boundary (c : BundledCobordism X₁ X₀) (q : X₁.P.E ⊕ X₀.P.E) :
    c.P.proj (c.Φ q) ∈ (𝓡∂ (3 + 1)).boundary c.W := by
  have h : c.Φ q ∈ range c.Φ := mem_range_self q
  rwa [c.range_Φ] at h

/-- **The bundle map over the boundary is an isomorphism.**  Every point of the bundle of a
bundled cobordism that lies over the boundary is the image of exactly one point of the bundles
of the two ends. -/
theorem existsUnique_Φ_eq (c : BundledCobordism X₁ X₀) (p : c.P.E)
    (hp : c.P.proj p ∈ (𝓡∂ (3 + 1)).boundary c.W) : ∃! q, c.Φ q = p := by
  have h : p ∈ range c.Φ := by
    rw [c.range_Φ]
    exact hp
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, rfl, fun q' hq' => c.injective_Φ hq'⟩

/-- The bundles of the incoming and of the outgoing end of a bundled cobordism have disjoint
images. -/
theorem Φ_inl_ne_Φ_inr (c : BundledCobordism X₁ X₀) (q₁ : X₁.P.E) (q₀ : X₀.P.E) :
    c.Φ (Sum.inl q₁) ≠ c.Φ (Sum.inr q₀) :=
  c.Φ_inl_ne_Φ_inr q₁ q₀

/-- The bundle of a bundled cobordism has no continuous section: a product bundle on a
cobordism is not the bundle of any morphism of the category. -/
theorem not_exists_section_cobordism (c : BundledCobordism X₁ X₀) :
    ¬ ∃ τ : c.W → c.P.E, Continuous τ ∧ ∀ w, c.P.proj (τ w) = w :=
  c.not_exists_section

/-- The cylinder `[0, 1] × ℝ³ / ℤ³` with the product bundle whose outgoing end is identified
through the flip `(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the torus and the complex conjugation of the
bundle: another bundled cobordism from `torus` to `torus`. -/
noncomputable def torusFlip : BundledCobordism torus torus :=
  TorusBundle.flipCylinder

/-- The outgoing end of `torusFlip` is the level `1`, through the flip. -/
theorem torusFlip_incl_inr (y : FlatTorus 3) :
    torusFlip.incl (Sum.inr y) =
      (ofProd (⊤, TorusAxis.flip y) : OrientedCylinder.Space 3 (FlatTorus 3)) :=
  TorusAxis.flipCylinder_incl_inr y

/-- The bundle of the outgoing end of `torusFlip` is the flipped copy of the bundle of `torus`
at the level `1`. -/
theorem torusFlip_Φ_inr (q : torus.P.E) :
    torusFlip.Φ (Sum.inr q) = (show torusFlip.P.E from (⊤, TorusBundle.flipMap q)) :=
  rfl

/-- The cylinder `[0, 1] × ℝ³ / ℤ³` with the product bundle, both ends identified through the
bundle map `(q, M) ↦ (q, diag(1, -1, -1) M)`: a third bundled cobordism from `torus` to
`torus`. -/
noncomputable def torusTwist : BundledCobordism torus torus :=
  TorusBundle.twistCylinder

/-- The cobordisms `torusTwist` and `torusCylinder` have the same oriented cobordism and the
same bundle, and their bundle maps over the boundary differ at every point. -/
theorem torusTwist_Φ_ne (q : torus.P.E ⊕ torus.P.E) : torusTwist.Φ q ≠ torusCylinder.Φ q := by
  rcases q with q | q
  · exact fun h => TorusBundle.twist_ne q (congrArg Prod.snd h)
  · exact fun h => TorusBundle.twist_ne q (congrArg Prod.snd h)

/-! ### Morphisms -/

/-- **Equivalence of bundled cobordisms is an equivalence relation**, so that two bundled
cobordisms have the same class exactly when they are equivalent. -/
theorem equivalence_equiv (X₁ X₀ : BundledThreeManifold) :
    Equivalence fun c c' : BundledCobordism X₁ X₀ => c.Equiv c' :=
  ⟨BundledCobordism.Equiv.refl, BundledCobordism.Equiv.symm, BundledCobordism.Equiv.trans⟩

/-- Two bundled cobordisms give the same morphism exactly when they are equivalent. -/
theorem mk_eq_mk_iff (c c' : BundledCobordism X₁ X₀) :
    (Quot.mk _ c : BundledCobordismClass X₁ X₀) = Quot.mk _ c' ↔ c.Equiv c' :=
  (equivalence_equiv X₁ X₀).quot_mk_eq_iff c c'

/-- Two bundled cobordisms that give the same morphism have isomorphic oriented cobordisms: a
morphism of the category has an underlying oriented cobordism, up to isomorphism. -/
theorem nonempty_iso_of_mk_eq {c c' : BundledCobordism X₁ X₀}
    (h : (Quot.mk _ c : BundledCobordismClass X₁ X₀) = Quot.mk _ c') :
    Nonempty (c.toOrientedCobordism.Iso c'.toOrientedCobordism) :=
  ((mk_eq_mk_iff c c').1 h).nonempty_iso

/-- **A different triple giving the same morphism.**  The cobordism `torusTwist` gives the same
morphism as `torusCylinder`: the bundle map `(t, p) ↦ (t, twist p)` over the identity of the
cylinder intertwines the bundle maps over the boundary. -/
theorem mk_torusTwist :
    (Quot.mk _ torusTwist : BundledCobordismClass torus torus) = Quot.mk _ torusCylinder :=
  ((mk_eq_mk_iff _ _).2 TorusBundle.equiv_cylinder_twistCylinder).symm

/-- **Two different morphisms.**  The cobordisms `torusCylinder` and `torusFlip` have the same
manifold and the same bundle, and give different morphisms from `torus` to `torus`: no
diffeomorphism of the cylinder is the identity on the incoming end and the flip on the outgoing
end. -/
theorem mk_torusCylinder_ne_mk_torusFlip :
    (Quot.mk _ torusCylinder : BundledCobordismClass torus torus) ≠ Quot.mk _ torusFlip :=
  fun h => TorusBundle.not_equiv_cylinder_flipCylinder ((mk_eq_mk_iff _ _).1 h)

/-- There are two different morphisms in the category: two bundled cobordisms between the same
objects with different classes. -/
theorem exists_mk_ne : ∃ (X : BundledThreeManifold) (c c' : BundledCobordism X X),
    (Quot.mk _ c : BundledCobordismClass X X) ≠ Quot.mk _ c' :=
  ⟨torus, torusCylinder, torusFlip, mk_torusCylinder_ne_mk_torusFlip⟩

/-- Some object of the category has two different morphisms to itself: its type of morphisms,
the classes of bundled cobordisms from it to itself, has two different elements. -/
theorem exists_class_ne :
    ∃ (X : BundledThreeManifold) (a b : BundledCobordismClass X X), a ≠ b :=
  ⟨torus, Quot.mk _ torusCylinder, Quot.mk _ torusFlip, mk_torusCylinder_ne_mk_torusFlip⟩

/-- There are two different bundled cobordisms that are equivalent: a morphism of the category
is not a single triple. -/
theorem exists_equiv_ne :
    ∃ (X : BundledThreeManifold) (c c' : BundledCobordism X X), c.Equiv c' ∧ c ≠ c' := by
  refine ⟨torus, torusCylinder, torusTwist, TorusBundle.equiv_cylinder_twistCylinder, fun h => ?_⟩
  have key : ∀ c : BundledCobordism torus torus, torusCylinder = c →
      c.Φ (Sum.inl (frame 0 0 0)) ≍ torusCylinder.Φ (Sum.inl (frame 0 0 0)) := by
    rintro _ rfl
    rfl
  exact torusTwist_Φ_ne (Sum.inl (frame 0 0 0)) (eq_of_heq (key _ h))

/-! ### Identities -/

/-- **The cylinder is a cylinder**: `torusCylinder` satisfies `BundledCobordism.IsCylinder`. -/
theorem torusCylinder_isCylinder : torusCylinder.IsCylinder :=
  TorusBundle.isCylinder_cylinder

/-- The cobordism `torusTwist`, which gives the same morphism as `torusCylinder`, is a cylinder
as well. -/
theorem torusTwist_isCylinder : torusTwist.IsCylinder :=
  TorusBundle.isCylinder_twistCylinder

/-- **The flipped cylinder is not a cylinder.** -/
theorem not_isCylinder_torusFlip : ¬ torusFlip.IsCylinder :=
  TorusBundle.not_isCylinder_flipCylinder

/-- **Both ends must be fixed**: the cobordism under `torusFlip`, whose incoming end is the
standard one and whose outgoing end is flipped, is a cylinder cobordism by no diffeomorphism. -/
theorem not_cobordism_isCylinder_torusFlip
    (ψ : torusFlip.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ torus.Y × Icc (0 : ℝ) 1) :
    ¬ Cobordism.IsCylinder torusFlip.toOrientedCobordism ψ :=
  TorusAxis.not_isCylinder_flipCylinder ψ

/-- **The bundle of a cylinder is the pulled-back bundle.**  If a bundled cobordism from `X` to
`X` is a cylinder, there are a diffeomorphism `ψ` of its manifold onto `Y × [0, 1]` that is the
identity on the two ends, and a continuous map `Ψ` of its bundle into the bundle of `X` that
carries the fibre over each point `w` bijectively onto the fibre over the first coordinate of
`ψ w`, and that inverts the bundle maps of the two ends. -/
theorem IsCylinder.exists_bijOn {c : BundledCobordism X X} (h : c.IsCylinder) :
    ∃ (ψ : c.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ X.Y × Icc (0 : ℝ) 1) (Ψ : c.P.E → X.P.E),
      Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ Continuous Ψ ∧
      (∀ w, BijOn Ψ (c.P.proj ⁻¹' {w}) (X.P.proj ⁻¹' {(ψ w).1})) ∧
      (∀ q, Ψ (c.Φ (Sum.inl q)) = q) ∧ ∀ q, Ψ (c.Φ (Sum.inr q)) = q := by
  obtain ⟨ψ, hψ, Ψ, hΨ, hproj, hsmul, hΦ⟩ := h
  refine ⟨ψ, Ψ, hψ, hΨ, fun w => ⟨fun p hp => ?_, fun p hp p' hp' hpp' => ?_, fun q hq => ?_⟩,
    fun q => hΦ (Sum.inl q), fun q => hΦ (Sum.inr q)⟩
  · rw [mem_preimage, mem_singleton_iff] at hp ⊢
    rw [hproj, hp]
  · rw [mem_preimage, mem_singleton_iff] at hp hp'
    obtain ⟨g, rfl⟩ := c.P.exists_smul_eq (hp.trans hp'.symm)
    rw [hsmul] at hpp'
    rw [X.P.eq_one_of_smul_eq hpp'.symm, op_one, one_smul]
  · rw [mem_preimage, mem_singleton_iff] at hq
    obtain ⟨p, rfl⟩ := c.P.surjective_proj w
    obtain ⟨g, hg⟩ := X.P.exists_smul_eq ((hproj p).trans hq.symm)
    exact ⟨op g • p, c.P.proj_smul _ _, (hsmul g p).trans hg⟩

/-- There is a cylinder in the category: an object with a bundled cobordism from it to itself
that is a cylinder. -/
theorem exists_isCylinder : ∃ (X : BundledThreeManifold) (c : BundledCobordism X X),
    c.IsCylinder :=
  ⟨torus, torusCylinder, torusCylinder_isCylinder⟩

/-! ### Composition -/

/-- **The cylinder is glued from two copies of itself**: `torusCylinder` satisfies
`BundledCobordism.IsGluing` with itself. -/
theorem torusCylinder_isGluing : torusCylinder.IsGluing torusCylinder torusCylinder :=
  TorusBundle.isGluing_cylinder

/-- **The cylinder followed by the flipped cylinder is the flipped cylinder.** -/
theorem torusCylinder_isGluing_torusFlip : torusCylinder.IsGluing torusFlip torusFlip :=
  TorusBundle.isGluing_cylinder_flipCylinder

/-- **Two cylinders do not glue to the flipped cylinder.** -/
theorem not_isGluing_torusFlip : ¬ torusCylinder.IsGluing torusCylinder torusFlip :=
  TorusBundle.not_isGluing_cylinder_cylinder_flipCylinder

/-- **The bundle of a composite is glued from the bundles of the pieces.**  If `c` is glued
from `c₁` and `c₂`, the bundles of `c₁` and `c₂` map into the bundle of `c` by continuous
injective maps that commute with the rotation group, cover the bundle of `c` together, and
whose images meet exactly in the image of the bundle of the common end. -/
theorem IsGluing.exists_injective {c₁ : BundledCobordism X₂ X₁} {c₂ : BundledCobordism X₁ X₀}
    {c : BundledCobordism X₂ X₀} (h : c₁.IsGluing c₂ c) :
    ∃ (J₁ : c₁.P.E → c.P.E) (J₂ : c₂.P.E → c.P.E), Continuous J₁ ∧ Continuous J₂ ∧
      Function.Injective J₁ ∧ Function.Injective J₂ ∧
      (∀ (g : SO3) p, J₁ (op g • p) = op g • J₁ p) ∧
      (∀ (g : SO3) p, J₂ (op g • p) = op g • J₂ p) ∧
      range J₁ ∪ range J₂ = univ ∧
      range J₁ ∩ range J₂ = range fun q : X₁.P.E => J₁ (c₁.Φ (Sum.inr q)) :=
  h.exists_maps

/-- There is a composite in the category: an object with three bundled cobordisms from it to
itself of which the third is glued from the first two. -/
theorem exists_isGluing : ∃ (X : BundledThreeManifold) (c₁ c₂ c : BundledCobordism X X),
    c₁.IsGluing c₂ c :=
  ⟨torus, torusCylinder, torusCylinder, torusCylinder, torusCylinder_isGluing⟩

end InstantonFloer.BundledSanity

/-!
# Tests for the category `w`

A submanifold of codimension two in the sense of `InstantonFloer.IsSmoothSubmanifold` may be empty
and may cross the boundary; a point, a plane, a curve with a corner, an open segment, an arc with
two interior end points and a plane inside the boundary are none. An object of `w` may have an
empty or disconnected curve and need not be non-integral; its curve has a tangent line at each
point; the torus with a coordinate circle is non-integral. Every object has the product cobordism,
which is its identity and is glued from two copies of itself. On the torus with a circle the product
annulus and the annulus with a closed torus added give different morphisms, and the second is no
identity and no composite of two products.
-/

namespace InstantonFloer.CurveCategorySanity

open Set Topology Filter
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

/-! ### Submanifolds of codimension two -/

/-- The empty set is a submanifold of codimension two. -/
theorem isSmoothSubmanifold_empty {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] : IsSmoothSubmanifold I (∅ : Set X) :=
  ⟨isClosed_empty, fun x hx => absurd hx (notMem_empty x)⟩

/-- The first axis of `ℝ³` is a submanifold of codimension two. -/
theorem isSmoothSubmanifold_axis :
    IsSmoothSubmanifold (𝓡 3) {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧ y 2 = 0} := by
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const), fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, IsManifold.chart_mem_maximalAtlas x, mem_univ x, fun y _ => ?_⟩⟩
  simp [Fin.forall_fin_succ]

/-- The half-plane `x₂ = x₃ = 0` of the half-space, which crosses the boundary, is a submanifold
of codimension two. -/
theorem isSmoothSubmanifold_halfPlane :
    IsSmoothSubmanifold (𝓡∂ (3 + 1))
      {y : EuclideanHalfSpace (3 + 1) | y.1 2 = 0 ∧ y.1 3 = 0} := by
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const), fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, IsManifold.chart_mem_maximalAtlas x, mem_univ x, fun y _ => ?_⟩⟩
  change _ ↔ ∀ i : Fin (3 + 1), 3 + 1 ≤ i.val + 2 → y.1 i = 0
  simp [Fin.forall_fin_succ]

/-- A coordinate plane of `ℝ³` is a submanifold of codimension one. -/
theorem isSmoothSubmanifold_plane_one :
    IsSmoothSubmanifold (𝓡 3) {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} 1 := by
  refine ⟨isClosed_eq (by fun_prop) continuous_const, fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, IsManifold.chart_mem_maximalAtlas x, mem_univ x, fun y _ => ?_⟩⟩
  simp [Fin.forall_fin_succ]

/-- The origin of `ℝ³` is a submanifold of codimension three, and not of codimension two
(`not_isSmoothSubmanifold_singleton`). -/
theorem isSmoothSubmanifold_singleton_three :
    IsSmoothSubmanifold (𝓡 3) ({0} : Set (EuclideanSpace ℝ (Fin 3))) 3 := by
  refine ⟨isClosed_singleton, fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, IsManifold.chart_mem_maximalAtlas x, mem_univ x, fun z _ => ?_⟩⟩
  refine ⟨fun hz i _ => by simp [mem_singleton_iff.1 hz], fun hz => ?_⟩
  refine mem_singleton_iff.2 ?_
  ext i
  simpa using hz i (by omega)

/-- The whole space is a submanifold of codimension zero, and is not one of codimension two. -/
theorem isSmoothSubmanifold_univ_zero :
    IsSmoothSubmanifold (𝓡 3) (univ : Set (EuclideanSpace ℝ (Fin 3))) 0 := by
  refine ⟨isClosed_univ, fun x _ =>
    ⟨OpenPartialHomeomorph.refl _, IsManifold.chart_mem_maximalAtlas x, mem_univ x, fun y _ => ?_⟩⟩
  exact ⟨fun _ i hi => absurd hi (by omega), fun _ => mem_univ y⟩

/-- Around a point of a submanifold of codimension two of `ℝ³` a curve with nonzero velocity
runs inside it, namely the coordinate line of an adapted chart. -/
theorem exists_velocity {L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSmoothSubmanifold (𝓡 3) L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)), γ 0 = x ∧ v ≠ 0 ∧
      HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ L := by
  obtain ⟨φ, hφ, hxφ, hφL⟩ := h.2 x hx
  have hfwd : ContDiffOn ℝ ∞ φ φ.source :=
    (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  have hbwd : ContDiffOn ℝ ∞ φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn
  set p := φ x with hp
  have hpt : p ∈ φ.target := φ.map_source hxφ
  have hinv : φ.symm p = x := φ.left_inv hxφ
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => p + t • e with hℓ
  have hℓ0 : ℓ 0 = p := by simp [hℓ]
  have hℓd : HasDerivAt ℓ e 0 := by
    simpa [hℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hds : HasFDerivAt φ.symm (fderiv ℝ φ.symm p) p :=
    (((hbwd p hpt).contDiffAt (φ.open_target.mem_nhds hpt)).differentiableAt
      (by simp)).hasFDerivAt
  have hγd : HasDerivAt (φ.symm ∘ ℓ) (fderiv ℝ φ.symm p e) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hℓd
    rwa [hℓ0]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ φ.target :=
    hℓd.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact φ.open_target.mem_nhds hpt)
  have hγ0 : (φ.symm ∘ ℓ) 0 = x := by
    simp only [Function.comp_apply, hℓ0, hinv]
  refine ⟨φ.symm ∘ ℓ, fderiv ℝ φ.symm p e, hγ0, fun hv => ?_, hγd, ?_⟩
  · have hdf : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (((hfwd x hxφ).contDiffAt (φ.open_source.mem_nhds hxφ)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : HasDerivAt (φ ∘ φ.symm ∘ ℓ) (fderiv ℝ φ x (fderiv ℝ φ.symm p e)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hγd
      rwa [hγ0]
    have h2 : φ ∘ φ.symm ∘ ℓ =ᶠ[𝓝 0] ℓ := hev.mono fun t ht => φ.right_inv ht
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique hℓd
    rw [hv, map_zero] at h3
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h3
    simp [he] at h4
  · refine hev.mono fun t ht => ?_
    refine (hφL _ (φ.map_target ht)).2 fun i hi => ?_
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have h5 := (hφL x hxφ).1 hx i hi
    change (φ (φ.symm (ℓ t))) i = 0
    rw [φ.right_inv ht]
    change p i = 0 at h5
    simp [hℓ, he, h5, hi0]

/-- A single point of `ℝ³` is not a submanifold of codimension two: it has no tangent line. -/
theorem not_isSmoothSubmanifold_singleton (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSmoothSubmanifold (𝓡 3) ({x} : Set (EuclideanSpace ℝ (Fin 3))) := fun h => by
  obtain ⟨γ, v, -, hv, hd, hL⟩ := exists_velocity h (mem_singleton x)
  refine hv (hd.unique ?_)
  exact (hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hL.mono fun t ht => ht)

/-- The graph of the absolute value in a coordinate plane is not a smooth submanifold, although
it is topologically a line: it has a corner at the origin. -/
theorem not_isSmoothSubmanifold_corner :
    ¬ IsSmoothSubmanifold (𝓡 3) {y : EuclideanSpace ℝ (Fin 3) | y 1 = |y 0| ∧ y 2 = 0} :=
    fun h => by
  obtain ⟨γ, v, h0, hv, hd, hL⟩ := exists_velocity h (x := 0) (by simp)
  have hi : ∀ i : Fin 3, HasDerivAt (fun t => γ t i) (v i) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h1 : HasDerivAt (fun t => |γ t 0|) (v 1) 0 :=
    (hi 1).congr_of_eventuallyEq (hL.mono fun t ht => ht.1.symm)
  have h1z : v 1 = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t => by simp [h0]) h1
  have h2z : v 2 = 0 :=
    ((hi 2).congr_of_eventuallyEq (hL.mono fun t ht => ht.2.symm)).unique (hasDerivAt_const _ _)
  have h0z : v 0 = 0 := by
    refine (hi 0).unique ?_
    rw [hasDerivAt_iff_isLittleO] at h1 ⊢
    have h3 := h1
    simp only [h1z, smul_zero, sub_zero, h0, PiLp.zero_apply, abs_zero] at h3 ⊢
    exact h3.of_norm_left.congr_left (fun t => rfl) |>.trans_isBigO (Asymptotics.isBigO_refl _ _)
  exact hv (by ext i; fin_cases i <;> simpa)

/-- A coordinate plane of `ℝ³` is not a submanifold of codimension two: an adapted chart would
carry two independent directions of the plane into one line. -/
theorem not_isSmoothSubmanifold_plane :
    ¬ IsSmoothSubmanifold (𝓡 3) {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0} := fun h => by
  obtain ⟨φ, hφ, hxφ, hφL⟩ := h.2 0 (by simp)
  have hd : DifferentiableAt ℝ φ 0 :=
    (((contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn 0 hxφ).contDiffAt
      (φ.open_source.mem_nhds hxφ)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ φ.symm (φ 0) :=
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn _ (φ.map_source hxφ)).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hxφ))).differentiableAt (by simp)
  set A := fderiv ℝ φ 0 with hA
  have hAinj : Function.Injective A := by
    have h1 : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ 0)).comp A) 0 :=
      hs.hasFDerivAt.comp 0 hd.hasFDerivAt
    have h2 := (h1.congr_of_eventuallyEq
      (Eventually.mono (φ.open_source.mem_nhds hxφ) fun y hy => (φ.left_inv hy).symm)).unique
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))
    exact Function.LeftInverse.injective
      (g := fderiv ℝ φ.symm (φ 0)) fun w => DFunLike.congr_fun h2 w
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 → A w 1 = 0 ∧ A w 2 = 0 := by
    intro w hw
    have hc : HasDerivAt (fun t : ℝ => φ (t • w)) (A w) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h3
      simpa using hd.hasFDerivAt
    have hev : ∀ᶠ t : ℝ in 𝓝 0, t • w ∈ φ.source :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (by simpa using hxφ))
    have hi : ∀ i : Fin 3, 3 ≤ i.val + 2 → A w i = 0 := fun i hi =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        0 hc).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (hev.mono fun t ht => (hφL _ ht).1 (by simp [hw]) i hi))
    exact ⟨hi 1 (by simp), hi 2 (by simp)⟩
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  obtain ⟨a1, a2⟩ := key e0 (by simp [e0])
  obtain ⟨b1, b2⟩ := key e1 (by simp [e1])
  have h4 : A (A e1 0 • e0) = A (A e0 0 • e1) := by
    ext i
    fin_cases i <;> simp [a1, a2, b1, b2, mul_comm]
  have h5 := hAinj h4
  have h6 : A e1 0 = 0 := by
    simpa [e0, e1] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h5
  have h7 : A e1 = A 0 := by
    rw [map_zero]
    ext i
    fin_cases i <;> simp [h6, b1, b2]
  have h8 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) (hAinj h7)
  simp [e1] at h8

/-- An open segment of a line is not a submanifold in this sense: it is not closed. -/
theorem not_isSmoothSubmanifold_segment :
    ¬ IsSmoothSubmanifold (𝓡 3)
      {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧ y 2 = 0 ∧ 0 < y 0} := fun h => by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧ y 2 = 0 ∧ 0 < y 0} :=
    h.1.mem_of_tendsto (f := fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (b := 𝓝[>] (0 : ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.smul continuous_const).tendsto' 0 0
        (by simp)))
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  exact lt_irrefl _ h0.2.2

/-- An arc with two end points in the interior of the manifold is not a submanifold. -/
theorem not_isSmoothSubmanifold_arc : ¬ IsSmoothSubmanifold (𝓡 3) TorusWink.arc := fun h => by
  obtain ⟨φ, -, hx, hφ⟩ :=
    h.2 _ (TorusWink.proj_pt_mem_arc (s := 0) ⟨le_rfl, by norm_num⟩)
  refine TorusWink.not_exists_chart_arc_end ⟨φ, hx, fun y hy => (hφ y hy).trans ?_⟩
  simp [Fin.forall_fin_succ]

/-- A submanifold of a four-manifold with boundary has points off the boundary near each of its
points: it crosses the boundary and does not lie along it. -/
theorem subset_closure_diff_boundary {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] [IsManifold (𝓡∂ (3 + 1)) ∞ W] {L : Set W}
    (hL : IsSmoothSubmanifold (𝓡∂ (3 + 1)) L) :
    L ⊆ closure (L \ (𝓡∂ (3 + 1)).boundary W) := by
  intro x hx
  obtain ⟨φ, hφ, hxφ, hφS⟩ := hL.2 x hx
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
  · have h1 := (hφS x hxφ).1 hx i hi
    have h2 : i ≠ 0 := by rintro rfl; simp at hi
    rw [hy]
    change (φ x).1 i + |ε| * (EuclideanSpace.single (0 : Fin (3 + 1)) (1 : ℝ)) i = 0
    change (φ x).1 i = 0 at h1
    simp [h1, h2]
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

/-- A two-plane inside the boundary of the half-space is not a submanifold in this sense. -/
theorem not_isSmoothSubmanifold_boundaryPlane :
    ¬ IsSmoothSubmanifold (𝓡∂ (3 + 1))
      {y : EuclideanHalfSpace (3 + 1) | y.1 0 = 0 ∧ y.1 3 = 0} := fun h => by
  have h0 := subset_closure_diff_boundary h
    (show (⟨0, le_rfl⟩ : EuclideanHalfSpace (3 + 1)) ∈ _ from ⟨rfl, rfl⟩)
  rw [sdiff_eq_empty.2 (fun y hy => ?_), closure_empty] at h0
  · exact h0
  · change (𝓡∂ (3 + 1)).IsBoundaryPoint y
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = y.1 0
    exact hy.1.symm

/-! ### Objects of `w` -/

/-- The flat three-torus with a subset that is a submanifold of codimension two. -/
noncomputable def torusPair (K : Set (FlatTorus 3)) (h : IsSmoothSubmanifold (𝓡 3) K) :
    ThreeManifoldWithCurve :=
  { TorusAxis.manifold with curve := K, isSmoothSubmanifold := h }

/-- The torus with the coordinate circle through the origin in the first direction. -/
noncomputable def torusCircle : ThreeManifoldWithCurve :=
  torusPair _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)

/-- The torus with the empty curve, an object of `w`. -/
noncomputable def torusNoCurve : ThreeManifoldWithCurve :=
  torusPair ∅ (isSmoothSubmanifold_empty _)

/-- The torus with two parallel circles, an object of `w` with a curve that is not connected. -/
noncomputable def torusTwoCircles : ThreeManifoldWithCurve :=
  torusPair _ TorusWink.isSmoothSubmanifold_link

/-- The underlying manifold and the curve of `torusCircle`. -/
theorem torusCircle_spec :
    torusCircle.toOrientedThreeManifold = TorusAxis.manifold ∧
      torusCircle.curve = range (TorusAxis.circle 0 0) :=
  ⟨rfl, rfl⟩

/-- An object of `w` may have an empty curve. -/
theorem exists_curve_eq_empty : ∃ X : ThreeManifoldWithCurve, X.curve = ∅ :=
  ⟨torusNoCurve, rfl⟩

/-- The curve of an object is compact. -/
theorem isCompact_curve (X : ThreeManifoldWithCurve) : IsCompact X.curve :=
  X.isSmoothSubmanifold.1.isCompact

/-- The curve of an object is nowhere dense: it is a curve and not a region. -/
theorem interior_curve (X : ThreeManifoldWithCurve) : interior X.curve = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨φ, -, hxφ, hφ⟩ := X.isSmoothSubmanifold.2 x (interior_subset hx)
  have hU : IsOpen (φ '' (φ.source ∩ interior X.curve)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε => φ x + ε • EuclideanSpace.single 2 1
  have hg : Continuous g := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hg).mem_nhds
    (show (0 : ℝ) ∈ g ⁻¹' _ from ⟨x, ⟨hxφ, hx⟩, by simp [g]⟩))
  obtain ⟨y, ⟨hy, hyC⟩, hgy⟩ := hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  have h2 := (hφ y hy).1 (interior_subset hyC) 2 (by simp)
  have h3 := (hφ x hxφ).1 (interior_subset hx) 2 (by simp)
  change φ y 2 = 0 at h2
  change φ x 2 = 0 at h3
  rw [hgy] at h2
  simp [g, h3] at h2
  linarith

/-- The whole manifold is not the curve of an object of `w`. -/
theorem curve_ne_univ (X : ThreeManifoldWithCurve) : X.curve ≠ univ := fun h => by
  have h0 := interior_curve X
  rw [h, interior_univ] at h0
  exact univ_nonempty.ne_empty h0

/-- **The tangent line.**  The velocities at a point of `ω` of the curves in `ω` form a line, as at
a point of a 1-manifold and neither of a surface nor of a finite set. -/
theorem exists_tangentLine (X : ThreeManifoldWithCurve) {y : X.Y} (hy : y ∈ X.curve) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      (∃ γ : ℝ → X.Y, γ 0 = y ∧ MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ X.curve) ∧
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = w) ↔
        ∃ c : ℝ, w = c • v := by
  obtain ⟨φ, hφ, hyφ, hφL⟩ := X.isSmoothSubmanifold.2 y hy
  have hpt : φ y ∈ φ.target := φ.map_source hyφ
  have hinv : φ.symm (φ y) = y := φ.left_inv hyφ
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (φ y) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hpt)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (𝓡 3) (𝓡 3) φ y :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hyφ)).mdifferentiableAt (by simp)
  have hL : ∀ z ∈ φ.source, z ∈ X.curve ↔ φ z 1 = 0 ∧ φ z 2 = 0 := fun z hz => by
    rw [hφL z hz]
    simp [Fin.forall_fin_succ]
  set e : TangentSpace (𝓡 3) (φ y) := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) with he
  refine ⟨mfderiv (𝓡 3) (𝓡 3) φ.symm (φ y) e, fun h0 => ?_, fun w => ⟨?_, ?_⟩⟩
  · have h1 := mfderiv_comp_apply (φ y) (g := φ) (f := φ.symm) (hinv.symm ▸ hd') hd e
    have h2 : mfderiv (𝓡 3) (𝓡 3) (φ ∘ φ.symm) (φ y) = mfderiv (𝓡 3) (𝓡 3) id (φ y) :=
      Filter.EventuallyEq.mfderiv_eq
        (mem_of_superset (φ.open_target.mem_nhds hpt) fun z hz => φ.right_inv hz)
    have h3 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = 0 :=
      ((congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T e)
        (h2.trans mfderiv_id)).symm.trans h1).trans ((congrArg _ h0).trans (map_zero _))
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h3
    simp at h4
  · rintro ⟨γ, hγ0, hγ, hev, rfl⟩
    have hs : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ φ.source :=
      hγ.continuousAt.eventually (by rw [hγ0]; exact φ.open_source.mem_nhds hyφ)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ γ) 0 :=
      MDifferentiableAt.comp 0 (by rwa [hγ0]) hγ
    have hgd : HasDerivAt (φ ∘ γ) (deriv (φ ∘ γ) 0) 0 := hg.differentiableAt.hasDerivAt
    have hz : ∀ i : Fin 3, i ≠ 0 → deriv (φ ∘ γ) 0 i = 0 := fun i hi => by
      have h1 : HasDerivAt (fun t => φ (γ t) i) (deriv (φ ∘ γ) 0 i) 0 :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hgd
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hs, hev] with t ht ht'
      obtain ⟨a, b⟩ := (hL _ ht).1 ht'
      fin_cases i
      exacts [absurd rfl hi, a, b]
    have h5 : γ =ᶠ[𝓝 0] φ.symm ∘ φ ∘ γ := hs.mono fun t ht => (φ.left_inv ht).symm
    subst hγ0
    have h6 := mfderiv_comp_apply (0 : ℝ) (g := φ.symm) (f := φ ∘ γ) hd hg (1 : ℝ)
    have h7 : deriv (φ ∘ γ) 0 =
        deriv (φ ∘ γ) 0 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      ext i
      by_cases hi : i = 0
      · simp [hi]
      · simp [hz i hi, hi]
    replace h7 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ γ) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        deriv (φ ∘ γ) 0 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_eq_fderiv]
      exact Eq.trans (fderiv_apply_one_eq_deriv (f := φ ∘ γ) (x := 0)) h7
    refine ⟨deriv (φ ∘ γ) 0 0, ?_⟩
    refine (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h5.mfderiv_eq).trans ?_
    refine h6.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm (φ (γ 0))) h7).trans ?_)
    exact map_smul (mfderiv (𝓡 3) (𝓡 3) φ.symm (φ (γ 0))) _ _
  · rintro ⟨c, rfl⟩
    set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
      φ y + t • c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
    have hℓ0 : ℓ 0 = φ y := by simp [ℓ]
    have hℓ : HasDerivAt ℓ (c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))).const_add (φ y)
    have hℓd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) ℓ 0 := hℓ.differentiableAt.mdifferentiableAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ φ.target :=
      hℓ.continuousAt.eventually (by rw [hℓ0]; exact φ.open_target.mem_nhds hpt)
    have hd₀ : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (ℓ 0) := by rwa [hℓ0]
    refine ⟨φ.symm ∘ ℓ, by rw [Function.comp_apply, hℓ0, hinv], hd₀.comp 0 hℓd,
      hev.mono fun t ht => (hL _ (φ.map_target ht)).2 ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := (hL y hyφ).1 hy
      rw [φ.right_inv ht]
      simp [ℓ, h1, h2]
    · have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ℓ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
          c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        rw [mfderiv_eq_fderiv]
        exact Eq.trans (fderiv_apply_one_eq_deriv (f := ℓ) (x := 0)) hℓ.deriv
      refine (mfderiv_comp_apply (0 : ℝ) (g := φ.symm) (f := ℓ) hd₀ hℓd (1 : ℝ)).trans
        ((congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm (ℓ 0)) h1).trans ?_)
      refine (congrArg (fun z => (mfderiv (𝓡 3) (𝓡 3) φ.symm z :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (c • EuclideanSpace.single 0 1)) hℓ0).trans ?_
      exact map_smul (mfderiv (𝓡 3) (𝓡 3) φ.symm (φ y)) c e

/-- The torus with a coordinate circle is non-integral: a coordinate two-torus meets the circle
once. -/
theorem isNonIntegral_torusCircle : torusCircle.IsNonIntegral := by
  obtain ⟨F, hF, hc⟩ := TorusSlice.isTransverseSurface_circle
  exact ⟨_, F, hF, hc.symm ▸ odd_one⟩

/-- A pair with empty curve is not non-integral, and is still an object of `w`: being
non-integral is no part of being an object. -/
theorem not_isNonIntegral_of_curve_eq_empty (X : ThreeManifoldWithCurve) (h : X.curve = ∅) :
    ¬ X.IsNonIntegral := by
  rintro ⟨S, F, ⟨-, -, -, c, -, -, hc⟩, hodd⟩
  rw [h, preimage_empty] at hc
  have hF : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have : (x, (0 : ℝ)) ∈ ((F : Set S) ×ˢ univ) := ⟨hx, mem_univ _⟩
    rw [← hc] at this
    exact this
  simp [hF] at hodd

/-! ### Cobordisms of pairs -/

/-- The product cobordism of pairs on the torus with a curve. -/
noncomputable def product (K : Set (FlatTorus 3)) (h : IsSmoothSubmanifold (𝓡 3) K) :
    CurveCobordism (torusPair K h) (torusPair K h) where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver K
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_cylinderOver h
  preimage_incl := TorusAxis.preimage_incl_cylinderOver K

/-- A cobordism of pairs from the torus with a circle to itself whose surface has two pieces:
the product annulus and a closed two-torus in the interior of the cylinder. -/
noncomputable def split : CurveCobordism torusCircle torusCircle where
  toOrientedCobordism := TorusAxis.cylinder
  surface := TorusAxis.cylinderOver (range (TorusAxis.circle 0 0)) ∪ TorusAxis.sideTorus
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_union_sideTorus
  preimage_incl := TorusAxis.preimage_incl_union_sideTorus

variable {X₂ X₁ X₀ : ThreeManifoldWithCurve}

/-- A point of the incoming end lies on the surface exactly when it lies on the incoming
curve. -/
theorem incl_inl_mem_surface_iff (c : CurveCobordism X₁ X₀) (y : X₁.Y) :
    c.incl (Sum.inl y) ∈ c.surface ↔ y ∈ X₁.curve := by
  rw [← mem_preimage, c.preimage_incl]
  simp

/-- A point of the outgoing end lies on the surface exactly when it lies on the outgoing
curve. -/
theorem incl_inr_mem_surface_iff (c : CurveCobordism X₁ X₀) (y : X₀.Y) :
    c.incl (Sum.inr y) ∈ c.surface ↔ y ∈ X₀.curve := by
  rw [← mem_preimage, c.preimage_incl]
  simp

/-- The surface meets the boundary exactly in the two curves. -/
theorem surface_inter_boundary (c : CurveCobordism X₁ X₀) :
    c.surface ∩ (𝓡∂ (3 + 1)).boundary c.W =
      c.incl '' (Sum.inl '' X₁.curve ∪ Sum.inr '' X₀.curve) := by
  rw [← c.range_incl, ← c.preimage_incl, image_preimage_eq_inter_range]

/-- The surface is compact. -/
theorem isCompact_surface (c : CurveCobordism X₁ X₀) : IsCompact c.surface :=
  c.isSmoothSubmanifold.1.isCompact

/-- The surface is nowhere dense: it is a surface and not a region of the four-manifold. -/
theorem interior_surface (c : CurveCobordism X₁ X₀) : interior c.surface = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨φ, -, hxφ, hφ⟩ := c.isSmoothSubmanifold.2 x (interior_subset hx)
  have hU : IsOpen (φ '' (φ.source ∩ interior c.surface)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  let g : ℝ → EuclideanHalfSpace (3 + 1) := fun ε =>
    ⟨(φ x).1 + ε • EuclideanSpace.single 2 1, by simpa using (φ x).2⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = φ x := Subtype.ext (by simp [g])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hg).mem_nhds
    (show (0 : ℝ) ∈ g ⁻¹' _ from ⟨x, ⟨hxφ, hx⟩, hg0.symm⟩))
  obtain ⟨y, ⟨hy, hyC⟩, hgy⟩ := hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  have h2 := (hφ y hy).1 (interior_subset hyC) 2 (by simp)
  have h3 := (hφ x hxφ).1 (interior_subset hx) 2 (by simp)
  change (φ y).1 2 = 0 at h2
  change (φ x).1 2 = 0 at h3
  rw [hgy] at h2
  simp [g, h3] at h2
  linarith

/-- The surface is properly embedded: no piece of it lies along the boundary. -/
theorem surface_subset_closure_diff_boundary (c : CurveCobordism X₁ X₀) :
    c.surface ⊆ closure (c.surface \ (𝓡∂ (3 + 1)).boundary c.W) :=
  subset_closure_diff_boundary c.isSmoothSubmanifold

/-- A cobordism of pairs leaving a nonempty curve has a nonempty surface. -/
theorem surface_nonempty (c : CurveCobordism X₁ X₀) (h : X₁.curve.Nonempty) :
    c.surface.Nonempty :=
  h.elim fun _ hy => ⟨_, (incl_inl_mem_surface_iff c _).2 hy⟩

/-- The empty surface does not connect a nonempty curve to anything. -/
theorem surface_ne_empty_of_torusCircle (c : CurveCobordism torusCircle X₀) : c.surface ≠ ∅ :=
  (surface_nonempty c ⟨_, TorusAxis.proj_mem_range_circle 0 0⟩).ne_empty

/-- The surface of `split` is not connected, so cobordisms of pairs are not only cylinders. -/
theorem not_isPreconnected_split : ¬ IsPreconnected split.surface :=
  TorusAxis.not_isPreconnected_union_sideTorus

/-! ### Morphisms -/

/-- The relation between cobordisms of pairs that defines morphisms is an equivalence
relation. -/
theorem equivalence_equiv :
    Equivalence fun c c' : CurveCobordism X₁ X₀ => c.Equiv c' := by
  refine ⟨fun c => ⟨.refl _, ?_⟩, ?_, ?_⟩
  · exact image_id _
  · rintro c c' ⟨ψ, h⟩
    refine ⟨ψ.symm, ?_⟩
    rw [← h]
    exact ψ.toDiffeomorph.toEquiv.symm_image_image _
  · rintro c c' c'' ⟨ψ, h⟩ ⟨ψ', h'⟩
    refine ⟨ψ.trans ψ', ?_⟩
    rw [← h', ← h, image_image]
    rfl

/-- Two cobordisms of pairs give the same morphism exactly when a boundary-compatible
orientation-preserving diffeomorphism matches the surfaces. -/
theorem mk_eq_mk_iff (c c' : CurveCobordism X₁ X₀) :
    (Quot.mk _ c : CurveCobordismClass X₁ X₀) = Quot.mk _ c' ↔
      ∃ ψ : c.toOrientedCobordism.Iso c'.toOrientedCobordism,
        ψ.toDiffeomorph '' c.surface = c'.surface :=
  ⟨fun h => equivalence_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Equivalent cobordisms of pairs have surfaces that are connected together. -/
theorem isPreconnected_of_mk_eq {c c' : CurveCobordism X₁ X₀}
    (h : (Quot.mk _ c : CurveCobordismClass X₁ X₀) = Quot.mk _ c')
    (hc : IsPreconnected c.surface) : IsPreconnected c'.surface := by
  obtain ⟨ψ, hψ⟩ := (mk_eq_mk_iff c c').1 h
  rw [← hψ]
  exact hc.image _ ψ.toDiffeomorph.continuous.continuousOn

/-- The product surface and the surface with two pieces give different morphisms of `w` from the
torus with a circle to itself, although the four-manifold is the same. -/
theorem mk_product_ne_mk_split :
    (Quot.mk _ (product _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)) :
      CurveCobordismClass torusCircle torusCircle) ≠ Quot.mk _ split := fun h =>
  not_isPreconnected_split
    (isPreconnected_of_mk_eq h (TorusAxis.isConnected_cylinderOver 0).isPreconnected)

/-- Every morphism of `w` is the class of a cobordism of pairs. -/
theorem exists_mk_eq (f : CurveCobordismClass X₁ X₀) :
    ∃ c : CurveCobordism X₁ X₀, Quot.mk _ c = f :=
  Quot.exists_rep f

/-- Some object of `w` has two different endomorphisms. -/
theorem exists_morphism_ne :
    ∃ (X : ThreeManifoldWithCurve) (f g : CurveCobordismClass X X), f ≠ g :=
  ⟨_, _, _, mk_product_ne_mk_split⟩

/-! ### Composition and identities -/

/-- The product cobordism of pairs is glued from two copies of itself. -/
theorem isGluing_product (K : Set (FlatTorus 3)) (h : IsSmoothSubmanifold (𝓡 3) K) :
    (product K h).IsGluing (product K h) (product K h) :=
  ⟨_, _, TorusAxis.isGluing_cylinder, TorusAxis.preimage_lowerHalf_cylinderOver K,
    TorusAxis.preimage_upperHalf_cylinderOver K⟩

/-- In a composite the surface is the union of the images of the two surfaces. -/
theorem exists_union_eq {c₁ : CurveCobordism X₂ X₁} {c₂ : CurveCobordism X₁ X₀}
    {c : CurveCobordism X₂ X₀} (h : c₁.IsGluing c₂ c) :
    ∃ (j₁ : c₁.W → c.W) (j₂ : c₂.W → c.W),
      c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
      c.surface = j₁ '' c₁.surface ∪ j₂ '' c₂.surface := by
  obtain ⟨j₁, j₂, hg, h₁, h₂⟩ := h
  refine ⟨j₁, j₂, hg, ?_⟩
  have hu : range j₁ ∪ range j₂ = univ := hg.2.2.2.2.2.2.2.2.1
  rw [← h₁, ← h₂, image_preimage_eq_inter_range, image_preimage_eq_inter_range,
    ← inter_union_distrib_left, hu, inter_univ]

/-- Gluing two connected surfaces that meet on the common curve gives a connected surface. -/
theorem isPreconnected_of_isGluing {c₁ : CurveCobordism X₂ X₁} {c₂ : CurveCobordism X₁ X₀}
    {c : CurveCobordism X₂ X₀} (h : c₁.IsGluing c₂ c) (hne : X₁.curve.Nonempty)
    (h₁ : IsPreconnected c₁.surface) (h₂ : IsPreconnected c₂.surface) :
    IsPreconnected c.surface := by
  obtain ⟨j₁, j₂, hg, hu⟩ := exists_union_eq h
  obtain ⟨y, hy⟩ := hne
  have he : j₁ (c₁.incl (.inr y)) = j₂ (c₂.incl (.inl y)) := hg.2.2.2.2.2.2.2.2.2.2.1 y
  rw [hu]
  exact (h₁.image _ hg.1.continuous.continuousOn).union (j₁ (c₁.incl (.inr y)))
    (mem_image_of_mem _ ((incl_inr_mem_surface_iff c₁ y).2 hy))
    (he ▸ mem_image_of_mem _ ((incl_inl_mem_surface_iff c₂ y).2 hy))
    (h₂.image _ hg.2.2.2.2.1.continuous.continuousOn)

/-- The surface with two pieces is not the composite of two product cobordisms. -/
theorem not_isGluing_split :
    ¬ CurveCobordism.IsGluing (product _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0))
      (product _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)) split := fun h =>
  not_isPreconnected_split (isPreconnected_of_isGluing (X₂ := torusCircle) (X₁ := torusCircle)
    (X₀ := torusCircle) h ⟨_, TorusAxis.proj_mem_range_circle 0 0⟩
    (TorusAxis.isConnected_cylinderOver 0).isPreconnected
    (TorusAxis.isConnected_cylinderOver 0).isPreconnected)

/-- A composite whose first part has the surface with two pieces is not the product: the
closed two-torus stays a separate piece of the composite surface. -/
theorem not_isGluing_product :
    ¬ split.IsGluing (product _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0))
      (product _ (TorusAxis.isSmoothSubmanifold_range_circle_zero 0)) := fun h => by
  obtain ⟨j₁, j₂, hg, hu⟩ := exists_union_eq h
  set A := TorusAxis.cylinderOver (range (TorusAxis.circle 0 0)) with hA
  change A = j₁ '' (A ∪ TorusAxis.sideTorus) ∪ j₂ '' A at hu
  replace hu : A = j₁ '' A ∪ j₁ '' TorusAxis.sideTorus ∪ j₂ '' A :=
    hu.trans (congrArg (fun S => S ∪ j₂ '' A) (image_union j₁ A TorusAxis.sideTorus))
  have hAc : IsClosed A := TorusAxis.isClosed_cylinderOver_circle
  have hcov : A ⊆ (j₁ '' A ∪ j₂ '' A) ∪ j₁ '' TorusAxis.sideTorus := by
    intro z hz
    rcases hu.subset hz with (hz' | hz') | hz'
    exacts [Or.inl (Or.inl hz'), Or.inr hz', Or.inl (Or.inr hz')]
  obtain ⟨q, hq⟩ := TorusAxis.sideTorus_nonempty
  obtain ⟨p, hp⟩ := (TorusAxis.isConnected_cylinderOver 0).nonempty
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1
    (TorusAxis.isConnected_cylinderOver 0).isPreconnected _ _
    ((hg.1.isClosedMap _ hAc).union (hg.2.2.2.2.1.isClosedMap _ hAc))
    (hg.1.isClosedMap _ TorusAxis.isClosed_sideTorus) hcov
    ⟨j₁ p, hu.superset (Or.inl (Or.inl (mem_image_of_mem _ hp))),
      Or.inl (mem_image_of_mem _ hp)⟩
    ⟨j₁ q, hu.superset (Or.inl (Or.inr (mem_image_of_mem _ hq))), mem_image_of_mem _ hq⟩
  obtain ⟨x, hx, rfl⟩ := hz2
  rcases hz1 with ⟨x', hx', he⟩ | ⟨x', -, he⟩
  · exact disjoint_left.1 TorusAxis.disjoint_cylinderOver_sideTorus
      (hg.1.injective he ▸ hx') hx
  · have hm : j₁ x ∈ range j₁ ∩ range j₂ := ⟨mem_range_self x, x', he⟩
    obtain ⟨y, hy⟩ := hg.2.2.2.2.2.2.2.2.2.1.subset hm
    have hside : TorusAxis.cylinder.incl (.inr y) ∈ TorusAxis.sideTorus := hg.1.injective hy ▸ hx
    exact eq_empty_iff_forall_notMem.1 TorusAxis.preimage_incl_sideTorus _ hside

/-- The product cobordism of pairs is an identity of `w`. -/
theorem isCylinder_product (K : Set (FlatTorus 3)) (h : IsSmoothSubmanifold (𝓡 3) K) :
    (product K h).IsCylinder :=
  ⟨_, TorusAxis.isCylinder_cylinder, TorusAxis.image_cylinderOver K⟩

/-- The 3-manifold of an object of `w`, as a closed oriented manifold. -/
noncomputable abbrev closedManifold (X : ThreeManifoldWithCurve) :
    BordismB.ClosedOrientedManifold 3 where
  carrier := X.Y
  orientation := X.tangentOrientation

/-- **Example.**  Every object `(Y, ω)` of `w` has the product cobordism `[0, 1] × (Y, ω)`. -/
noncomputable def cylinder (X : ThreeManifoldWithCurve) : CurveCobordism X X where
  toOrientedCobordism := orientedCylinder (closedManifold X) X.orientation
  surface := OrientedCylinder.cylinderOver X.curve
  isSmoothSubmanifold :=
    OrientedCylinder.isSmoothSubmanifold_cylinderOver (by norm_num) X.isSmoothSubmanifold
  preimage_incl := preimage_incl_cylinderOver (closedManifold X) X.curve

/-- **Identities.**  The product cobordism of any object is an identity of `w`. -/
theorem isCylinder_cylinder (X : ThreeManifoldWithCurve) : (cylinder X).IsCylinder :=
  ⟨_, isCylinder_orientedCylinder (closedManifold X) X.orientation,
    image_cylinderOver (closedManifold X) X.curve⟩

/-- **Composition of identities.**  The product cobordism of any object is glued from two copies
of itself, along its halves. -/
theorem isGluing_cylinder (X : ThreeManifoldWithCurve) :
    (cylinder X).IsGluing (cylinder X) (cylinder X) :=
  ⟨_, _, orientedCylinder_isGluing (closedManifold X) X.orientation, rfl, rfl⟩

/-- Every object on the flat torus has an identity. -/
theorem exists_isCylinder_torusCircle :
    ∃ c : CurveCobordism torusCircle torusCircle, c.IsCylinder :=
  ⟨_, isCylinder_product _ _⟩

/-- The surface of an identity is homeomorphic to the curve times the segment. -/
theorem exists_homeomorph_of_isCylinder {X : ThreeManifoldWithCurve} {c : CurveCobordism X X}
    (h : c.IsCylinder) : Nonempty (c.surface ≃ₜ ↥(X.curve ×ˢ (univ : Set (Icc (0 : ℝ) 1)))) := by
  obtain ⟨ψ, -, hψ⟩ := h
  exact ⟨(ψ.toHomeomorph.image c.surface).trans (Homeomorph.setCongr hψ)⟩

/-- The surface with two pieces is not an identity. -/
theorem not_isCylinder_split : ¬ split.IsCylinder := fun h => by
  obtain ⟨ψ, -, hψ⟩ := h
  have hs : split.surface = ψ.symm '' (torusCircle.curve ×ˢ univ) := by
    rw [← hψ]
    exact (ψ.toEquiv.symm_image_image _).symm
  refine not_isPreconnected_split ?_
  rw [hs]
  refine IsPreconnected.image ?_ _ ψ.symm.continuous.continuousOn
  exact (TorusAxis.isPreconnected_range_circle 0 0).prod isPreconnected_univ

/-- Some cobordism of pairs from an object with a nonempty curve to itself is an identity and is
glued from two copies of itself. -/
theorem exists_isCylinder_isGluing :
    ∃ (X : ThreeManifoldWithCurve) (c : CurveCobordism X X),
      c.IsCylinder ∧ c.IsGluing c c ∧ X.curve.Nonempty :=
  ⟨torusCircle, _, isCylinder_product _ _, isGluing_product _ _,
    ⟨_, TorusAxis.proj_mem_range_circle 0 0⟩⟩

/-- Some endomorphism data in `w` are no identity. -/
theorem exists_not_isCylinder :
    ∃ (X : ThreeManifoldWithCurve) (c : CurveCobordism X X), ¬ c.IsCylinder :=
  ⟨_, _, not_isCylinder_split⟩

end InstantonFloer.CurveCategorySanity

namespace InstantonFloer.W2DualSanity

open Set Topology MulOpposite Metric

noncomputable section

variable {X : Type} [TopologicalSpace X] {L : Set X} {δ : ℂ → X}

/-! ### Normal discs -/

/-- A normal disc is continuous. -/
theorem continuousOn_of_isNormalDisc (h : IsNormalDisc L δ) : ContinuousOn δ (closedBall 0 1) := by
  obtain ⟨e, -, t, ht⟩ := h
  refine (e.continuousOn.comp (f := fun z : ℂ => (t, z)) (by fun_prop) fun z hz =>
    (ht z (mem_closedBall_zero_iff.1 hz)).1).congr fun z hz =>
      (ht z (mem_closedBall_zero_iff.1 hz)).2.symm

/-- A normal disc meets the locus exactly in its centre. -/
theorem isNormalDisc_mem_iff (h : IsNormalDisc L δ) {z : ℂ} (hz : ‖z‖ ≤ 1) : δ z ∈ L ↔ z = 0 := by
  obtain ⟨e, he, t, ht⟩ := h
  rw [← (ht z hz).2]
  exact he _ (ht z hz).1

/-- In a local product with the plane in which `L` is the zero slice, the discs are normal discs. -/
theorem isNormalDisc_of_openPartialHomeomorph {V : Type*} [TopologicalSpace V]
    (b : OpenPartialHomeomorph (V × ℂ) X) (hb : ∀ q ∈ b.source, b q ∈ L ↔ q.2 = 0) (v : V)
    (hv : ∀ z, ‖z‖ ≤ 1 → (v, z) ∈ b.source ∧ b (v, z) = δ z) : IsNormalDisc L δ := by
  let S : Set V := {v | (v, 0) ∈ b.source}
  have hS : IsOpen S := b.open_source.preimage (by fun_prop)
  let c : S → L := fun v => ⟨b (v, 0), (hb _ v.2).2 rfl⟩
  have hc : IsOpenEmbedding c := by
    refine .of_continuous_injective_isOpenMap (Continuous.subtype_mk
      (b.continuousOn.comp_continuous (by fun_prop) fun v => v.2) _) (fun v w h => ?_)
        fun W hW => ?_
    · exact Subtype.ext (congrArg Prod.fst (b.injOn v.2 w.2 (congrArg Subtype.val h)))
    · have h1 : IsOpen (b '' (b.source ∩ Prod.fst ⁻¹' (Subtype.val '' W))) :=
        b.isOpen_image_source_inter ((hS.isOpenMap_subtype_val W hW).preimage continuous_fst)
      convert h1.preimage (continuous_subtype_val (p := (· ∈ L))) using 1
      ext l
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(w, 0), ⟨w.2, w, hw, rfl⟩, rfl⟩
      · rintro ⟨⟨_, z⟩, ⟨hz, w, hw, rfl⟩, hl⟩
        obtain rfl : z = 0 := (hb _ hz).1 (hl ▸ l.2)
        exact ⟨w, hw, Subtype.ext hl⟩
  have : Nonempty (S × ℂ) := ⟨⟨v, (hv 0 (by simp)).1⟩, 0⟩
  have h1 := hc.prodMap (IsOpenEmbedding.id (X := ℂ))
  have h2 := hS.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := ℂ))
  have h3 : ∀ q : S × ℂ, (h2.toOpenPartialHomeomorph _)
      ((h1.toOpenPartialHomeomorph _).symm (c q.1, q.2)) = (q.1.1, q.2) := fun q =>
    congrArg (h2.toOpenPartialHomeomorph _) (h1.toOpenPartialHomeomorph_left_inv _)
  refine ⟨((h1.toOpenPartialHomeomorph _).symm.trans (h2.toOpenPartialHomeomorph _)).trans b,
    fun q hq => ?_, c ⟨v, (hv 0 (by simp)).1⟩, fun z hz => ⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨⟨h4, -⟩, h5⟩ := hq
    obtain ⟨w, rfl⟩ : q ∈ range (Prod.map c id) := by simpa using h4
    have h6 : (w.1.1, w.2) ∈ b.source := h3 w ▸ h5
    exact (congrArg (b · ∈ L) (h3 w)).to_iff.trans (hb _ h6)
  · exact (congrArg (· ∈ b.source) (h3 (⟨v, (hv 0 (by simp)).1⟩, z))).mpr (hv z hz).1
  · exact (congrArg b (h3 (⟨v, (hv 0 (by simp)).1⟩, z))).trans (hv z hz).2

/-- In a product with the plane in which `L` is the zero slice, the discs are normal discs. -/
theorem isNormalDisc_of_isOpenEmbedding {V : Type*} [TopologicalSpace V] {b : V × ℂ → X}
    (hb : IsOpenEmbedding b) (h : ∀ q, b q ∈ L ↔ q.2 = 0) (v : V) :
    IsNormalDisc L fun z => b (v, z) :=
  have : Nonempty (V × ℂ) := ⟨(v, 0)⟩
  isNormalDisc_of_openPartialHomeomorph (hb.toOpenPartialHomeomorph b) (fun q _ => h q) v
    fun _ _ => ⟨mem_univ _, rfl⟩

/-- In a local product with the open unit disc in which `L` is the zero slice, the smaller discs
are normal discs. -/
theorem isNormalDisc_of_ball {V : Type*} [TopologicalSpace V] {b : V × ball (0 : ℂ) 1 → X}
    (hb : IsOpenEmbedding b) {O : Set (V × ball (0 : ℂ) 1)} (hO : IsOpen O)
    (h : ∀ q ∈ O, b q ∈ L ↔ (q.2 : ℂ) = 0) (v : V) {r : ℝ} (hr : 0 < r)
    (hv : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ h : r • z ∈ ball (0 : ℂ) 1, (v, ⟨r • z, h⟩) ∈ O ∧
      b (v, ⟨r • z, h⟩) = δ z) : IsNormalDisc L δ := by
  have : Nonempty (V × ball (0 : ℂ) 1) := ⟨v, ⟨0, by simp⟩⟩
  have hi : IsOpenEmbedding (Prod.map id Subtype.val : V × ball (0 : ℂ) 1 → V × ℂ) :=
    IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal
  have hi1 : ∀ q : V × ball (0 : ℂ) 1, (hi.toOpenPartialHomeomorph _).symm (q.1, q.2) = q :=
    fun q => hi.toOpenPartialHomeomorph_left_inv _
  let c := ((Homeomorph.refl V).prodCongr
    (Homeomorph.smulOfNeZero r hr.ne')).toOpenPartialHomeomorph.trans
      (hi.toOpenPartialHomeomorph _).symm
  have hc : ∀ (v : V) (z : ℂ) (h : r • z ∈ ball (0 : ℂ) 1), c (v, z) = (v, ⟨r • z, h⟩) :=
    fun v z h => hi1 (v, ⟨r • z, h⟩)
  have hcs : ∀ q, q ∈ c.source ↔ r • q.2 ∈ ball (0 : ℂ) 1 := fun q => by
    simp [c]
  refine isNormalDisc_of_openPartialHomeomorph
    (c.trans ((hb.toOpenPartialHomeomorph b).restrOpen O hO)) (fun q hq => ?_) v fun z hz => ?_
  · obtain ⟨h1, -, h2⟩ := hq
    have h3 := hc q.1 q.2 ((hcs q).1 h1)
    have h4 := h _ (h3 ▸ h2)
    refine (congrArg (b · ∈ L) h3).to_iff.trans (h4.trans ?_)
    simp [hr.ne']
  · obtain ⟨h1, h2, h3⟩ := hv z hz
    exact ⟨⟨(hcs _).2 h1, mem_univ _, (hc v z h1).symm ▸ h2⟩, (congrArg b (hc v z h1)).trans h3⟩

/-! ### Twisting sections -/

/-- **One normal disc at each point is enough.**  A section off `L` twists once around `L` when at
every point of `L` there is a normal disc over which it does not extend. -/
theorem isW2DualSection_of_forall {P : SO3Bundle X} {σ : X → P.E} (hσ : ContinuousOn σ Lᶜ)
    (hp : ∀ x ∉ L, P.proj (σ x) = x)
    (h : ∀ x ∈ L, ∃ δ, IsNormalDisc L δ ∧ δ 0 = x ∧ ¬ ∃ s : ℂ → P.E,
      ContinuousOn s (closedBall 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → P.proj (s z) = δ z) ∧
        ∀ z, ‖z‖ = 1 → s z = σ (δ z)) :
    IsW2DualSection P L σ := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  refine ⟨hσ, hp, fun x hx => subset_closure ?_, ?_⟩
  · obtain ⟨δ, hδ, h0, -⟩ := h x hx
    exact ⟨δ, hδ, h0⟩
  · rintro δ' hδ' ⟨s, hs, hsp, hs1⟩
    obtain ⟨e, he, t, ht⟩ := id hδ'
    obtain ⟨δ, hδ, h0, hn⟩ := h (δ' 0) ((isNormalDisc_mem_iff hδ' (by simp)).2 rfl)
    refine hn (P.exists_section_of_crossing hσ hp e he (fun z hz => (ht z hz).1) hs
      (fun z hz => (hsp z hz).trans (ht z hz).2.symm)
      (fun z hz => by rw [hs1 z hz, (ht z hz.le).2]) (continuousOn_of_isNormalDisc hδ)
      (h0.trans (ht 0 (by simp)).2.symm) fun z hz hz0 hz' =>
        hz0 ((isNormalDisc_mem_iff hδ hz).1 hz'))

/-- **Existence.**  A closed locus with a trivial normal bundle is dual to the second
Stiefel–Whitney class of some `SO(3)` bundle. -/
theorem exists_isW2Dual {V : Type} [TopologicalSpace V] {b : V × ℂ → X} (hb : IsOpenEmbedding b)
    (h : ∀ q, b q ∈ L ↔ q.2 = 0) (hLb : L ⊆ range b) (hL : IsClosed L) :
    ∃ P : SO3Bundle X, IsW2Dual P L := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hc : IsEmbedding fun v => (⟨b (v, 0), (h _).2 rfl⟩ : L) :=
    (hb.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict L _
  let c : V ≃ₜ L := hc.toHomeomorphOfSurjective fun x => by
    obtain ⟨⟨v, z⟩, hq⟩ := hLb x.2
    obtain rfl : z = 0 := (h _).1 (hq ▸ x.2)
    exact ⟨v, Subtype.ext hq⟩
  have he : IsOpenEmbedding fun q : L × ℂ => b (c.symm q.1, q.2) :=
    hb.comp (c.symm.prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding
  obtain ⟨P, σ, τ, hσ, hσp, hτ, hτp, hστ⟩ := PrincipalBundle.exists_twistedAlong hL he
    (fun y => congrArg Subtype.val (c.apply_symm_apply y)) (fun q => (h _).1)
      continuousOn_clutchingMap
  refine ⟨P, σ, isW2DualSection_of_forall hσ hσp fun x hx => ⟨fun z => b (c.symm ⟨x, hx⟩, z),
    isNormalDisc_of_isOpenEmbedding hb h _, congrArg Subtype.val (c.apply_symm_apply _), ?_⟩⟩
  simp only [← hτp (⟨x, hx⟩, _)]
  refine not_exists_section_of_eq_clutchingMap_smul P (τ := fun z => τ (⟨x, hx⟩, z))
    (hτ.comp (by fun_prop)).continuousOn fun z hz => ?_
  rw [hτp]
  exact hστ _ fun h0 => by simp [show z = 0 from h0] at hz

/-- **The three-torus.**  The second Stiefel–Whitney class of the flat bundle over the three-torus
with holonomy the Klein four-group is dual to a coordinate circle. -/
theorem isW2Dual_torus : IsW2Dual TorusBundle.bundle TorusBundle.twistCircle := by
  have h : ∀ q : TorusBundle.twistCircle, TorusBundle.twistChart (q, 0) = q :=
    TorusBundle.twistPoint_zero_eq
  exact ⟨TorusBundle.twistSection, isW2DualSection_of_forall TorusBundle.continuousOn_twistSection
    (fun q _ => TorusBundle.proj_twistSection q) fun q hq =>
      ⟨fun z => TorusBundle.twistChart (⟨q, hq⟩, z), ⟨TorusBundle.twistChart,
        fun _ => TorusBundle.twistChart_mem_iff, ⟨q, hq⟩, fun z hz =>
          ⟨TorusBundle.mem_twistChart_source _ hz, rfl⟩⟩, h _,
        TorusBundle.not_exists_section_twistChart _⟩⟩

/-- With nothing to twist around the bundle has a section. -/
theorem isW2Dual_empty_iff {P : SO3Bundle X} :
    IsW2Dual P ∅ ↔ ∃ f : X → P.E, Continuous f ∧ ∀ x, P.proj (f x) = x := by
  refine exists_congr fun f => ⟨fun h => ⟨continuousOn_univ.1 (by simpa using h.1), fun x =>
    h.2.1 x (notMem_empty x)⟩, fun h => ⟨h.1.continuousOn, fun x _ => h.2 x, empty_subset _, ?_⟩⟩
  rintro δ hδ
  exact absurd ((isNormalDisc_mem_iff hδ (z := 0) (by simp)).2 rfl) (notMem_empty _)

/-- The flat bundle of the torus has no section, so its second Stiefel–Whitney class is dual to no
empty locus. -/
theorem not_isW2Dual_torus_empty : ¬ IsW2Dual TorusBundle.bundle ∅ := by
  rw [isW2Dual_empty_iff]
  rintro ⟨f, hf, hp⟩
  exact TorusBundle.not_exists_section_slice
    ⟨fun x => f x, hf.comp continuous_subtype_val, fun x => hp x⟩

/-- No second Stiefel–Whitney class is dual to the whole space: its codimension is zero. -/
theorem not_isW2Dual_univ [Nonempty X] (P : SO3Bundle X) : ¬ IsW2Dual P univ := by
  rintro ⟨-, -, -, h, -⟩
  obtain ⟨_, δ, hδ, -⟩ := closure_nonempty_iff.1 (univ_nonempty.mono h)
  exact one_ne_zero ((isNormalDisc_mem_iff hδ (z := 1) (by simp)).1 (mem_univ _))

/-- The product `SO(3)` bundle. -/
def productBundle (X : Type) [TopologicalSpace X] : SO3Bundle X :=
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  PrincipalBundle.trivial X SO3

/-- The constant section of a product bundle twists around no locus that is not empty. -/
theorem not_isW2DualSection_const (hL : L.Nonempty) :
    ¬ IsW2DualSection (productBundle X) L fun x => ((x, 1) : X × SO3) := by
  rintro ⟨-, -, h1, h2⟩
  obtain ⟨x, hx⟩ := hL
  obtain ⟨_, δ, hδ, -⟩ := closure_nonempty_iff.1 ⟨x, h1 hx⟩
  exact h2 δ hδ ⟨fun z => ((δ z, 1) : X × SO3), (continuousOn_of_isNormalDisc hδ).prodMk
    continuousOn_const, fun z _ => rfl, fun z _ => rfl⟩

/-- Inversion in the unit circle, a map of the plane into the two-sphere. -/
def inversion (z : ℂ) : OnePoint ℂ :=
  open Classical in if z = 0 then OnePoint.infty else ((starRingEnd ℂ z)⁻¹ : ℂ)

/-- Inversion off the origin. -/
theorem inversion_of_ne {z : ℂ} (hz : z ≠ 0) : inversion z = ((starRingEnd ℂ z)⁻¹ : ℂ) :=
  if_neg hz

/-- Inversion is continuous. -/
theorem continuous_inversion : Continuous inversion := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine continuousAt_iff_punctured_nhds.2 ?_
    have h1 : Filter.Tendsto (starRingEnd ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_conj.tendsto' 0 0 (map_zero _)).mono_left inf_le_left)
        (eventually_mem_nhdsWithin.mono fun w hw => (map_ne_zero _).2 hw)
    have h2 := Filter.tendsto_inv₀_nhdsNE_zero.comp h1
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at h2
    rw [inversion, if_pos rfl]
    exact (OnePoint.tendsto_coe_infty.comp h2).congr' (eventually_mem_nhdsWithin.mono fun w hw =>
      (inversion_of_ne hw).symm)
  · refine (OnePoint.continuous_coe.continuousAt.comp
      (Complex.continuous_conj.continuousAt.inv₀ ((map_ne_zero _).2 hz))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (inversion_of_ne hw).symm

/-- Inversion does not reach the origin. -/
theorem inversion_ne (z : ℂ) : inversion z ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [inversion]
  · rw [inversion_of_ne hz, Ne, OnePoint.coe_eq_coe]
    simp [hz]

/-- Inversion fixes the unit circle. -/
theorem inversion_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : inversion z = z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [inversion_of_ne h0, OnePoint.coe_eq_coe]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- **A sphere that meets the locus once.**  Let `a` and `b` be two discs with the same boundary
circle, of which `b` misses the locus and `a` meets it only in its centre, where a smaller disc is
normal.  A bundle dual to the locus has no section along the sphere that the two discs form. -/
theorem not_exists_section_of_twoDiscs {P : SO3Bundle X} {σ : X → P.E} (h : IsW2DualSection P L σ)
    {a b : ℂ → X} (ha : ContinuousOn a (closedBall 0 1)) (hb : ContinuousOn b (closedBall 0 1))
    (haL : ∀ z, ‖z‖ ≤ 1 → a z ∈ L → z = 0) (hbL : ∀ z, ‖z‖ ≤ 1 → b z ∉ L)
    (hab : ∀ z, ‖z‖ = 1 → a z = b z) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hδ : IsNormalDisc L fun z => a (r • z)) :
    ¬ ∃ s t : ℂ → P.E, ContinuousOn s (closedBall 0 1) ∧ ContinuousOn t (closedBall 0 1) ∧
      (∀ z, ‖z‖ ≤ 1 → P.proj (s z) = a z) ∧ (∀ z, ‖z‖ ≤ 1 → P.proj (t z) = b z) ∧
        ∀ z, ‖z‖ = 1 → s z = t z := by
  rintro ⟨s, t, hs, ht, hsa, htb, hst⟩
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  obtain ⟨hσ, hσp, -, hn⟩ := h
  -- the quotients of the twisting section by the sections over the discs
  obtain ⟨d, hd, hdσ⟩ := P.exists_continuousOn_smul_eq ht (hσ.comp hb fun z hz =>
    hbL z (mem_closedBall_zero_iff.1 hz)) fun z hz => by
      rw [htb z (mem_closedBall_zero_iff.1 hz), Function.comp_apply,
        hσp _ (hbL z (mem_closedBall_zero_iff.1 hz))]
  have haL' : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, a z ∉ L := fun z hz h0 =>
    hz.2 (haL z (mem_closedBall_zero_iff.1 hz.1) h0)
  obtain ⟨c, hc, hcσ⟩ := P.exists_continuousOn_smul_eq (hs.mono sdiff_subset)
    (hσ.comp (ha.mono sdiff_subset) haL') fun z hz => by
      rw [hsa z (mem_closedBall_zero_iff.1 hz.1), Function.comp_apply, hσp _ (haL' z hz)]
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_retraction_closedBall
  have hn1 : ∀ z : ℂ, ‖r • z‖ = r * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hρ0 : ∀ z : ℂ, z ≠ 0 → (ρ (r • z) : ℂ) ≠ 0 := fun z hz h0 => by
    rcases le_total ‖r • z‖ 1 with h1 | h1
    · exact smul_ne_zero hr.ne' hz ((hρ1 _ h1).symm.trans h0)
    · exact zero_ne_one ((norm_eq_zero.2 h0).symm.trans (hρ2 _ h1))
  have hρc : Continuous fun z : ℂ => (ρ (r • z) : ℂ) :=
    continuous_subtype_val.comp (hρ.comp (continuous_const_smul r))
  have hcd : ∀ z, ‖z‖ = 1 → c z = d z := fun z hz => by
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    refine P.smul_left_injective (s z) ((hcσ z ⟨hz1, hz0⟩).trans ?_)
    simp only [hst z hz, hdσ z hz1, Function.comp_apply, hab z hz]
  -- on a smaller circle their quotient extends to the disc, through the disc `b`
  obtain ⟨q, hq, hq1⟩ := exists_continuous_eq_on_circle (g := 1) (R := r⁻¹)
    (d := fun z => (d (ρ (r • z)))⁻¹ * c (ρ (r • z)))
    ((hd.comp hρc.continuousOn fun z _ => (ρ _).2).inv.mul (hc.comp hρc.continuousOn fun z hz =>
      ⟨(ρ _).2, hρ0 z hz⟩)) fun z hz => by
        rw [hcd _ (hρ2 _ (by rwa [hn1, ← inv_le_iff_one_le_mul₀' hr])), inv_mul_cancel]
  have hrz : ∀ z ∈ closedBall (0 : ℂ) 1, r • z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hn1]
    exact mul_le_one₀ hr1 (norm_nonneg z) hz
  have hrc : ContinuousOn (fun z : ℂ => r • z) (closedBall 0 1) := by fun_prop
  refine hn _ hδ ⟨fun z => op (d (r • z) * q z) • s (r • z), (continuous_op.comp_continuousOn
    ((hd.comp hrc hrz).mul hq.continuousOn)).smul (hs.comp hrc hrz), fun z hz => ?_, fun z hz => ?_⟩
  · rw [P.proj_smul]
    exact hsa _ (mem_closedBall_zero_iff.1 (hrz z (mem_closedBall_zero_iff.2 hz)))
  · have hz1 := hrz z (mem_closedBall_zero_iff.2 hz.le)
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    simp only [hq1 z hz, hρ1 _ (mem_closedBall_zero_iff.1 hz1), mul_inv_cancel_left]
    exact hcσ _ ⟨hz1, smul_ne_zero hr.ne' hz0⟩

/-- **The sphere.**  The second Stiefel–Whitney class of the product bundle over the two-sphere is
not dual to a point: it is zero, and a point is an odd number of points. -/
theorem not_isW2Dual_sphere : ¬ IsW2Dual (productBundle (OnePoint ℂ)) {((0 : ℂ) : OnePoint ℂ)} := by
  rintro ⟨σ, hσ, hp, -, h2⟩
  have h : IsNormalDisc {((0 : ℂ) : OnePoint ℂ)} fun z : ℂ => (z : OnePoint ℂ) :=
    isNormalDisc_of_isOpenEmbedding (b := fun p : Unit × ℂ => (p.2 : OnePoint ℂ))
      (OnePoint.isOpenEmbedding_coe.comp (Homeomorph.uniqueProd _ ℂ).isOpenEmbedding)
      (fun q => OnePoint.coe_eq_coe) ()
  refine h2 _ h ⟨fun z => ((z, (σ (inversion z)).2) : OnePoint ℂ × SO3), ?_, fun z _ => rfl,
    fun z hz => ?_⟩
  · exact OnePoint.continuous_coe.continuousOn.prodMk (continuous_snd.comp_continuousOn
      (hσ.comp continuous_inversion.continuousOn fun z _ => inversion_ne z))
  · have h3 := inversion_of_norm_eq_one hz
    exact Prod.ext (hp z fun h0 => inversion_ne z (h3.trans h0)).symm
      (congrArg (fun x => (σ x).2) h3)

end

end InstantonFloer.W2DualSanity
