/-
Tests for tame knots of the 3-sphere.
-/
import Canon.Knot.TameKnot
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Tame
import Canon.Knot.Tube
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.AmbientWitnesses
import Canon.Lemmas.Knot.BentCircle
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PoleFixingIsotopy
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonalApproximation
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.WildKnot

/-!
# Tests for `Knot.IsTameKnot`

Examples: every polygonal knot of Euclidean 3-space, carried to the 3-sphere, is tame, in
particular the boundary of a triangle and a hexagon in space; the image of a subset of 3-space
is tame exactly when an ambient isotopy of 3-space leads from the subset to a polygonal knot,
which is the tame knot of the source; a quarter turn of the sphere moves the hexagon to a tame
knot through the pole, which is not the image of any subset of 3-space, so that the ambient
isotopy in the definition matters.
Smooth knots: a tame knot is ambient isotopic to a smooth knot, by rounding the corners of the
polygon, and every smooth knot of the sphere is tame, being ambient isotopic to a polygon
inscribed in it; so the tame knots are the subsets ambient isotopic to a smooth knot.  Instances
are a great circle, the trefoils and the figure-eight knot carried to the sphere, the images of
tame knots under diffeomorphisms of the sphere, and the bent circle, which has two corners.
Properties: a subset ambient isotopic to a tame knot is tame; a tame knot is the image of a
smooth knot under a homeomorphism of the sphere, has a regular tubular neighbourhood
(`Knot.IsTame`), is homeomorphic to the circle, compact, connected and infinite, and its
complement is homeomorphic to the complement of a smooth knot.
Non-examples: the empty set, a point, a finite set, the image of a straight segment of 3-space,
the union of two disjoint great circles, and a wild knot: a simple closed curve along which
trefoils are tied that shrink to one of its points.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric

/-! ### Examples -/

/-- Example. Every polygonal knot of Euclidean 3-space, carried to the 3-sphere by the inverse
stereographic projection, is a tame knot. -/
theorem IsPolygonal.isTameKnot_image_stereoInv {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolygonal P) : IsTameKnot (stereoInv '' P) :=
  ⟨P, hP, AmbientIsotopic.refl _⟩

/-- Example. The boundary of a nondegenerate triangle of Euclidean 3-space, carried to the
3-sphere, is a tame knot. -/
theorem isTameKnot_image_stereoInv_triangle {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![a, b, c]) :
    IsTameKnot (stereoInv '' (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a)) :=
  (isPolygonal_triangle h).isTameKnot_image_stereoInv

/-- Example. The closed hexagon of Euclidean 3-space through the six points `(-1, 1, 0)`,
`(0, 0, 1)`, `(1, 0, -1)`, `(0, 1, 0)`, `(0, -1, 1)` and `(1, 0, 0)`, in this order, carried to
the 3-sphere, is a tame knot.  The points are those of a drawing of the trefoil with six straight
edges. -/
theorem isTameKnot_image_stereoInv_hexagon (v : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hv : v = ![!₂[-1, 1, 0], !₂[0, 0, 1], !₂[1, 0, -1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[1, 0, 0]]) :
    IsTameKnot (stereoInv '' ⋃ i, segment ℝ (v i) (v (i + 1))) := by
  subst hv
  exact IsPolygonal.isTameKnot_image_stereoInv
    ⟨5, stickTrefoil, closedPolygon_stickTrefoil_injOn _ fun _ _ => rfl,
      image_polygonPath stickTrefoil⟩

/-! ### Invariance -/

/-- Property. A subset of the sphere that is ambient isotopic to a tame knot is a tame knot. -/
theorem IsTameKnot.of_ambientIsotopic {C C' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) (h : AmbientIsotopic C C') : IsTameKnot C' := by
  obtain ⟨P, hP, hCP⟩ := hC
  exact ⟨P, hP, h.symm.trans hCP⟩

/-- Property. Tameness is a property of the ambient isotopy class of a knot: of two ambient
isotopic subsets of the sphere, one is tame exactly when the other is. -/
theorem AmbientIsotopic.isTameKnot_iff {C C' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : AmbientIsotopic C C') : IsTameKnot C ↔ IsTameKnot C' :=
  ⟨fun hC => hC.of_ambientIsotopic h, fun hC => hC.of_ambientIsotopic h.symm⟩

/-- Property. The tame knots of the source are tame: a subset of Euclidean 3-space that is
ambient isotopic, by an isotopy of 3-space, to a polygonal knot is carried to a tame knot of the
sphere, since the isotopy of 3-space extends to the sphere, the point at infinity staying
fixed. -/
theorem isTameKnot_image_stereoInv_of_ambientIsotopic {K P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolygonal P) (h : AmbientIsotopic K P) : IsTameKnot (stereoInv '' K) :=
  ⟨P, hP, h.image_stereoInv⟩

/-- Property. The notion of the source, which works in 3-space, is given back: the image of a
subset `K` of Euclidean 3-space is a tame knot exactly when `K` is ambient isotopic, by an
isotopy of 3-space, to a polygonal knot.  For the converse the isotopy of the sphere is made to
fix the point at infinity, being followed by the rotations of the sphere that bring the moving
image of that point back. -/
theorem isTameKnot_image_stereoInv_iff {K : Set (EuclideanSpace ℝ (Fin 3))} :
    IsTameKnot (stereoInv '' K) ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧ AmbientIsotopic K P :=
  ⟨fun ⟨_, hP₀, h⟩ => hP₀.exists_ambientIsotopic_of_image_stereoInv h,
    fun ⟨_, hP, h⟩ => isTameKnot_image_stereoInv_of_ambientIsotopic hP h⟩

/-- Example. The ambient isotopy in the definition matters: a tame knot need not be the image
of a polygon, nor of any subset of 3-space.  The rotations of the sphere by the angles up to a
quarter turn move the image of the hexagon through `(0, 1, 0)` to a tame knot that passes
through the pole `(0, 0, 0, 1)`, the point at infinity of 3-space. -/
theorem exists_isTameKnot_forall_ne_image_stereoInv :
    ∃ C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTameKnot C ∧
      ∀ P : Set (EuclideanSpace ℝ (Fin 3)), C ≠ stereoInv '' P := by
  have hP : IsPolygonal (polygonPath stickTrefoil '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) :=
    ⟨5, stickTrefoil, closedPolygon_stickTrefoil_injOn _ fun _ _ => rfl, rfl⟩
  refine ⟨AmbientWitness.sphereRotPath 1 ''
    (stereoInv '' (polygonPath stickTrefoil '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))),
    hP.isTameKnot_image_stereoInv.of_ambientIsotopic
      ⟨AmbientWitness.sphereRotPath, AmbientWitness.continuous_sphereRotPath,
        AmbientWitness.sphereRotPath_zero, rfl⟩, fun P hCP => ?_⟩
  -- the vertex `(0, 1, 0)` goes to `(0, 1, 0, 0)`, which the quarter turn moves to the pole
  have hmem : stickTrefoil 3 ∈ polygonPath stickTrefoil '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) :=
    ⟨(3, 0), ⟨Set.mem_univ _, by simp⟩, by simp [polygonPath]⟩
  have hnorm : ‖stickTrefoil 3‖ = 1 := by
    simp [stickTrefoil, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hpole : AmbientWitness.sphereRotPath 1 (stereoInv (stickTrefoil 3)) ∈
      stereoInv '' P := by
    rw [← hCP]
    exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hmem)
  obtain ⟨x, -, hx⟩ := hpole
  refine stereoInv_apply_three_ne_one x ?_
  rw [hx]
  change AmbientWitness.rot4 (((1 : unitInterval) : ℝ) * (Real.pi / 2))
    (stereoInv (stickTrefoil 3) : EuclideanSpace ℝ (Fin 4)) 3 = 1
  rw [stereoInv_of_norm_eq_one hnorm]
  simp [AmbientWitness.rot4, stickTrefoil]

/-! ### Smooth knots -/

/-- Property. A tame knot is ambient isotopic to a smooth knot: rounding the corners of the
polygon is an ambient isotopy.  The smooth knot is a knot of Euclidean 3-space, carried to the
sphere. -/
theorem IsTameKnot.exists_link_ambientIsotopic
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsTameKnot C) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, AmbientIsotopic K.toSphere.carrier C := by
  obtain ⟨P, hP, hCP⟩ := hC
  obtain ⟨K, hK⟩ := hP.exists_link_ambientIsotopic
  exact ⟨K, (hCP.trans hK).symm⟩

/-- Example. Every smooth knot of the 3-sphere is a tame knot: a polygon inscribed in it, with
sufficiently many vertices, is ambient isotopic to it. -/
theorem isTameKnot_carrier (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTameKnot K.carrier :=
  K.exists_isPolygonal_ambientIsotopic

/-- Property. Polygons and smooth knots give the same knots: a subset of the sphere is a tame
knot exactly when it is ambient isotopic to a smooth knot of the sphere. -/
theorem isTameKnot_iff_exists_link {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsTameKnot C ↔ ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      AmbientIsotopic K.carrier C :=
  ⟨fun h => let ⟨K, hK⟩ := h.exists_link_ambientIsotopic; ⟨K.toSphere, hK⟩,
    fun ⟨K, hK⟩ => (isTameKnot_carrier K).of_ambientIsotopic hK⟩

/-- Example. The great circle `t ↦ (cos t, sin t, 0, 0)`, the unknot, is tame. -/
theorem isTameKnot_greatCircle : IsTameKnot SphereTube.greatCircle.carrier :=
  isTameKnot_carrier _

/-- Example. A smooth knot of Euclidean 3-space, carried to the 3-sphere by the inverse
stereographic projection, is tame. -/
theorem isTameKnot_carrier_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsTameKnot K.toSphere.carrier :=
  isTameKnot_carrier _

/-- Example. The right-handed trefoil, in the 3-sphere, is tame. -/
theorem isTameKnot_carrier_toSphere_rightTrefoil : IsTameKnot rightTrefoil.toSphere.carrier :=
  isTameKnot_carrier _

/-- Example. The figure-eight knot, in the 3-sphere, is tame. -/
theorem isTameKnot_carrier_toSphere_figureEight : IsTameKnot figureEight.toSphere.carrier :=
  isTameKnot_carrier _

/-- Property. The image of a tame knot under a diffeomorphism of the sphere onto itself is tame.
The diffeomorphism need not be isotopic to the identity: it may reverse the orientation, as a
reflection does, so that the mirror images of a tame knot are tame. -/
theorem IsTameKnot.image_diffeomorph {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTameKnot (Φ '' C) := by
  obtain ⟨K, hK⟩ := isTameKnot_iff_exists_link.1 hC
  refine isTameKnot_iff_exists_link.2 ⟨K.mapDiffeo Φ, ?_⟩
  rw [Link.carrier_mapDiffeo]
  exact hK.image Φ.toHomeomorph

/-- Example. The bent circle, which a continuous family of homeomorphisms of the sphere that are
not smooth deforms out of a great circle, is tame. -/
theorem isTameKnot_bentCircle : IsTameKnot bentCircle :=
  isTameKnot_greatCircle.of_ambientIsotopic ambientIsotopic_greatCircle_bentCircle

/-- Property. A tame knot need not be a smooth knot: the bent circle is tame, and it is not the
image of any smooth knot, having two corners. -/
theorem exists_isTameKnot_forall_carrier_ne :
    ∃ C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTameKnot C ∧
      ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.carrier ≠ C :=
  ⟨bentCircle, isTameKnot_bentCircle, fun K hK => not_exists_carrier_eq_bentCircle ⟨K, hK⟩⟩

/-! ### Properties -/

/-- Property. A tame knot is equivalent to a smooth knot: some homeomorphism of the sphere onto
itself maps the image of a smooth knot onto it. -/
theorem IsTameKnot.exists_coarseEquivalent {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      CoarseEquivalent K.carrier C := by
  obtain ⟨K, hK⟩ := hC.exists_link_ambientIsotopic
  exact ⟨K.toSphere, hK.coarseEquivalent⟩

/-- A tame knot is the image of the core circle under an embedding of the solid torus: the
solid torus of a tube around a smooth knot, followed by the homeomorphism of the sphere. -/
theorem IsTameKnot.exists_isEmbedding {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = C := by
  obtain ⟨K, f, rfl⟩ := hC.exists_coarseEquivalent
  obtain ⟨T⟩ := Tube.nonempty_sphere K
  refine ⟨fun p => f (T.solidTorusMap 0 (p.2, p.1)), ?_, ?_⟩
  · exact f.isEmbedding.comp ((T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp
      (Homeomorph.prodComm _ _).isEmbedding)
  · ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      refine ⟨K 0 (Complex.arg (z : ℂ)), Link.mem_carrier.2 ⟨0, _, rfl⟩, ?_⟩
      rw [← T.core 0]
      change f (T 0 (Complex.arg (z : ℂ), 0)) = f (T 0 (Complex.arg (z : ℂ), (w : ℂ)))
      rw [hw']
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, ?_⟩
      change f (T.solidTorusMap 0 (⟨0, _⟩, Circle.exp t)) = f (K 0 t)
      rw [T.solidTorusMap_exp]
      exact congrArg f (T.core 0 t)

/-- Property, linking the two notions of tameness. A tame knot has a regular tubular
neighbourhood: it is tame in the tube form `Knot.IsTame`. -/
theorem IsTameKnot.isTame {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) : IsTame C := by
  obtain ⟨ν, hν, hcore⟩ := hC.exists_isEmbedding
  exact IsTame.of_isEmbedding hν hcore

/-- Property. A tame knot is homeomorphic to the circle. -/
theorem IsTameKnot.nonempty_homeomorph_circle
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsTameKnot C) :
    Nonempty (↥C ≃ₜ Circle) := by
  obtain ⟨ν, hν, rfl⟩ := hC.exists_isEmbedding
  exact Pattern.nonempty_homeomorph_circle_image_core hν

/-- Property. A tame knot is the image of a closed smooth curve without double points under a
homeomorphism of the sphere. -/
theorem IsTameKnot.exists_range_eq {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      f '' Set.range (K 0) = C := by
  obtain ⟨K, f, rfl⟩ := hC.exists_coarseEquivalent
  refine ⟨K, f, congrArg _ ?_⟩
  ext x
  rw [Link.mem_carrier]
  exact ⟨fun ⟨t, h⟩ => ⟨0, t, h⟩, fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩⟩

/-- Property. A tame knot is compact. -/
theorem IsTameKnot.isCompact {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) : IsCompact C := by
  obtain ⟨K, f, rfl⟩ := hC.exists_range_eq
  exact (K.isCompact_range_component 0).image f.continuous

/-- Property. A tame knot is connected. -/
theorem IsTameKnot.isConnected {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) : IsConnected C := by
  obtain ⟨K, f, rfl⟩ := hC.exists_range_eq
  exact (isConnected_range (K.contMDiff 0).continuous).image f f.continuous.continuousOn

/-- Property. A tame knot has infinitely many points. -/
theorem IsTameKnot.infinite {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) : C.Infinite := by
  obtain ⟨K, f, rfl⟩ := hC.exists_range_eq
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ico (0 : ℝ) (2 * Real.pi))
    (f := fun t => f (K 0 t)) ?_ (fun t _ => ⟨K 0 t, ⟨t, rfl⟩, rfl⟩)
    (Set.Ico_infinite Real.two_pi_pos)
  intro s hs t ht hst
  obtain ⟨-, k, hk⟩ := K.injective (f.injective hst)
  have h1 : -(1 : ℝ) < k := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
  have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2]
  have h3 : -1 < k := by exact_mod_cast h1
  have h4 : k < 1 := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h5] at hk
  simp at hk
  linarith

/-- Property. The complement of a tame knot is homeomorphic to the complement of a smooth
knot. -/
theorem IsTameKnot.exists_homeomorph_compl {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsTameKnot C) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (↥K.carrierᶜ ≃ₜ ↥Cᶜ) := by
  obtain ⟨K, f, rfl⟩ := hC.exists_coarseEquivalent
  exact ⟨K, ⟨complHomeomorph f rfl⟩⟩

/-! ### Non-examples -/

/-- Non-example. The empty set is not a tame knot. -/
theorem not_isTameKnot_empty : ¬ IsTameKnot (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  fun h => h.infinite Set.finite_empty

/-- Non-example. A point is not a tame knot. -/
theorem not_isTameKnot_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTameKnot {x} :=
  fun h => h.infinite (Set.finite_singleton x)

/-- Non-example. A finite set is not a tame knot. -/
theorem not_isTameKnot_of_finite {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C.Finite) : ¬ IsTameKnot C :=
  fun h => h.infinite hC

/-- Non-example. The image of a straight segment of Euclidean 3-space is not a tame knot: an arc
is not homeomorphic to the circle. -/
theorem not_isTameKnot_image_stereoInv_segment (a b : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsTameKnot (stereoInv '' segment ℝ a b) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  let g := (isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage (segment ℝ a b)).symm
  have hγ : Topology.IsEmbedding fun z : Circle =>
      ((g (e.symm z) : segment ℝ a b) : EuclideanSpace ℝ (Fin 3)) :=
    Topology.IsEmbedding.subtypeVal.comp (g.isEmbedding.comp e.symm.isEmbedding)
  refine range_circle_embedding_ne_segment hγ a b ?_
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (g (e.symm z)).2
  · intro hx
    exact ⟨e (g.symm ⟨x, hx⟩), by simp⟩

/-- Non-example. The union of the two disjoint great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0`, a
link with two components, is not a tame knot: it is not connected. -/
theorem not_isTameKnot_union_greatCircle :
    ¬ IsTameKnot (AmbientWitness.greatCircle₀₁ ∪ AmbientWitness.greatCircle₂₃) := by
  intro h
  have hc := h.isConnected.isPreconnected
  have hcl1 : IsClosed AmbientWitness.greatCircle₀₁ := by
    have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2 := by fun_prop
    have h3 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3 := by fun_prop
    exact (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)
  have hcl2 : IsClosed AmbientWitness.greatCircle₂₃ := by
    have h0 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0 := by fun_prop
    have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 1 := by fun_prop
    exact (isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)
  have hdisj : (AmbientWitness.greatCircle₀₁ ∪ AmbientWitness.greatCircle₂₃) ∩
      (AmbientWitness.greatCircle₀₁ ∩ AmbientWitness.greatCircle₂₃) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - ⟨h2, h3⟩ ⟨h0, h1⟩
    have hx : (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact ne_zero_of_mem_unit_sphere x hx
  have e0 : (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ AmbientWitness.greatCircle₀₁ := by
    constructor <;> simp
  have e2 : (⟨EuclideanSpace.single (2 : Fin 4) (1 : ℝ), by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ AmbientWitness.greatCircle₂₃ := by
    constructor <;> simp
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ hcl1 hcl2 subset_rfl hdisj
    with hsub | hsub
  · have := hsub (Or.inr e2)
    have h2 : (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 = 0 := this.1
    simp at h2
  · have := hsub (Or.inl e0)
    have h0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 0 := this.1
    simp at h0

/-- Non-example (a wild knot). A simple closed curve of the sphere need not be a tame knot: an arc
along which infinitely many trefoils are tied, shrinking to a point, closes up to a subset of the
sphere that is homeomorphic to the circle and ambient isotopic to no polygonal knot. -/
theorem exists_homeomorph_circle_not_isTameKnot :
    ∃ C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nonempty (↥C ≃ₜ Circle) ∧ ¬ IsTameKnot C := by
  obtain ⟨f, hf, hn⟩ := exists_isEmbedding_circle_not_isTame
  exact ⟨Set.range f, ⟨hf.toHomeomorph.symm⟩, fun h => hn h.isTame⟩

end Knot
