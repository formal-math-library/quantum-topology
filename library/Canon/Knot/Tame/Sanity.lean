/-
Tests for tame knots.
-/
import Canon.Knot.Tame
import Canon.Knot.Ambient
import Canon.Knot.FigureEight
import Canon.Knot.PiecewiseLinear
import Canon.Knot.Polygonal
import Canon.Knot.Standard
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonTube
import Canon.Lemmas.PiecewiseLinear.CubeKnots
import Canon.Lemmas.Knot.SolidTorusOpen
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.TorusTube
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.WildKnot

/-!
# Tests for `Knot.IsTame`

Examples: the unknot, every torus knot, trefoil and figure-eight knots of the `3`-sphere, the
images in the sphere of a triangle and of a closed hexagon in space, closed curves of four and of
six arcs of great circles.

Non-examples: the empty set, a point, finite sets, the whole sphere, an arc (the image of a
straight segment of Euclidean `3`-space), the union of two great circles, and a wild knot: a
simple closed curve along which trefoils are tied that shrink to one of its points.

Properties: a set is tame exactly when some embedding of the solid torus maps the core circle
onto it, the image being a neighbourhood of the core by invariance of domain; a tame knot is
compact, connected, homeomorphic to the circle, has a compact neighbourhood and is not the whole
sphere; it is the image of an embedding of the circle that extends to the solid torus; every
smooth knot and every polygonal knot of Euclidean `3`-space gives a tame knot of the sphere, and
so does every component of a link of the sphere with a smooth tubular neighbourhood; every
piecewise linear knot of the sphere is tame; tameness is carried along homeomorphisms of the
sphere, coarse equivalences and ambient isotopies; the closed solid torus may be replaced by an
open embedding of the open solid torus; a tame knot is locally flat, near each of its points it
lies in the sphere as a straight line does; a tame knot has an open neighbourhood whose frontier
is an embedded torus.
-/

namespace Knot

open scoped Manifold

/-- The image of a set with a tube under an open embedding has a tube. -/
private theorem exists_isTube_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {K : Set M} (hK : ∃ ν, IsTube K ν) {f : M → N} (hf : Topology.IsOpenEmbedding f) :
    ∃ ν, IsTube (f '' K) ν := by
  obtain ⟨ν, hν, rfl, hn⟩ := hK
  refine ⟨f ∘ ν, hf.isEmbedding.comp hν, by rw [Set.image_comp], ?_⟩
  rw [Set.range_comp, ← subset_interior_iff_mem_nhdsSet]
  rw [← subset_interior_iff_mem_nhdsSet] at hn
  exact (Set.image_mono hn).trans (hf.isOpenMap.image_interior_subset _)

variable {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Property. An open embedding of the sphere into itself, that is a homeomorphism, carries tame
knots to tame knots. -/
theorem IsTame.image (hK : IsTame K)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : Topology.IsOpenEmbedding f) :
    IsTame (f '' K) :=
  exists_isTube_image hK hf

/-- Property (the sentence of the source). A subset of the `3`-sphere is tame exactly when some
embedding of the solid torus maps the core circle onto it: the image of an embedded solid torus
is a neighbourhood of its core, by invariance of domain. -/
theorem isTame_iff_exists_isEmbedding_sphere
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTame K ↔ ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K :=
  isTame_iff_exists_isEmbedding K

/-- Property. Every continuous injective map of the solid torus into the sphere is a tube, so its
core circle is tame. -/
theorem isTame_image_core_of_continuous_of_injective
    {ν : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous ν) (hi : Function.Injective ν) : IsTame (ν '' {p | (p.2 : ℂ) = 0}) :=
  IsTame.of_isEmbedding (hc.isClosedEmbedding hi).isEmbedding rfl

/-- Example. The great circle `t ↦ (cos t, sin t, 0, 0)` of the unit sphere of Euclidean
`4`-space, a subset of the `3`-sphere, is tame. -/
theorem isTame_greatCircle :
    IsTame {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]} := by
  have h : sphereTube '' {p | (p.2 : ℂ) = 0} =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]} := by
    ext x
    have key : (x : EuclideanSpace ℝ (Fin 4)) ∈
        (fun p => (sphereTube p : EuclideanSpace ℝ (Fin 4))) '' {p | (p.2 : ℂ) = 0} ↔
        x ∈ sphereTube '' {p | (p.2 : ℂ) = 0} := by
      constructor
      · rintro ⟨p, hp, hpx⟩
        exact ⟨p, hp, Subtype.ext hpx⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [← key, coe_sphereTube_image_core]
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
  rw [← h]
  exact isTame_image_core_of_continuous_of_injective continuous_sphereTube injective_sphereTube

/-- Example. Every torus knot `T(p, q)` of the `3`-sphere, `p` and `q` coprime, is tame; for
`(p, q) = (2, 3)` this is a trefoil knot. -/
theorem isTame_carrier_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsTame (torusKnot p q h).carrier := by
  rw [← torusTube_image_core h]
  exact isTame_image_core_of_continuous_of_injective (continuous_torusTube p q)
    (injective_torusTube h)

/-- Property. Tameness is invariant under coarse equivalence: a set that a homeomorphism of the
sphere carries onto a tame knot, or that is the image of a tame knot, is tame. -/
theorem isTame_iff_of_coarseEquivalent
    {K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : CoarseEquivalent K K') :
    IsTame K ↔ IsTame K' := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨fun hK => hK.image f.isOpenEmbedding, fun hK => ?_⟩
  have h2 := hK.image f.symm.isOpenEmbedding
  rwa [← Set.image_comp, f.symm_comp_self, Set.image_id] at h2

/-- Property. A set ambient isotopic to a tame knot is tame. -/
theorem IsTame.of_ambientIsotopic {K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsTame K) (h : AmbientIsotopic K K') : IsTame K' := by
  obtain ⟨h, -, -, rfl⟩ := h
  exact hK.image (h 1).isOpenEmbedding

/-- Property. A tame knot is compact. -/
theorem IsTame.isCompact (hK : IsTame K) : IsCompact K := by
  obtain ⟨ν, hν, rfl, -⟩ := hK
  have hcore : IsCompact ({p | (p.2 : ℂ) = 0} : Set (Circle × Metric.closedBall (0 : ℂ) 1)) := by
    apply IsClosed.isCompact
    exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  exact hcore.image hν.continuous

/-- Property. A tame knot is homeomorphic to the circle. -/
theorem IsTame.nonempty_homeomorph_circle (hK : IsTame K) :
    Nonempty (K ≃ₜ Circle) := by
  obtain ⟨ν, hν, rfl, -⟩ := hK
  let c : Circle → Circle × Metric.closedBall (0 : ℂ) 1 := fun z => (z, ⟨0, by simp⟩)
  have hc : Topology.IsEmbedding c :=
    Topology.IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst
      Topology.IsEmbedding.id
  have hrange : Set.range (ν ∘ c) = ν '' {p | (p.2 : ℂ) = 0} := by
    rw [Set.range_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hp
      exact ⟨p.1, Prod.ext rfl (Subtype.ext (Eq.symm hp))⟩
  have e : Circle ≃ₜ Set.range (ν ∘ c) := (hν.comp hc).toHomeomorph
  exact ⟨(Homeomorph.setCongr hrange.symm).trans e.symm⟩

/-- Property. A tame knot has a compact neighbourhood: the solid torus around it. -/
theorem IsTame.exists_isCompact_mem_nhdsSet (hK : IsTame K) :
    ∃ V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsCompact V ∧ V ∈ nhdsSet K := by
  obtain ⟨ν, hν, -, hn⟩ := hK
  exact ⟨Set.range ν, isCompact_range hν.continuous, hn⟩

/-- Property (the knot as a map). A set is tame exactly when it is the image of a topological
embedding `γ` of the circle that extends to an embedding of the solid torus onto a neighbourhood
of the image, `γ` being the restriction to the core circle. -/
theorem isTame_iff_exists_isEmbedding_circle :
    IsTame K ↔ ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding γ ∧ Set.range γ = K ∧
      ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Topology.IsEmbedding ν ∧
        (∀ (z : Circle) (w : Metric.closedBall (0 : ℂ) 1), (w : ℂ) = 0 → ν (z, w) = γ z) ∧
        Set.range ν ∈ nhdsSet K := by
  have hc : Topology.IsEmbedding fun z : Circle =>
      ((z, ⟨0, by simp⟩) : Circle × Metric.closedBall (0 : ℂ) 1) :=
    Topology.IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst
      Topology.IsEmbedding.id
  constructor
  · rintro ⟨ν, hν, rfl, hn⟩
    refine ⟨fun z => ν (z, ⟨0, by simp⟩), hν.comp hc, ?_, ν, hν, ?_, hn⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z, ⟨0, by simp⟩), rfl, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hp' : (p.2 : ℂ) = 0 := hp
        exact ⟨p.1, congrArg ν (Prod.ext rfl (Subtype.ext hp'.symm))⟩
    · intro z w hw
      exact congrArg ν (Prod.ext rfl (Subtype.ext hw))
  · rintro ⟨γ, -, rfl, ν, hν, h, hn⟩
    refine ⟨ν, hν, ?_, hn⟩
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, (h p.1 p.2 hp).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, by simp⟩), rfl, h z _ rfl⟩

/-- Property. A tame knot is connected. -/
theorem IsTame.isConnected (hK : IsTame K) : IsConnected K := by
  obtain ⟨γ, hγ, rfl, -⟩ := isTame_iff_exists_isEmbedding_circle.1 hK
  exact isConnected_range hγ.continuous

/-- Property. A tame knot is an infinite set. -/
theorem IsTame.infinite (hK : IsTame K) : K.Infinite := by
  obtain ⟨e⟩ := hK.nonempty_homeomorph_circle
  intro hfin
  have : Finite K := hfin
  have hC : Finite Circle := Finite.of_equiv K e.toEquiv
  have hinj : Function.Injective fun n : ℕ => Circle.exp (1 / (n + 1 : ℝ)) := by
    intro m n hmn
    have h1 := Circle.exp_injOn_Ico (a := 0) (b := 2) (by linarith [Real.two_le_pi])
    have hm : (1 / (m + 1 : ℝ)) ∈ Set.Ico (0 : ℝ) 2 := by
      constructor
      · positivity
      · have : (1 : ℝ) / (m + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        linarith
    have hn : (1 / (n + 1 : ℝ)) ∈ Set.Ico (0 : ℝ) 2 := by
      constructor
      · positivity
      · have : (1 : ℝ) / (n + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        linarith
    have h2 := h1 hm hn hmn
    have h3 : (m : ℝ) + 1 = n + 1 := by
      have := congrArg (fun x : ℝ => 1 / x) h2
      simpa using this
    exact_mod_cast add_right_cancel h3
  exact not_injective_infinite_finite _ hinj

/-- Each component of a link with a smooth tubular neighbourhood has a tube: the solid torus of
the tubular neighbourhood around the component. -/
private theorem exists_isTube_range_of_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {n : ℕ} {L : Link (𝓡 3) M n}
    (T : Tube L) (i : Fin n) : ∃ ν, IsTube (Set.range (L i)) ν := by
  refine ⟨_, IsTube.of_isEmbedding (ν := T.solidTorusMap i ∘ Prod.swap)
    ((T.isClosedEmbedding_solidTorusMap i).isEmbedding.comp
      (Homeomorph.prodComm _ _).isEmbedding) ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    show L i (Complex.arg (z : ℂ)) = T i (Complex.arg (z : ℂ), (w : ℂ))
    rw [hw', T.core]
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, ?_⟩
    show T.solidTorusMap i (⟨0, by simp⟩, Circle.exp t) = L i t
    rw [T.solidTorusMap_exp, T.core]

/-- Property. Each component of a link of the sphere with a smooth tubular neighbourhood is
tame. -/
theorem isTame_range_of_tube {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n) :
    IsTame (Set.range (L i)) :=
  exists_isTube_range_of_tube T i

/-- The image of a smooth knot of Euclidean `3`-space has a tube. -/
private theorem exists_isTube_carrier (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ν, IsTube L.carrier ν := by
  obtain ⟨T⟩ := Tube.nonempty L
  have h : L.carrier = Set.range (L 0) := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨t, by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [h]
  exact exists_isTube_range_of_tube T 0

/-- Property. A smooth knot of Euclidean `3`-space, placed in the `3`-sphere by the inverse
stereographic projection, is tame in the `3`-sphere. -/
theorem isTame_carrier_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsTame L.toSphere.carrier := by
  have h : L.toSphere.carrier = stereoInv '' L.carrier := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨L i t, ⟨i, t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
  rw [h]
  exact exists_isTube_image (exists_isTube_carrier L) isOpenEmbedding_stereoInv

/-- Example. The image in the sphere of the unknot of Euclidean `3`-space is tame. -/
theorem isTame_carrier_toSphere_unknot : IsTame unknot.toSphere.carrier :=
  isTame_carrier_toSphere unknot

/-- Example. The left-handed trefoil knot, placed in the `3`-sphere, is tame. -/
theorem isTame_carrier_toSphere_leftTrefoil : IsTame leftTrefoil.toSphere.carrier :=
  isTame_carrier_toSphere leftTrefoil

/-- Example. The figure-eight knot, placed in the `3`-sphere, is tame. -/
theorem isTame_carrier_toSphere_figureEight : IsTame figureEight.toSphere.carrier :=
  isTame_carrier_toSphere figureEight

/-- Example. The right-handed trefoil knot, placed in the `3`-sphere, is tame. -/
theorem isTame_carrier_toSphere_rightTrefoil : IsTame rightTrefoil.toSphere.carrier :=
  isTame_carrier_toSphere rightTrefoil

/-- Property (the sentence of the source). Every piecewise linear knot of the `3`-sphere is tame:
it has a regular tubular neighbourhood.  The `3`-sphere has the piecewise linear structure of the
boundary of the cube, so that a piecewise linear knot is a simple closed curve made of finitely
many arcs of great circles. -/
theorem IsPiecewiseLinearKnot.isTame {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsPiecewiseLinearKnot K) : IsTame K := by
  obtain ⟨n, v, hinj, himg⟩ := hK
  have hnorm : ∀ p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, ‖polygonPath v p‖ = 1 := by
    intro p hp
    obtain ⟨x, -, hx⟩ : polygonPath v p ∈ cubeProjection '' K :=
      himg ▸ Set.mem_image_of_mem _ hp
    rw [← hx]
    exact norm_cubeNormalize_coe x
  obtain ⟨ν, hc, hi, hν⟩ := exists_solidTorus_of_closedPolygon_sphere v (polygonPath v)
    (fun _ _ => rfl) hinj hnorm
  have hK' : ν '' {p | (p.2 : ℂ) = 0} = K := by
    rw [hν, himg, Set.image_image]
    have h : (fun x => roundNormalize (cubeProjection x)) = id :=
      funext fun x => roundNormalize_cubeNormalize_coe x
    rw [h, Set.image_id]
  rw [← hK']
  exact isTame_image_core_of_continuous_of_injective hc hi

/-- Example. The subset `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` of the `3`-sphere, a closed
curve of four arcs of great circles around the point `(0, 0, 0, 1)`, is tame. -/
theorem isTame_sphereSquare :
    IsTame {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} :=
  IsPiecewiseLinearKnot.isTame isPolygonal_image_cubeNormalize_sphereSquare

/-- Example. The subset of the `3`-sphere whose radial projection to the boundary of the cube is
the closed hexagon through the six points `(-1/2, 1/2, 0, 1)`, `(0, 0, 1/2, 1)`,
`(1/2, 0, -1/2, 1)`, `(0, 1/2, 0, 1)`, `(0, -1/2, 1/2, 1)` and `(1/2, 0, 0, 1)`, a closed curve of
six arcs of great circles, is tame.  The hexagon is drawn after a picture of the trefoil knot. -/
theorem isTame_sphereHexagon (v : Fin 6 → Fin 4 → ℝ)
    (hv : v = ![![-1 / 2, 1 / 2, 0, 1], ![0, 0, 1 / 2, 1], ![1 / 2, 0, -1 / 2, 1],
      ![0, 1 / 2, 0, 1], ![0, -1 / 2, 1 / 2, 1], ![1 / 2, 0, 0, 1]]) :
    IsTame (cubeProjection ⁻¹' ⋃ i, segment ℝ (v i) (v (i + 1))) := by
  subst hv
  have h : IsPiecewiseLinearKnot
      (cubeProjection ⁻¹' ⋃ i, segment ℝ (facetHexagon i) (facetHexagon (i + 1))) := by
    have h' : cubeProjection '' (cubeProjection ⁻¹'
        ⋃ i, segment ℝ (facetHexagon i) (facetHexagon (i + 1))) =
        ⋃ i, segment ℝ (facetHexagon i) (facetHexagon (i + 1)) :=
      image_cubeNormalize_preimage facetHexagon_subset_sphere
    unfold IsPiecewiseLinearKnot
    rw [h']
    exact isPolygonal_facetHexagon
  exact h.isTame

/-- Property. A polygonal knot of Euclidean `3`-space, placed in the `3`-sphere by the inverse
stereographic projection, is tame: a simple closed polygon is the core circle of an embedded
solid torus, made of small discs across the polygon. -/
theorem IsPolygonal.isTame_image_stereoInv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsPolygonal K) : IsTame (stereoInv '' K) := by
  obtain ⟨n, v, hinj, rfl⟩ := hK
  obtain ⟨ν, hc, hi, hν⟩ :=
    exists_solidTorus_of_closedPolygon v (polygonPath v) (fun _ _ => rfl) hinj
  exact exists_isTube_image ⟨ν, IsTube.of_isEmbedding (hc.isClosedEmbedding hi).isEmbedding hν⟩
    isOpenEmbedding_stereoInv

/-- Example. The image in the sphere of the boundary of a nondegenerate triangle is tame. -/
theorem isTame_triangle {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![a, b, c]) :
    IsTame (stereoInv '' (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a)) :=
  (isPolygonal_triangle h).isTame_image_stereoInv

/-- Example. The image in the sphere of the closed hexagon of Euclidean `3`-space through the six
points `(-1, 1, 0)`, `(0, 0, 1)`, `(1, 0, -1)`, `(0, 1, 0)`, `(0, -1, 1)` and `(1, 0, 0)`, in this
order, is tame.  The points are those of a drawing of the trefoil with six straight edges. -/
theorem isTame_hexagon (v : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hv : v = ![!₂[-1, 1, 0], !₂[0, 0, 1], !₂[1, 0, -1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[1, 0, 0]]) :
    IsTame (stereoInv '' ⋃ i, segment ℝ (v i) (v (i + 1))) := by
  subst hv
  exact IsPolygonal.isTame_image_stereoInv ⟨5, stickTrefoil,
    closedPolygon_stickTrefoil_injOn _ fun _ _ => rfl, image_polygonPath stickTrefoil⟩

/-- Non-example. The empty set is not tame. -/
theorem not_isTame_empty :
    ¬ IsTame (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun h => by
  simpa using h.infinite

/-- Non-example. A single point is not tame. -/
theorem not_isTame_singleton (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTame ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun h =>
  h.infinite (Set.finite_singleton x)

/-- Non-example. A finite set is not tame. -/
theorem not_isTame_of_finite (hK : K.Finite) : ¬ IsTame K := fun h => h.infinite hK

/-- Property. A tame knot does not fill the sphere: the boundary torus of a tube lies off it. -/
theorem IsTame.ne_univ (hK : IsTame K) : K ≠ Set.univ := by
  obtain ⟨ν, hν, rfl, -⟩ := hK
  intro h
  obtain ⟨p, hp, hpν⟩ : ν ((1 : Circle), ⟨1, by simp⟩) ∈ ν '' {p | (p.2 : ℂ) = 0} := by
    rw [h]; exact Set.mem_univ _
  rw [hν.injective hpν] at hp
  exact one_ne_zero hp

/-- Non-example. The whole sphere is not tame. -/
theorem not_isTame_univ :
    ¬ IsTame (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun h =>
  h.ne_univ rfl

/-- Non-example. The union of the great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0` of the `3`-sphere,
a link of two components, is not tame: it is not connected. -/
theorem not_isTame_greatCircle_union :
    ¬ IsTame ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
      {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
  fun h => not_isPreconnected_greatCircle_union h.isConnected.isPreconnected

/-- Non-example. An arc, the image in the sphere of a straight segment of Euclidean `3`-space, is
not tame: it is not a closed curve. -/
theorem not_isTame_segment (a b : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsTame (stereoInv '' segment ℝ a b) := by
  intro h
  obtain ⟨γ, hγ, hr, -⟩ := isTame_iff_exists_isEmbedding_circle.1 h
  have hmem : ∀ z, ∃ x, stereoInv x = γ z := fun z => by
    obtain ⟨x, -, hx⟩ := hr.subset ⟨z, rfl⟩
    exact ⟨x, hx⟩
  choose δ hδ using hmem
  have hst := isOpenEmbedding_stereoInv.isEmbedding
  have hδemb : Topology.IsEmbedding δ :=
    hst.of_comp_iff.1 (by rw [show stereoInv ∘ δ = γ from funext hδ]; exact hγ)
  refine range_circle_embedding_ne_segment hδemb a b ?_
  apply hst.injective.image_injective
  rw [← Set.range_comp, show stereoInv ∘ δ = γ from funext hδ]
  exact hr

/-- Non-example (a wild knot). Some simple closed curve of the sphere is not tame: an arc with a
periodic sequence of trefoils tied in it that shrink to a point, closed up by half a great
circle. -/
theorem exists_homeomorph_circle_not_isTame :
    ∃ K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nonempty (Circle ≃ₜ K) ∧ ¬ IsTame K := by
  obtain ⟨γ, hγ, hK⟩ := exists_isEmbedding_circle_not_isTame
  exact ⟨_, ⟨hγ.toHomeomorph⟩, hK⟩

/-- Property. The closed solid torus may be replaced by the open one: a set is tame exactly when
it is the core circle of an open embedding of the open solid torus `S¹ × B²`, an open regular
neighbourhood. -/
theorem isTame_iff_exists_isOpenEmbedding :
    IsTame K ↔ ∃ ν : Circle × Metric.ball (0 : ℂ) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsOpenEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K := by
  constructor
  · rintro ⟨ν, hν, rfl, hn⟩
    -- a radius `ρ` such that the solid torus of radius `ρ` is mapped into the interior of the tube
    have hopen : IsOpen (ν ⁻¹' interior (Set.range ν)) := isOpen_interior.preimage hν.continuous
    have hcore : (Set.univ : Set Circle) ×ˢ
        ({⟨0, by simp⟩} : Set (Metric.closedBall (0 : ℂ) 1)) ⊆ ν ⁻¹' interior (Set.range ν) := by
      rintro ⟨z, w⟩ ⟨-, hw⟩
      have hw' : w = ⟨0, by simp⟩ := hw
      exact subset_interior_iff_mem_nhdsSet.2 hn ⟨(z, w), by rw [hw']; rfl, rfl⟩
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hcore
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
    have hρ : 0 < min r 1 := lt_min hr one_pos
    have hρ' : ((min r 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hmem : ∀ w : Metric.ball (0 : ℂ) 1,
        ((min r 1 : ℝ) : ℂ) * (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro w
      have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith [min_le_right r 1, norm_nonneg (w : ℂ)]
    let s : Metric.ball (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 :=
      Set.codRestrict (fun w : Metric.ball (0 : ℂ) 1 => ((min r 1 : ℝ) : ℂ) * (w : ℂ)) _ hmem
    have hmul : Topology.IsOpenEmbedding fun w : Metric.ball (0 : ℂ) 1 =>
        ((min r 1 : ℝ) : ℂ) * (w : ℂ) :=
      (Homeomorph.mulLeft₀ _ hρ').isOpenEmbedding.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    have hs : Topology.IsEmbedding s := hmul.isEmbedding.codRestrict _ hmem
    have hso : IsOpenMap s := hmul.isOpenMap.codRestrict hmem
    have hsv : ∀ w, s w ∈ v := by
      intro w
      apply hrv
      have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist (((min r 1 : ℝ) : ℂ) * (w : ℂ)) 0 < r
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith [min_le_left r 1, norm_nonneg (w : ℂ)]
    refine ⟨ν ∘ Prod.map id s, ?_, ?_⟩
    · refine Topology.isOpenEmbedding_iff_isEmbedding_isOpenMap.2
        ⟨hν.comp (Topology.IsEmbedding.id.prodMap hs), fun O hO => ?_⟩
      rw [Set.image_comp]
      refine hν.isInducing.isOpen_image_of_subset_interior_range
        ((IsOpenMap.id.prodMap hso) O hO) ?_
      rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
      exact huv ⟨hu (Set.mem_univ p.1), hsv p.2⟩
    · rw [Set.image_comp]
      congr 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : (q.2 : ℂ) = 0 := hq
        show ((min r 1 : ℝ) : ℂ) * (q.2 : ℂ) = 0
        rw [hq', mul_zero]
      · intro hp
        have hp' : (p.2 : ℂ) = 0 := hp
        refine ⟨(p.1, ⟨0, by simp⟩), rfl, Prod.ext rfl (Subtype.ext ?_)⟩
        show ((min r 1 : ℝ) : ℂ) * (0 : ℂ) = (p.2 : ℂ)
        rw [hp', mul_zero]
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν ∘ halfSolidTorus, hν.isEmbedding.comp isEmbedding_halfSolidTorus, ?_, ?_⟩
    · rw [Set.image_comp, halfSolidTorus_image_core]
    · -- the image of the open solid torus of radius `1 / 2` is open and lies between
      rw [Set.range_comp]
      refine Filter.mem_of_superset
        ((hν.isOpenMap _ isOpen_halfOpenSolidTorus).mem_nhdsSet.2 (Set.image_mono fun p hp => ?_))
        (Set.image_mono subset_range_halfSolidTorus)
      have hp' : (p.2 : ℂ) = 0 := hp
      show ‖(p.2 : ℂ)‖ < 1 / 2
      rw [hp', norm_zero]
      norm_num

/-- Property (a tame knot is locally flat). Around each of its points a tame knot looks like a
straight line in space: some open embedding of `ℝ × ℂ` onto an open neighbourhood of the point
maps the line `ℝ × {0}`, and nothing else, into the knot. -/
theorem IsTame.exists_isOpenEmbedding_line (hK : IsTame K)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ K) :
    ∃ φ : ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Topology.IsOpenEmbedding φ ∧ φ (0, 0) = x ∧ φ ⁻¹' K = {p | p.2 = 0} := by
  obtain ⟨ν, hν, rfl⟩ := isTame_iff_exists_isOpenEmbedding.1 hK
  obtain ⟨⟨z₀, w₀⟩, hw₀, rfl⟩ := hx
  have hw₀' : (w₀ : ℂ) = 0 := hw₀
  -- an open arc of the circle around `z₀`, parametrised by the real line
  have hu : Topology.IsOpenEmbedding
      (fun t : ℝ => ((Homeomorph.unitBall (E := ℝ) t : Metric.ball (0 : ℝ) 1) : ℝ)) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have he : Topology.IsOpenEmbedding (fun t : ℝ =>
      z₀ * Circle.exp ((Homeomorph.unitBall (E := ℝ) t : Metric.ball (0 : ℝ) 1) : ℝ)) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_const.mul (Circle.exp.continuous.comp hu.continuous)) ?_
      ((Homeomorph.mulLeft z₀).isOpenMap.comp
        (isLocalHomeomorph_circleExp.isOpenMap.comp hu.isOpenMap))
    intro s t hst
    have hst' := mul_left_cancel hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst'
    have hs := mem_ball_zero_iff.1 (Homeomorph.unitBall (E := ℝ) s).2
    have ht := mem_ball_zero_iff.1 (Homeomorph.unitBall (E := ℝ) t).2
    rw [Real.norm_eq_abs, abs_lt] at hs ht
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt h
        nlinarith
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hu.injective hm
  refine ⟨ν ∘ Prod.map
      (fun t : ℝ => z₀ * Circle.exp ((Homeomorph.unitBall (E := ℝ) t : Metric.ball (0 : ℝ) 1) : ℝ))
      (Homeomorph.unitBall (E := ℂ)),
    hν.comp (he.prodMap Homeomorph.unitBall.isOpenEmbedding), ?_, ?_⟩
  · have h1 : (Homeomorph.unitBall (E := ℂ) 0 : Metric.ball (0 : ℂ) 1) = w₀ :=
      Subtype.ext (by rw [hw₀']; simp)
    have h2 : ((Homeomorph.unitBall (E := ℝ) 0 : Metric.ball (0 : ℝ) 1) : ℝ) = 0 := by simp
    simp only [Function.comp_apply, Prod.map_apply, h1, h2, Circle.exp_zero, mul_one]
  · ext p
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq]
    rw [hν.injective.mem_set_image]
    show ((Homeomorph.unitBall (E := ℂ) p.2 : Metric.ball (0 : ℂ) 1) : ℂ) = 0 ↔ p.2 = 0
    constructor
    · intro h
      have h3 : Homeomorph.unitBall (E := ℂ) p.2 = Homeomorph.unitBall (E := ℂ) 0 :=
        Subtype.ext (by rw [h]; simp)
      exact Homeomorph.unitBall.injective h3
    · intro h
      rw [h]
      simp

/-- Property (the exterior of a knot is bounded by a torus). A tame knot has
a tube `ν` whose open part `N = ν (S¹ × B²)` is an open neighbourhood of the knot, and the
frontier of `N` is the embedded torus `ν (S¹ × S¹)`. -/
theorem IsTame.exists_isOpen_image_frontier_eq (hK : IsTame K) :
    ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding ν ∧
      ν '' {p | (p.2 : ℂ) = 0} = K ∧ IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) ∧
      frontier (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) = ν '' {p | ‖(p.2 : ℂ)‖ = 1} := by
  obtain ⟨ν₀, hν₀, rfl⟩ := isTame_iff_exists_isOpenEmbedding.1 hK
  have hemb : Topology.IsEmbedding (ν₀ ∘ halfSolidTorus) :=
    hν₀.isEmbedding.comp isEmbedding_halfSolidTorus
  have hcl : Topology.IsClosedEmbedding (ν₀ ∘ halfSolidTorus) :=
    hemb.continuous.isClosedEmbedding hemb.injective
  have himg : halfSolidTorus '' {p | ‖(p.2 : ℂ)‖ < 1} = {q | ‖(q.2 : ℂ)‖ < 1 / 2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
      show ‖(p.2 : ℂ) / 2‖ < 1 / 2
      rw [norm_div, Complex.norm_ofNat]
      linarith
    · intro hq
      obtain ⟨p, rfl⟩ := subset_range_halfSolidTorus hq
      refine ⟨p, ?_, rfl⟩
      have hq' : ‖(p.2 : ℂ) / 2‖ < 1 / 2 := hq
      rw [norm_div, Complex.norm_ofNat] at hq'
      show ‖(p.2 : ℂ)‖ < 1
      linarith
  have hopen : IsOpen ((ν₀ ∘ halfSolidTorus) '' {p | ‖(p.2 : ℂ)‖ < 1}) := by
    rw [Set.image_comp, himg]
    exact hν₀.isOpenMap _ isOpen_halfOpenSolidTorus
  -- the open solid torus is dense in the closed one
  have hd : closure {p : Circle × Metric.closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1} = Set.univ := by
    have h1 : closure {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = Set.univ := by
      refine Set.eq_univ_of_forall fun w => ?_
      rw [closure_subtype]
      have h2 : ((↑) : Metric.closedBall (0 : ℂ) 1 → ℂ) '' {w | ‖(w : ℂ)‖ < 1} =
          Metric.ball 0 1 := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact mem_ball_zero_iff.2 hw
        · intro hx
          exact ⟨⟨x, Metric.ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
      rw [h2, closure_ball _ one_ne_zero]
      exact w.2
    have h3 := isOpenMap_snd.preimage_closure_eq_closure_preimage
      (continuous_snd (X := Circle) (Y := Metric.closedBall (0 : ℂ) 1))
      {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1}
    rw [show {p : Circle × Metric.closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1} =
      Prod.snd ⁻¹' {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} from rfl, ← h3, h1,
      Set.preimage_univ]
  refine ⟨ν₀ ∘ halfSolidTorus, hemb, ?_, hopen, ?_⟩
  · rw [Set.image_comp, halfSolidTorus_image_core]
  · rw [hopen.frontier_eq, hcl.closure_image_eq, hd, Set.image_univ]
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hx⟩
      refine ⟨p, ?_, rfl⟩
      have h1 : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
      have h2 : ¬ ‖(p.2 : ℂ)‖ < 1 := fun h => hx ⟨p, h, rfl⟩
      exact le_antisymm h1 (not_lt.1 h2)
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqp⟩
      have hqp' := hemb.injective hqp
      subst hqp'
      have hp' : ‖(q.2 : ℂ)‖ = 1 := hp
      have hq' : ‖(q.2 : ℂ)‖ < 1 := hq
      linarith

end Knot
