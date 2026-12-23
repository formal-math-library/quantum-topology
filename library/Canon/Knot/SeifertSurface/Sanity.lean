/-
Tests of Seifert surfaces of links.
-/
import Canon.Knot.SeifertSurface
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Lemmas.Knot.LatticeDiscs
import Canon.Lemmas.Knot.Flattening
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.MobiusEdge
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.SeifertModelNormal
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests of Seifert surfaces of links

* The case of a knot: the connected Seifert surfaces of a knot are its Seifert surfaces in the
  sense of `Knot.IsSeifertSurface`.
* Examples: the flat disc of the unknot; the flat annulus, a connected Seifert surface of the link
  of its two boundary circles; the `n` flat discs spanned by the trivial link with `n`
  components, a Seifert surface that is not connected for `n = 2`; the empty set for the link
  without components.
* Surfaces of positive genus: a torus with one hole spanned by the unknot, so that the unknot has
  Seifert surfaces of genus zero and of genus one; the closed Milnor fibres of the trefoil of the
  3-sphere, of genus one; no connected Seifert surface of the trefoil of `ℝ³` is a disc.
* Non-examples: a closed surface; the annulus for one of its two boundary circles; a disc that
  is too large; a punctured disc; the empty set for a link with components; the Möbius band for
  its edge, a compact connected surface that is not orientable.
* Properties: a Seifert surface contains the link, is closed, and has the link as its whole
  boundary, so that it determines the link; only the image of the link matters, not the
  directions or the numbering of its components; a connected Seifert surface of a link with `n`
  components has `n` boundary circles; every component of a Seifert surface in `ℝ³` meets the
  link; diffeomorphisms of the ambient manifold carry Seifert surfaces to Seifert surfaces.
-/

namespace Knot.SeifertSurfaceSanity

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-! ### The case of a knot -/

/-- Property.  A Seifert surface of a knot in the sense of `Knot.IsSeifertSurface`, a connected
surface with one boundary circle, is a Seifert surface of the knot seen as a link with one
component. -/
theorem isSeifertSurface_of_knot {K : Link (𝓡 3) M 1} {F : Set M}
    (h : Knot.IsSeifertSurface K F) : K.IsSeifertSurface F := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := h
  have hc : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  refine ⟨hc, h1, h2, fun p hp => ⟨g, 1, one_pos, ?_⟩⟩
  exact hg.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)

/-- Property.  A connected Seifert surface of a link with `n` components is a surface of some
genus with exactly `n` boundary circles: its boundary circles are the components of the link. -/
theorem exists_isOfType_of_isConnected {L : Link (𝓡 3) M n} {F : Set M}
    (h : L.IsSeifertSurface F) (hF : IsConnected F) : ∃ g : ℕ, Surface.IsOfType F g n 0 := by
  obtain ⟨p, hp⟩ := hF.nonempty
  obtain ⟨g, b, -, hgb⟩ := h.2.2.2 p hp
  have hgb' : Surface.IsOfType F g b 0 :=
    hgb.of_homeomorph (Homeomorph.setCongr (hF.isPreconnected.connectedComponentIn hp))
  obtain rfl := Link.boundaryCount_eq_of_isSurface h.2.1 h.2.2.1 hgb'
  exact ⟨g, hgb'⟩

/-- Property.  For a knot, the connected Seifert surfaces are exactly the Seifert surfaces in the
sense of `Knot.IsSeifertSurface`. -/
theorem isSeifertSurface_knot_iff {K : Link (𝓡 3) M 1} {F : Set M} :
    Knot.IsSeifertSurface K F ↔ K.IsSeifertSurface F ∧ IsConnected F := by
  constructor
  · intro h
    exact ⟨isSeifertSurface_of_knot h, h.isConnected⟩
  · rintro ⟨h, hF⟩
    exact ⟨exists_isOfType_of_isConnected h hF, h.2.1, h.2.2.1⟩

/-! ### Examples -/

/-- Example.  The flat unit disc `x₂ = 0`, `x₀² + x₁² ≤ 1` is a Seifert surface of the unknot of
`ℝ³`, the unit circle of the plane `x₂ = 0`. -/
theorem isSeifertSurface_unknot_disc :
    Knot.unknot.IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  refine isSeifertSurface_of_knot (IsSeifertSurface.of_isOfType isOfType_planeDisc ?_ ?_)
  · rintro p ⟨⟨hp2, hp1⟩, hpK⟩
    have hlt : p 0 ^ 2 + p 1 ^ 2 < 1 :=
      lt_of_le_of_ne hp1 fun h => hpK (mem_carrier_unknot_iff.2 ⟨h, hp2⟩)
    refine exists_chart_image_of_eq_plane
      (U := {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1})
      (isOpen_lt (by fun_prop) continuous_const) hlt ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  · intro p hp
    obtain ⟨hp1, -⟩ := mem_carrier_unknot_iff.1 hp
    refine exists_chart_image_of_eq_disc (U := Set.univ) isOpen_univ (Set.mem_univ p)
      (by rw [hp1]; exact one_ne_zero) rfl ?_
    ext x
    simp [mem_carrier_unknot_iff]

/-- The link `Knot.annulusLink` of the next tests: its two components are the circles
`t ↦ (2 cos t, 2 sin t, 0)` and `t ↦ (cos t / 2, -sin t / 2, 0)` of the plane `x₂ = 0`. -/
theorem annulusLink_apply (t : ℝ) :
    Knot.annulusLink 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0] ∧
      Knot.annulusLink 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0] :=
  ⟨annulusCurve_zero t, annulusCurve_one t⟩

/-- Example.  The flat annulus `x₂ = 0`, `1/4 ≤ x₀² + x₁² ≤ 4` is a Seifert surface of the link
formed by its two boundary circles, of radius `2` and `1/2`: a connected Seifert surface of a link
with two components. -/
theorem isSeifertSurface_annulusLink_annulus :
    Knot.annulusLink.IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧
        x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  have hT : Surface.IsOfType planeAnnulus 0 2 0 :=
    Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm
  have hc : IsCompact planeAnnulus := isCompact_iff_compactSpace.2 hT.compactSpace
  have hconn : IsConnected planeAnnulus := isConnected_iff_connectedSpace.2 hT.connectedSpace
  refine ⟨hc, fun p hp => isSurfaceAt_planeAnnulus hp,
    fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp, fun p hp => ⟨0, 2, two_pos, ?_⟩⟩
  exact hT.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)

/-- Example.  The union of the `n` flat discs of radius `1/4` of the plane `x₂ = 0` about the
points `(i, 0, 0)`, `i < n`, is a Seifert surface of the trivial link with `n` components, whose
components are the boundary circles of these discs. -/
theorem isSeifertSurface_trivialLink_discs (n : ℕ) :
    (Knot.trivialLink n).IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧
        ∃ i : Fin n, (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16} := by
  refine ⟨isCompact_latticeDiscs n, fun p hp => isSurfaceAt_latticeDiscs hp,
    fun p hp => isSurfaceWithEdgeAt_latticeDiscs hp, ?_⟩
  rintro p ⟨hp2, i, hpi⟩
  refine ⟨0, 1, one_pos, ?_⟩
  exact (isOfType_latticeDisc i).of_homeomorph
    (Homeomorph.setCongr (connectedComponentIn_latticeDiscs i ⟨hp2, hpi⟩).symm)

/-- Example.  A Seifert surface need not be connected: the two flat discs spanned by the trivial
link with two components form a Seifert surface that is not connected. -/
theorem not_isConnected_two_discs :
    ¬ IsConnected {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧
      ∃ i : Fin 2, (x 0 - (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1 / 16} :=
  fun h => not_isPreconnected_latticeDiscs_two h.isPreconnected

/-- Example.  The empty set is a Seifert surface of the link without components. -/
theorem isSeifertSurface_empty (L : Link (𝓡 3) M 0) : L.IsSeifertSurface (∅ : Set M) :=
  ⟨isCompact_empty, fun _ hp => hp.1.elim, fun _ hp => by
    rw [Link.carrier_eq_empty] at hp
    exact hp.elim, fun _ hp => hp.elim⟩

/-! ### Surfaces of positive genus -/

/-- Example.  A Seifert surface of genus one.  The surface `x₁² (7 + x₀²) = (9 - s) (s - 1)` of
`ℝ³`, where `s = 8 (1 + x₂)² + x₀²`, is a torus that meets the plane `x₂ = 0` in the unit circle.
Its part `x₂ ≤ 0`, a torus with one hole, is a Seifert surface of the unknot, of genus one with
one boundary circle: the unknot bounds the flat disc and this surface as well. -/
theorem isSeifertSurface_unknot_holedTorus :
    Knot.unknot.IsSeifertSurface
        {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 * (7 + q 0 ^ 2) -
          (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧
            q 2 ≤ 0} ∧
      Surface.IsOfType
        {q : EuclideanSpace ℝ (Fin 3) | q 1 ^ 2 * (7 + q 0 ^ 2) -
          (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧
            q 2 ≤ 0} 1 1 0 :=
  ⟨isSeifertSurface_of_knot Knot.Handcuff.isSeifertSurface_unknot_handleSurface,
    Knot.isOfType_handleSurface⟩

/-- Property.  The genus of the components is not fixed by the link: the unknot has a connected
Seifert surface of genus zero and a connected Seifert surface of genus one. -/
theorem exists_isSeifertSurface_unknot_genus_zero_one :
    (∃ F : Set (EuclideanSpace ℝ (Fin 3)),
        Knot.unknot.IsSeifertSurface F ∧ Surface.IsOfType F 0 1 0) ∧
      ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
        Knot.unknot.IsSeifertSurface F ∧ Surface.IsOfType F 1 1 0 :=
  ⟨⟨_, isSeifertSurface_unknot_disc, isOfType_planeDisc⟩,
    ⟨_, isSeifertSurface_unknot_holedTorus.1, isSeifertSurface_unknot_holedTorus.2⟩⟩

/-- The curve `Z₁³ = Z₂²` of the 3-sphere, the trefoil, in the complex coordinates
`Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`. -/
abbrev cuspCurve : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x |
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 =
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2}

/-- The closed Milnor fibre of the trefoil over the point `θ` of the unit circle: the set of
points of the 3-sphere where `Z₁³ - Z₂²` is a non-negative multiple of `θ`, in the complex
coordinates `Z₁ = √2 (x₀ + i x₁)`, `Z₂ = √2 (x₂ + i x₃)`. -/
abbrev cuspFibre (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ c : ℝ, 0 ≤ c ∧
    (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 0 + (x : EuclideanSpace ℝ (Fin 4)) 1 * Complex.I)) ^ 3 -
      (√2 * ((x : EuclideanSpace ℝ (Fin 4)) 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 * Complex.I)) ^ 2 = c * θ}

/-- Example.  A Seifert surface of genus one in the 3-sphere.  Let `K` be a knot of the 3-sphere
whose image is the trefoil `Z₁³ = Z₂²`.  For every point `θ` of the unit circle, the set where
`Z₁³ - Z₂²` is a non-negative multiple of `θ` is a Seifert surface of `K`, and it is a torus with
one boundary circle. -/
theorem isSeifertSurface_trefoil_cuspFibre
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.carrier = cuspCurve) (θ : Circle) :
    K.IsSeifertSurface (cuspFibre θ) ∧ Surface.IsOfType (cuspFibre θ) 1 1 0 := by
  have h : Int.gcd 3 2 = 1 := by decide
  have hK' : K.carrier = (Knot.torusKnot 3 2 h).carrier := by
    rw [hK, Knot.TrefoilFibre.carrier_torusKnot_three_two]
    exact Set.ext fun x => sub_eq_zero.symm
  exact ⟨isSeifertSurface_of_knot ((Knot.isSeifertSurface_congr hK').2
    (Knot.TrefoilFibre.isSeifertSurface_closedFibre h θ)), Knot.Milnor.isOfType_closedFibre θ⟩

/-- Property.  Genus zero does not suffice: no connected Seifert surface of the trefoil knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of `ℝ³` is a disc. -/
theorem not_isOfType_zero_of_isSeifertSurface_leftTrefoil
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : Knot.leftTrefoil.IsSeifertSurface F)
    (hF : IsConnected F) : ¬ Surface.IsOfType F 0 1 0 := fun h0 =>
  Knot.not_isSeifertSurface_leftTrefoil_disc ⟨F, isSeifertSurface_knot_iff.2 ⟨h, hF⟩, h0⟩

/-! ### Non-examples -/

/-- Non-example.  No component of a Seifert surface is a closed surface: the standard closed
surface of genus `g` in `ℝ³`, a compact orientable surface without boundary, is not a Seifert
surface of the link without components. -/
theorem not_isSeifertSurface_standard (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (g : ℕ) :
    ¬ L.IsSeifertSurface (Surface.standard g) := by
  intro h
  have hT : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have hconn : IsConnected (Surface.standard g) :=
    isConnected_iff_connectedSpace.2 hT.connectedSpace
  obtain ⟨p, hp⟩ := hconn.nonempty
  obtain ⟨g', b, hb, hgb⟩ := h.2.2.2 p hp
  have hgb' : Surface.IsOfType (Surface.standard g) g' b 0 :=
    hgb.of_homeomorph (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp))
  have := (hgb'.type_unique hT).2.1
  omega

/-- Non-example.  The unit sphere of `ℝ³` is not a Seifert surface of the link without
components. -/
theorem not_isSeifertSurface_sphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬ L.IsSeifertSurface (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← Surface.standard_zero_eq_sphere]
  exact not_isSeifertSurface_standard L 0

/-- Non-example.  The boundary of a Seifert surface is the link and nothing more: the flat annulus
`x₂ = 0`, `1/4 ≤ x₀² + x₁² ≤ 4` is not a Seifert surface of its outer boundary circle alone, the
first component of `Knot.annulusLink`. -/
theorem not_isSeifertSurface_annulus_outer :
    ¬ (Knot.annulusLink.component 0).IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧
        x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have hpA : (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeAnnulus := by
    refine ⟨rfl, ?_, ?_⟩ <;> norm_num
  have hpL : (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ annulusLink.carrier := by
    rw [carrier_annulusLink]
    refine ⟨rfl, Or.inr ?_⟩
    norm_num
  have hpK : (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
      (Knot.annulusLink.component 0).carrier := by
    rw [Link.carrier_component]
    rintro ⟨t, ht⟩
    have ht' : annulusCurve 0 t = !₂[1 / 2, 0, 0] := ht
    have h1 := annulusCurve_sq 0 t
    rw [ht'] at h1
    norm_num at h1
  exact (h.2.1 _ ⟨hpA, hpK⟩).not_isSurfaceWithEdgeAt hpL (isSurfaceWithEdgeAt_planeAnnulus hpL)

/-- Non-example.  The flat disc of radius two is not a Seifert surface of the unknot of `ℝ³`: the
unit circle lies in its interior and is not its boundary. -/
theorem not_isSeifertSurface_unknot_disc_two :
    ¬ Knot.unknot.IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have hp : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Knot.unknot.carrier :=
    mem_carrier_unknot_iff.2 (by simp)
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h.2.2.1 _ hp
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  have hedge : φ !₂[1, 0, 0] 1 = 0 := by
    have : φ !₂[1, 0, 0] ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
      hC ▸ Set.mem_image_of_mem φ ⟨hpφ, hp⟩
    exact this.2.2
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 0 ^ 2 + y 1 ^ 2 < 4} :=
    isOpen_lt (by fun_prop) continuous_const
  refine false_of_chart_coordPlane_halfPlane φ hpφ h1 h2 hedge 2 ?_
  filter_upwards [φ.open_source.mem_nhds hpφ,
    hopen.mem_nhds (show (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ _ by simp)]
    with y hy hy1 hy2
  have : φ y ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} :=
    hF ▸ Set.mem_image_of_mem φ ⟨hy, by simpa using hy2, le_of_lt hy1⟩
  exact this.2

/-- Non-example.  The flat unit disc with its centre removed is not a Seifert surface of the
unknot of `ℝ³`: it is not compact. -/
theorem not_isSeifertSurface_unknot_punctured_disc :
    ¬ Knot.unknot.IsSeifertSurface
      ({x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} \ {0}) := by
  intro h
  have hcl := h.1.isClosed
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      closure ({x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨(min (ε / 2) 1) • EuclideanSpace.single 0 1, ⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
    · have : min (ε / 2) 1 ≤ 1 := min_le_right _ _
      simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      norm_num
      rw [abs_of_pos hm]
      exact this
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      simp at this
      linarith
    · rw [dist_comm, dist_zero_right, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos hm, norm_one, mul_one]
      have : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
      linarith
  rw [hcl.closure_eq] at h0
  exact h0.2 rfl

/-- Non-example.  The empty set is not a Seifert surface of a link that has a component. -/
theorem not_isSeifertSurface_empty (L : Link (𝓡 3) M n) (hn : 0 < n) :
    ¬ L.IsSeifertSurface (∅ : Set M) := fun h =>
  Link.subset_of_isSurfaceWithEdgeAt h.2.2.1 (L.apply_mem_carrier ⟨0, hn⟩ 0)

/-! ### The Möbius band -/

/-- The knot `Knot.mobiusEdge` of the next test: the closed curve
`t ↦ ((2 + cos t) cos 2t, (2 + cos t) sin 2t, sin t)`.  It is the edge of the Möbius band of the
next test: the point of parameter `t` is the point of the band with `θ = 2t` and `s = 1`. -/
theorem mobiusEdge_apply (t : ℝ) :
    Knot.mobiusEdge 0 t =
        !₂[(2 + Real.cos t) * Real.cos (2 * t), (2 + Real.cos t) * Real.sin (2 * t),
          Real.sin t] ∧
      Knot.mobiusEdge 0 t = !₂[(2 + 1 * Real.cos (2 * t / 2)) * Real.cos (2 * t),
        (2 + 1 * Real.cos (2 * t / 2)) * Real.sin (2 * t), 1 * Real.sin (2 * t / 2)] := by
  refine ⟨rfl, ?_⟩
  have h : 2 * t / 2 = t := by ring
  rw [h, one_mul, one_mul]
  rfl

/-- The Möbius band of the next test is compact and connected, as a Seifert surface of a knot
has to be. -/
theorem isCompact_isConnected_mobiusBand :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∃ θ s : ℝ, |s| ≤ 1 ∧
        x = !₂[(2 + s * Real.cos (θ / 2)) * Real.cos θ, (2 + s * Real.cos (θ / 2)) * Real.sin θ,
          s * Real.sin (θ / 2)]} ∧
      IsConnected {x : EuclideanSpace ℝ (Fin 3) | ∃ θ s : ℝ, |s| ≤ 1 ∧
        x = !₂[(2 + s * Real.cos (θ / 2)) * Real.cos θ, (2 + s * Real.cos (θ / 2)) * Real.sin θ,
          s * Real.sin (θ / 2)]} :=
  ⟨Knot.isCompact_mobiusBand, Knot.isConnected_mobiusBand⟩

/-- Non-example.  A Seifert surface is orientable: the Möbius band
`((2 + s cos (θ / 2)) cos θ, (2 + s cos (θ / 2)) sin θ, s sin (θ / 2))`, `|s| ≤ 1`, of `ℝ³` is not
a Seifert surface of its edge.  The boundary circle of an orientable surface with one boundary
circle is trivial in the first homology of the surface, and of every set that contains the
surface; but the edge of the band runs twice around the axis `x₀ = x₁ = 0`, which the band does
not meet. -/
theorem not_isSeifertSurface_mobiusBand :
    ¬ Knot.mobiusEdge.IsSeifertSurface
      {x : EuclideanSpace ℝ (Fin 3) | ∃ θ s : ℝ, |s| ≤ 1 ∧
        x = !₂[(2 + s * Real.cos (θ / 2)) * Real.cos θ, (2 + s * Real.cos (θ / 2)) * Real.sin θ,
          s * Real.sin (θ / 2)]} := fun h =>
  Knot.not_isSeifertSurface_mobiusBand
    (isSeifertSurface_knot_iff.2 ⟨h, Knot.isConnected_mobiusBand⟩)

/-! ### Properties -/

/-- Property.  A Seifert surface contains the link. -/
theorem carrier_subset {L : Link (𝓡 3) M n} {F : Set M} (h : L.IsSeifertSurface F) :
    L.carrier ⊆ F :=
  Link.subset_of_isSurfaceWithEdgeAt h.2.2.1

/-- Property.  A Seifert surface is a closed subset of a Hausdorff 3-manifold. -/
theorem isClosed [T2Space M] {L : Link (𝓡 3) M n} {F : Set M} (h : L.IsSeifertSurface F) :
    IsClosed F :=
  h.1.isClosed

/-- Property.  The boundary of a Seifert surface is the link: the link is the set of points of
the surface `F` near which `F` is not a smooth surface without boundary. -/
theorem carrier_eq_setOf {L : Link (𝓡 3) M n} {F : Set M} (h : L.IsSeifertSurface F) :
    L.carrier = {p | p ∈ F ∧ ¬ IsSurfaceAt F p} :=
  Link.carrier_eq_setOf_not_isSurfaceAt h.2.1 h.2.2.1

/-- Property.  A Seifert surface determines the link: two links with a common Seifert surface,
with any numbers of components, have the same image. -/
theorem carrier_eq_of_isSeifertSurface {m : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M m}
    {F : Set M} (h : L.IsSeifertSurface F) (h' : L'.IsSeifertSurface F) :
    L.carrier = L'.carrier := by
  rw [carrier_eq_setOf h, carrier_eq_setOf h']

/-- Property.  Only the image of the link is used: links with the same image have the same
Seifert surfaces. -/
theorem isSeifertSurface_congr {m : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M m}
    (hc : L.carrier = L'.carrier) {F : Set M} :
    L.IsSeifertSurface F ↔ L'.IsSeifertSurface F := by
  unfold Link.IsSeifertSurface
  rw [hc]

/-- Property.  No orientation of the boundary is used: reversing the direction of some components
of the link does not change its Seifert surfaces. -/
theorem isSeifertSurface_reorient_iff (L : Link (𝓡 3) M n) (ε : Fin n → Bool) {F : Set M} :
    (L.reorient ε).IsSeifertSurface F ↔ L.IsSeifertSurface F :=
  isSeifertSurface_congr (Link.carrier_reorient L ε)

/-- Property.  Renumbering the components of the link does not change its Seifert surfaces. -/
theorem isSeifertSurface_reindex_iff (L : Link (𝓡 3) M n) (σ : Equiv.Perm (Fin n)) {F : Set M} :
    (L.reindex σ).IsSeifertSurface F ↔ L.IsSeifertSurface F :=
  isSeifertSurface_congr (Link.carrier_reindex L σ)

/-- Property.  Every connected component of a Seifert surface in `ℝ³` contains a point of the
link: a component that misses the link would be a closed surface. -/
theorem nonempty_connectedComponentIn_inter_carrier
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsSeifertSurface F) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    (connectedComponentIn F p ∩ L.carrier).Nonempty := by
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  obtain ⟨g, b, hb, hT⟩ := h.2.2.2 p hp
  have hplanar : ∀ x : connectedComponentIn F p, Surface.IsPlanarAt x := by
    intro x
    have hxL : (x : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier := fun hx =>
      (Set.eq_empty_iff_forall_notMem.1 hcon x) ⟨x.2, hx⟩
    have hxF : (x : EuclideanSpace ℝ (Fin 3)) ∈ F := connectedComponentIn_subset F p x.2
    exact ((h.2.1 x ⟨hxF, hxL⟩).connectedComponentIn x.2).isPlanarAt
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hT
  have key := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph
    (M := Surface.standard g) D (P : Set (Surface.standard g))
    (fun x => Surface.StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e
  have hempty : IsEmpty (ConnectedComponents
      {x : connectedComponentIn F p // ¬ Surface.IsPlanarAt x}) :=
    ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
      exact x.2 (hplanar x.1)⟩
  rw [Nat.card_of_isEmpty] at key
  omega

/-- Property.  A diffeomorphism of the ambient manifolds carries a Seifert surface of a link to a
Seifert surface of the image of the link. -/
theorem isSeifertSurface_mapDiffeo {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M] [T2Space M']
    [IsManifold (𝓡 3) ∞ M']
    (L : Link (𝓡 3) M n) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') {F : Set M} (h : L.IsSeifertSurface F) :
    (L.mapDiffeo Φ).IsSeifertSurface (Φ '' F) := by
  obtain ⟨hc, h1, h2, h3⟩ := h
  refine ⟨hc.image Φ.continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    refine (h1 x ⟨hx, fun hxL => hx' ?_⟩).image Φ le_rfl
    rw [Link.carrier_mapDiffeo]
    exact Set.mem_image_of_mem _ hxL
  · rw [Link.carrier_mapDiffeo]
    rintro _ ⟨x, hx, rfl⟩
    exact (h2 x hx).image Φ le_rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, b, hb, hT⟩ := h3 x hx
    refine ⟨g, b, hb, ?_⟩
    have hC : Φ '' connectedComponentIn F x = connectedComponentIn (Φ '' F) (Φ x) :=
      Φ.toHomeomorph.image_connectedComponentIn hx
    exact hT.of_homeomorph
      ((Φ.toHomeomorph.image (connectedComponentIn F x)).trans (Homeomorph.setCongr hC))

end Knot.SeifertSurfaceSanity
