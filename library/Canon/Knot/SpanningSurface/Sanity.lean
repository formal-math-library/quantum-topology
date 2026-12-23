/-
Tests of spanning surfaces and of their push-ins into the 4-ball.
-/
import Canon.Knot.SpanningSurface
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.PlaneDiscPush
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Knot.CreasedDisc
import Canon.Lemmas.Knot.EmptyLinkSeifert
import Canon.Lemmas.Knot.Flattening
import Canon.Lemmas.Knot.LatticeDiscs
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.RadialPush
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Tests of spanning surfaces

* Examples: the flat disc spans the unknot, the flat annulus its two circles, the band with one
  full twist the Hopf link, and the band with half a twist its boundary knot.  The last surface
  has no continuous unit normal field, so a spanning surface need not be orientable.
* Two separate discs span the trivial link of two components: a spanning surface may have
  several components.
* Seifert surfaces, of knots in any 3-manifold and oriented ones of links in `ℝ³`, are spanning
  surfaces.
* Failures: the disc with a separate sphere (a component without boundary), the punctured disc (not compact), the disc with a
  ball at its centre (not a surface), the disc of radius two for the annulus link (a component of
  the link is inside it), the empty set for a link with a component, and the round sphere (no
  boundary).
* Properties: a spanning surface contains its link and determines it as the set of points where
  it is not a surface without boundary.
* Push-ins: the disc pushed in by the depth `(1 - |x|²) / 2` is one; every push-in lies in the
  closed ball without its centre and meets the sphere exactly in the image of the link; it is
  compact, its radius being a smooth function of the point of the surface below it; the disc
  in the sphere is not a push-in, nor is the disc pushed in by the depth `(1 - |x|²)² / 4`, which
  is tangent to the sphere along the knot.
-/

namespace Knot

namespace SpanningSurfaceSanity

open scoped Manifold ContDiff Topology

/-! ### Examples -/

/-- The flat disc spans the unknot. -/
theorem isSpanningSurface_planeDisc : Link.IsSpanningSurface unknot planeDisc := by
  have hK := carrier_unknot
  have : CompactSpace planeDisc := planeDisc_isOfType.compactSpace
  have hc : IsConnected planeDisc := convex_planeDisc.isConnected ⟨0, zero_mem_planeDisc⟩
  refine ⟨isCompact_iff_compactSpace.2 this, Link.component_inter_nonempty
      hc.isPreconnected (fun x hx => ?_) ⟨_, unknot.apply_mem_carrier 0 0⟩,
    fun p hp => isSurfaceAt_planeDisc (by rwa [hK] at hp), fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_carrier_unknot_iff.1 hx
    exact ⟨h2, h1.le⟩
  rw [hK] at hp ⊢
  exact isSurfaceWithEdgeAt_planeDisc hp

/-- The flat annulus spans the link of its two circles. -/
theorem isSpanningSurface_planeAnnulus : Link.IsSpanningSurface annulusLink planeAnnulus := by
  have h := Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm
  have hc : IsConnected planeAnnulus := isConnected_iff_connectedSpace.2 h.connectedSpace
  exact ⟨isCompact_iff_compactSpace.2 h.compactSpace,
    Link.component_inter_nonempty hc.isPreconnected
      (Link.subset_of_isSurfaceWithEdgeAt fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp)
      ⟨_, annulusLink.apply_mem_carrier 0 0⟩,
    fun p hp => isSurfaceAt_planeAnnulus hp, fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp⟩

/-- The band with one full twist spans the Hopf link of its two edges. -/
theorem isSpanningSurface_twistedBand : Link.IsSpanningSurface bandLink twistedBand := by
  have h := Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm
  have hc : IsConnected twistedBand := isConnected_iff_connectedSpace.2 h.connectedSpace
  refine ⟨isCompact_iff_compactSpace.2 h.compactSpace,
    Link.component_inter_nonempty hc.isPreconnected ?_ ⟨_, bandLink.apply_mem_carrier 0 0⟩,
    ?_, ?_⟩ <;> rw [carrier_bandLink]
  · exact fun p hp => hp.1
  · exact fun p hp => isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · exact fun p hp => isSurfaceWithEdgeAt_twistedBand hp.1 hp.2

/-- The band with half a twist spans its boundary knot. -/
theorem isSpanningSurface_halfTwistBand :
    Link.IsSpanningSurface halfTwistKnot halfTwistBand := by
  refine ⟨isCompact_isConnected_halfTwistBand.1,
    Link.component_inter_nonempty isCompact_isConnected_halfTwistBand.2.isPreconnected ?_
      ⟨_, halfTwistKnot.apply_mem_carrier 0 0⟩, ?_, ?_⟩ <;>
    rw [carrier_halfTwistKnot]
  · exact fun p hp => hp.1
  · exact fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · exact fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2

/-- A spanning surface need not be orientable: one of a knot of `ℝ³` has no continuous field of
unit vectors normal to it. -/
theorem exists_isSpanningSurface_no_normal :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsSpanningSurface F ∧
        ¬ ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContinuousOn ν F ∧
          (∀ p ∈ F, ‖ν p‖ = 1) ∧
          ∀ p ∈ F, ∀ w ∈ tangentConeAt ℝ F p, inner ℝ (ν p) w = 0 :=
  ⟨_, _, isSpanningSurface_halfTwistBand, not_exists_normal_halfTwistBand⟩

/-- A Seifert surface of a knot in any 3-manifold is a spanning surface. -/
theorem isSpanningSurface_of_isSeifertSurface {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) : K.IsSpanningSurface F := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := h
  exact ⟨isCompact_iff_compactSpace.2 hg.compactSpace,
    Link.component_inter_nonempty (isConnected_iff_connectedSpace.2 hg.connectedSpace).isPreconnected
      (Link.subset_of_isSurfaceWithEdgeAt h2) ⟨_, K.apply_mem_carrier 0 0⟩, h1, h2⟩

/-- An oriented Seifert surface of a link in `ℝ³` with at least one component is a spanning
surface. -/
theorem isSpanningSurface_of_isOrientedSurface {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) : L.IsSpanningSurface F := by
  obtain ⟨⟨g, hg⟩, h1, h2, -⟩ := h
  exact ⟨isCompact_iff_compactSpace.2 hg.compactSpace,
    Link.component_inter_nonempty (isConnected_iff_connectedSpace.2 hg.connectedSpace).isPreconnected
      (Link.subset_of_isSurfaceWithEdgeAt h2) ⟨_, L.apply_mem_carrier ⟨0, hn⟩ 0⟩, h1, h2⟩

/-- Two separate discs span the trivial link of two components, though they are not connected. -/
theorem isSpanningSurface_latticeDiscs :
    (trivialLink 2).IsSpanningSurface (latticeDiscs 2) ∧ ¬ IsConnected (latticeDiscs 2) := by
  refine ⟨⟨isCompact_latticeDiscs 2, fun p hp => ?_,
    fun _ hp => isSurfaceAt_latticeDiscs hp, fun _ hp => isSurfaceWithEdgeAt_latticeDiscs hp⟩,
    fun h => not_isPreconnected_latticeDiscs_two h.isPreconnected⟩
  obtain ⟨hp2, i, hi⟩ := hp
  rw [connectedComponentIn_latticeDiscs i ⟨hp2, hi⟩]
  refine ⟨!₂[(i : ℝ) + 1 / 4, 0, 0], ⟨rfl, ?_⟩, ?_⟩
  · simp
    norm_num
  · rw [carrier_trivialLink_eq]
    exact ⟨rfl, i, by simp; norm_num⟩

/-! ### Failures -/

/-- The empty surface has no component, so it spans the link with no component, and no other. -/
theorem isSpanningSurface_empty_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Link (𝓡 3) M n) :
    L.IsSpanningSurface (∅ : Set M) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact Link.subset_of_isSurfaceWithEdgeAt h.2.2.2
      (L.apply_mem_carrier ⟨0, Nat.pos_of_ne_zero hn⟩ 0)
  · rintro rfl
    exact ⟨isCompact_empty, fun _ hp => hp.elim, fun _ hp => hp.1.elim,
      fun _ hp => absurd hp (by simp [Link.carrier_eq_empty])⟩

/-- The only spanning surface of the link with no component is the empty one. -/
theorem eq_empty_of_isSpanningSurface_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Link (𝓡 3) M 0} {F : Set M}
    (h : L.IsSpanningSurface F) : F = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, -, hy⟩ := h.2.1 x hx
  exact absurd hy (by simp [Link.carrier_eq_empty])

/-- The round sphere is a compact connected surface without boundary, and spans no link: it is not
a spanning surface of the empty link. -/
theorem sphere_not_isSpanningSurface_trivialLink_zero :
    IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsSurfaceAt (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) ∧
      ¬ (trivialLink 0).IsSpanningSurface (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨isCompact_sphere _ _, isConnected_sphere ?_ _ zero_le_one,
    fun p hp => isSurfaceAt_sphere hp, fun h => ?_⟩
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  · exact (NormedSpace.sphere_nonempty.2 zero_le_one).ne_empty
      (eq_empty_of_isSpanningSurface_zero h)

/-- The flat disc together with a separate sphere does not span the unknot: the sphere is a
component without boundary. -/
theorem not_isSpanningSurface_disc_union_sphere :
    ¬ Link.IsSpanningSurface unknot
      (planeDisc ∪ Metric.sphere (EuclideanSpace.single (2 : Fin 3) (3 : ℝ)) 1) := by
  intro h
  set F := planeDisc ∪ Metric.sphere (EuclideanSpace.single (2 : Fin 3) (3 : ℝ)) 1 with hF
  set q := EuclideanSpace.single (2 : Fin 3) (4 : ℝ) with hq
  have hqF : q ∈ F := Or.inr (by
    rw [hq, mem_sphere_iff_norm, ← PiLp.single_sub, EuclideanSpace.norm_single]
    norm_num)
  obtain ⟨k, hk, hkK⟩ := h.2.1 q hqF
  have hcov : connectedComponentIn F q ⊆ {x | x 2 < 1} ∪ {x | 1 < x 2} := fun x hx => by
    rcases connectedComponentIn_subset F q hx with hd | hs
    · exact Or.inl (show x 2 < 1 by rw [hd.1]; norm_num)
    · refine Or.inr ?_
      have hn := EuclideanSpace.norm_sq_eq (x - EuclideanSpace.single (2 : Fin 3) (3 : ℝ))
      rw [mem_sphere_iff_norm.1 hs] at hn
      simp [Fin.sum_univ_three] at hn
      show 1 < x 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_connectedComponentIn _ _
    (isOpen_lt (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) (g := fun _ => (1 : ℝ))
      (by fun_prop) continuous_const)
    (isOpen_lt (f := fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) (g := fun x => x 2)
      continuous_const (by fun_prop)) hcov
    ⟨k, hk, show k 2 < 1 by rw [(mem_carrier_unknot_iff.1 hkK).2]; norm_num⟩
    ⟨q, mem_connectedComponentIn hqF, show 1 < q 2 by simp [hq]⟩
  exact lt_asymm hz1.out hz2.out

/-- The disc without its centre does not span the unknot. -/
theorem not_isSpanningSurface_punctured :
    ¬ Link.IsSpanningSurface unknot (planeDisc \ {0}) := by
  intro h
  have hcl := h.1.isClosed
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (planeDisc \ {0}) := by
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun s => s • unknotCurve 0) ?_ ?_
    · simpa using ((Filter.tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).smul_const (unknotCurve 0)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      refine ⟨⟨by simp [unknotCurve], ?_⟩, ?_⟩
      · simp [unknotCurve]
        exact abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩
      · intro e
        have : s * 1 = 0 := by
          simpa [unknotCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
        linarith [hs.1]
  rw [hcl.closure_eq] at h0
  exact h0.2 rfl

/-- The disc with a solid ball around its centre does not span the unknot. -/
theorem not_isSpanningSurface_disc_union_ball :
    ¬ Link.IsSpanningSurface unknot (planeDisc ∪ Metric.closedBall 0 (1 / 2)) := by
  intro h
  have h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∉ unknot.carrier := by
    rw [mem_carrier_unknot_iff]; simp
  obtain ⟨φ, -, h0φ, hF⟩ := h.2.2.1 0 ⟨Or.inl zero_mem_planeDisc, h0K⟩
  have hopen : IsOpen (φ '' (φ.source ∩ Metric.ball 0 (1 / 2))) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter Metric.isOpen_ball) Set.inter_subset_left
  have hsub : φ '' (φ.source ∩ Metric.ball 0 (1 / 2)) ⊆
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact (hF ▸ Set.mem_image_of_mem φ
      ⟨hx, Or.inr (Metric.ball_subset_closedBall hxb)⟩ : φ x ∈ φ.target ∩ _).2
  have hmem : φ 0 ∈ φ '' (φ.source ∩ Metric.ball 0 (1 / 2)) :=
    ⟨0, ⟨h0φ, Metric.mem_ball_self (by norm_num)⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  have h1 : φ 0 0 = 0 := hsub hmem
  have h2 : (φ 0 + (r / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 :=
    hsub (hball (by simp [norm_smul, abs_of_pos hr]; linarith))
  simp [h1] at h2
  linarith

/-- The disc of radius two does not span the link of the circles of radii `2` and `1/2`: the
inner circle is not on its edge. -/
theorem not_isSpanningSurface_annulusLink_disc_two :
    ¬ annulusLink.IsSpanningSurface
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} := by
  intro h
  have hp : (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ annulusLink.carrier := by
    rw [Link.mem_carrier]
    refine ⟨1, 0, ?_⟩
    rw [annulusLink_apply, annulusCurve_one]
    simp
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h.2.2.2 _ hp
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  have hedge : φ !₂[1 / 2, 0, 0] 1 = 0 :=
    (hC ▸ Set.mem_image_of_mem φ ⟨hpφ, hp⟩ : φ !₂[1 / 2, 0, 0] ∈
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}).2.2
  refine false_of_chart_coordPlane_halfPlane φ hpφ h1 h2 hedge 2 ?_
  filter_upwards [φ.open_source.mem_nhds hpφ,
    (isOpen_lt (f := fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2) (g := fun _ => 4)
      (by fun_prop) continuous_const).mem_nhds
      (show (!₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ _ by norm_num)]
    with y hy hy1 hy2
  exact (hF ▸ Set.mem_image_of_mem φ ⟨hy, by simpa using hy2, le_of_lt hy1⟩ :
    φ y ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}).2

/-- A spanning surface is smooth: the disc with a pyramid on it, a topological disc bounded by
the unknot, does not span it. -/
theorem not_isSpanningSurface_creasedDisc :
    ¬ Link.IsSpanningSurface unknot {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = max 0 (1 / 2 - |x 0| - |x 1|) ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  intro h
  refine not_isSurfaceAt_creasedDisc_apex (h.2.2.1 _ ⟨⟨by simp, by simp⟩, ?_⟩)
  rw [mem_carrier_unknot_iff]
  simp

/-- The round sphere does not span the unknot on it: the knot is not its boundary. -/
theorem not_isSpanningSurface_sphere_unknot :
    ¬ Link.IsSpanningSurface unknot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have hp : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unknot.carrier :=
    mem_carrier_unknot_iff.2 (by simp)
  rw [(Link.carrier_eq_setOf_not_isSurfaceAt h.2.2.1 h.2.2.2)] at hp
  exact hp.2 (isSurfaceAt_sphere hp.1)

/-! ### Properties -/

/-- A spanning surface contains its link, and the link is the set of its points near which it is
not a surface without boundary. -/
theorem carrier_eq_setOf {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} {F : Set M}
    (h : L.IsSpanningSurface F) :
    L.carrier ⊆ F ∧ L.carrier = {p | p ∈ F ∧ ¬ IsSurfaceAt F p} :=
  ⟨Link.subset_of_isSurfaceWithEdgeAt h.2.2.2,
    Link.carrier_eq_setOf_not_isSurfaceAt h.2.2.1 h.2.2.2⟩

/-- The direction of the link plays no part: links with the same carrier have the same spanning
surfaces. -/
theorem isSpanningSurface_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n m : ℕ} {L : Link (𝓡 3) M n}
    {L' : Link (𝓡 3) M m} (hc : L.carrier = L'.carrier) (F : Set M) :
    L.IsSpanningSurface F ↔ L'.IsSpanningSurface F := by
  simp only [Link.IsSpanningSurface, hc]

/-! ### Push-ins -/

/-- The flat disc pushed in by the depth `(1 - |x|²) / 2` is a push-in. -/
theorem isPushedIn_planeDisc :
    Link.IsPushedIn unknot planeDisc
      ((fun x => ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2) •
        (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc) := by
  refine ⟨discDepth, contDiff_discDepth, fun p => discDepth_eq_zero,
    fun p => discDepth_mem_Ioo, fun i t w hw hne => ?_, ?_⟩
  · rw [unknot_apply] at hw ⊢
    rw [fderiv_discDepth_unknotCurve]
    linarith [planeDisc_cone_strict hw hne]
  · refine Set.image_congr fun x _ => ?_
    congr 1
    unfold discDepth
    ring

/-- A push-in lies in the closed unit ball, misses its centre, and meets the unit sphere exactly
in the image of the link. -/
theorem isPushedIn_subset {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {F' : Set (EuclideanSpace ℝ (Fin 4))}
    (hL : L.carrier ⊆ F) (h : L.IsPushedIn F F') :
    F' ⊆ Metric.closedBall 0 1 \ {0} ∧
      F' ∩ Metric.sphere 0 1 = (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' L.carrier := by
  obtain ⟨f, -, hz, hio, -, rfl⟩ := h
  have hf : ∀ p ∈ F, 0 ≤ f p ∧ f p < 1 := fun p hp => by
    by_cases hc : p ∈ L.carrier
    · rw [hz p hc]; norm_num
    · exact ⟨(hio p ⟨hp, hc⟩).1.le, (hio p ⟨hp, hc⟩).2⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hn := norm_smul_stereoInv (hf p hp).2.le p
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hn]; linarith [hf p hp]), fun h0 => ?_⟩
    have h0' : (1 - f p) • (stereoInv p : EuclideanSpace ℝ (Fin 4)) = 0 := h0
    rw [h0', norm_zero] at hn
    linarith [(hf p hp).2]
  · ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hs⟩
      rw [mem_sphere_zero_iff_norm, norm_smul_stereoInv (hf p hp).2.le] at hs
      have hc : p ∈ L.carrier := by
        by_contra hc
        linarith [(hio p ⟨hp, hc⟩).1]
      exact ⟨p, hc, by simp [hz p hc]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hL hp, by simp [hz p hp]⟩, (stereoInv p).2⟩

/-- A push-in of a compact surface is compact, and its points lie over those of the surface at
radii given by a smooth positive function. -/
theorem isPushedIn_isCompact_and_exists_radius {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {F' : Set (EuclideanSpace ℝ (Fin 4))} (hF : IsCompact F) (h : L.IsPushedIn F F') :
    IsCompact F' ∧ ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ F, 0 < g x ∧ g x • (stereoInv x : EuclideanSpace ℝ (Fin 4)) ∈ F' := by
  obtain ⟨f, hf, hz, hio, -, rfl⟩ := h
  refine ⟨hF.image ((continuous_const.sub hf.continuous).smul
    (continuous_subtype_val.comp continuous_stereoInv)),
    fun x => 1 - f x, contDiff_const.sub hf, fun x hx => ⟨?_, x, hx, rfl⟩⟩
  show 0 < 1 - f x
  by_cases hc : x ∈ L.carrier
  · rw [hz x hc]; norm_num
  · linarith [(hio x ⟨hx, hc⟩).2]

/-- The disc inside the sphere is not a push-in of the disc. -/
theorem not_isPushedIn_sphere :
    ¬ Link.IsPushedIn unknot planeDisc
      ((fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc) := by
  intro h
  obtain ⟨f, -, hz, hio, -, he⟩ := h
  obtain ⟨p, hp, hpe⟩ : (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) ∈
      (fun x => (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc :=
    he ▸ ⟨0, zero_mem_planeDisc, rfl⟩
  have hn := congrArg norm hpe
  rw [norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv p).2,
    mem_sphere_zero_iff_norm.1 (stereoInv 0).2, Real.norm_eq_abs, mul_one] at hn
  by_cases hc : p ∈ unknot.carrier
  · have : f p = 0 ∧ p = 0 := by
      refine eq_of_smul_stereoInv_eq ?_ zero_lt_one (by simpa using hpe)
      rw [hz p hc]
      exact zero_lt_one
    exact absurd (this.2 ▸ hc) (by rw [mem_carrier_unknot_iff]; simp)
  · obtain ⟨h0, h1⟩ := hio p ⟨hp, hc⟩
    rw [abs_of_pos (by linarith)] at hn
    linarith

/-- The disc pushed in by the depth `(1 - |x|²)² / 4` is tangent to the sphere along the knot,
and is not a push-in. -/
theorem not_isPushedIn_tangent :
    ¬ Link.IsPushedIn unknot planeDisc
      ((fun x => (1 - (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) ^ 2 / 4) •
        (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc) := by
  rintro ⟨f, hf, hz, hio, hd, he⟩
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => discDepth x ^ 2 with hgdef
  have hfg : ∀ x ∈ planeDisc, f x = g x := fun x hx => by
    obtain ⟨y, hy, hye⟩ : (1 - g x) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) ∈
        (fun x => (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc := by
      rw [← he]
      exact ⟨x, hx, by simp only [hgdef, discDepth]; ring_nf⟩
    have hlt : ∀ z ∈ planeDisc, f z < 1 ∧ g z < 1 := fun z hz' => by
      by_cases hc : z ∈ unknot.carrier
      · rw [hgdef, hz z hc]
        simp [discDepth_eq_zero hc]
      · refine ⟨(hio z ⟨hz', hc⟩).2, ?_⟩
        have := discDepth_mem_Ioo ⟨hz', hc⟩
        simp only [hgdef]
        nlinarith
    obtain ⟨e1, e2⟩ := eq_of_smul_stereoInv_eq (hlt y hy).1 (hlt x hx).2 hye
    rw [← e2]
    exact e2 ▸ e1
  have hdf := hd 0 0 (-unknotCurve 0) (neg_unknotCurve_mem_cone 0)
    (fun c => neg_unknotCurve_ne_smul 0 0 c)
  rw [unknot_apply] at hdf
  set u := unknotCurve 0
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => u + s • (-u)
  have hγ : HasDerivWithinAt γ (-u) (Set.Icc 0 1) 0 := by
    simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add u).hasDerivWithinAt
  have hγm : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ planeDisc := fun s hs => by
    have := convex_planeDisc.add_smul_sub_mem (unknotCurve_mem_planeDisc 0) zero_mem_planeDisc hs
    simpa [γ, u] using this
  have e1 : HasDerivWithinAt (f ∘ γ) (fderiv ℝ f u (-u)) (Set.Icc 0 1) 0 :=
    HasFDerivAt.comp_hasDerivWithinAt_of_eq 0 ((hf.differentiable (by simp)) u).hasFDerivAt hγ
      (by simp [γ])
  have e2 : HasDerivWithinAt (g ∘ γ) 0 (Set.Icc 0 1) 0 := by
    have h' := ((contDiff_discDepth.differentiable (by simp)) u).hasFDerivAt.pow 2
    rw [show discDepth u = 0 from discDepth_eq_zero (unknot.apply_mem_carrier 0 0)] at h'
    simpa using HasFDerivAt.comp_hasDerivWithinAt_of_eq 0 h' hγ (by simp [γ])
  have e3 := e1.congr (f₁ := g ∘ γ) (fun s hs => (hfg _ (hγm s hs)).symm)
    ((hfg _ (hγm 0 ⟨le_rfl, zero_le_one⟩)).symm)
  have := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩) e3 e2
  linarith

/-- A push-in is a smoothly embedded copy of the surface: it is the image of `F` under a smooth
map of `ℝ³` with injective differential that has a smooth left inverse along it. -/
theorem isPushedIn_isEmbedded {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {F' : Set (EuclideanSpace ℝ (Fin 4))}
    (h : L.IsPushedIn F F') :
    ∃ (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (Q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ P ∧ F' = P '' F ∧
        ∀ x ∈ F, Q (P x) = x ∧ ContDiffAt ℝ ∞ Q (P x) ∧ Function.Injective (fderiv ℝ P x) := by
  obtain ⟨f, hf, hz, hio, -, rfl⟩ := h
  refine ⟨_, fun y => stereoProj (‖y‖⁻¹ • y),
    (contDiff_const.sub hf).smul contDiff_coe_stereoInv, rfl, fun x hx => ?_⟩
  have hpos : ∀ x ∈ F, 0 < 1 - f x := fun x hx => by
    by_cases hc : x ∈ L.carrier
    · rw [hz x hc]; norm_num
    · linarith [(hio x ⟨hx, hc⟩).2]
  refine ⟨stereoProj_normalize_smul_stereoInv (hpos x hx) x,
    contDiffAt_stereoProj_normalize (hpos x hx) x, ?_⟩
  set P := fun x => (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))
  set Q := fun y : EuclideanSpace ℝ (Fin 4) => stereoProj (‖y‖⁻¹ • y)
  have hev : Q ∘ P =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset ((isOpen_lt continuous_const
      (continuous_const.sub hf.continuous)).mem_nhds (hpos x hx))
      fun y hy => stereoProj_normalize_smul_stereoInv hy y
  have hc := ((contDiffAt_stereoProj_normalize (hpos x hx) x).differentiableAt
    (by simp)).hasFDerivAt.comp x
    ((((contDiff_const.sub hf).smul contDiff_coe_stereoInv).differentiable (by simp) x).hasFDerivAt)
  exact Function.LeftInverse.injective (g := fderiv ℝ Q (P x)) fun u =>
    DFunLike.congr_fun (hc.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hev)) u

/-- The depth does not matter: two push-ins of a surface are joined by a smooth isotopy through
push-ins that fixes the link. -/
theorem isPushedIn_isotopic {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 4))}
    (h₀ : L.IsPushedIn F F₀) (h₁ : L.IsPushedIn F F₁) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H p.1 p.2) ∧
      H 0 '' F = F₀ ∧ H 1 '' F = F₁ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, L.IsPushedIn F (H s '' F) ∧ Set.InjOn (H s) F ∧
        ∀ x ∈ L.carrier, H s x = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨f, hf, hz, hio, hd, rfl⟩ := h₀
  obtain ⟨g, hg, gz, gio, gd, rfl⟩ := h₁
  refine ⟨fun s x => (1 - ((1 - s) * f x + s * g x)) • (stereoInv x : EuclideanSpace ℝ (Fin 4)),
    ?_, by simp, by simp, fun s hs => ?_⟩
  · exact ((contDiff_const.sub (((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
      (contDiff_fst.mul (hg.comp contDiff_snd))))).smul (contDiff_coe_stereoInv.comp contDiff_snd)
  have hlt : ∀ x ∈ F \ L.carrier,
      0 < (1 - s) * f x + s * g x ∧ (1 - s) * f x + s * g x < 1 := fun x hx => by
    obtain ⟨a, b⟩ := hio x hx
    obtain ⟨c, d⟩ := gio x hx
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simp [a, b]
    · constructor <;> nlinarith [mul_pos h0 c, mul_nonneg (sub_nonneg.2 hs.2) a.le,
        mul_lt_mul_of_pos_left d h0, mul_le_mul_of_nonneg_left b.le (sub_nonneg.2 hs.2)]
  refine ⟨⟨fun x => (1 - s) * f x + s * g x,
    (contDiff_const.mul hf).add (contDiff_const.mul hg),
    fun x hx => by simp [hz x hx, gz x hx], hlt, fun i t w hw hne => ?_, rfl⟩, ?_,
    fun x hx => by simp [hz x hx, gz x hx]⟩
  · have df := (hf.differentiable (by simp) (L i t)).hasFDerivAt
    have dg := (hg.differentiable (by simp) (L i t)).hasFDerivAt
    have hh : HasFDerivAt (fun x => (1 - s) * f x + s * g x) _ (L i t) :=
      (df.const_mul (1 - s)).add (dg.const_mul s)
    rw [hh.fderiv]
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simpa using hd i t w hw hne
    · simpa using add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hd i t w hw hne).le)
        (mul_pos h0 (gd i t w hw hne))
  · intro x hx y hy he
    have hb : ∀ z ∈ F, (1 - s) * f z + s * g z < 1 := fun z hz' => by
      by_cases hc : z ∈ L.carrier
      · simp [hz z hc, gz z hc]
      · exact (hlt z ⟨hz', hc⟩).2
    exact (eq_of_smul_stereoInv_eq (hb x hx) (hb y hy) he).2

end SpanningSurfaceSanity

end Knot
