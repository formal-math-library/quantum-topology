/-
Boundary slopes of essential surfaces are slopes of connected two-sided surfaces.
-/
import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.DoubleCircles
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.EssentialPaths.Proofs.PathForm
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Slope.SlopeCurveLoop
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Essential
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# Boundary slopes and orientable boundary slopes

An essential surface of a compact 3-manifold with torus boundary, or the double of it when it is
one-sided, has a component that meets the torus, and this component is connected, two-sided,
injective and boundary injective, with boundary circles of the slope of the surface.  So every
boundary slope other than the meridian of a knot in the 3-sphere is an orientable boundary slope
of its image.

## Main results

* `Canon.isRepresentedBy_range_of_degree`.
* `Manifold3.IsEssentialSurface.exists_orientable_component`.
* `Knot.IsBoundarySlope.mem_orientableBoundarySlopes`.
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace Canon

/-- An embedded circle of the torus with coprime degrees has the slope of these degrees. -/
theorem isRepresentedBy_range_of_degree {p q : ℤ} (hpq : IsCoprime p q) (γ : C(Circle, Torus))
    (hγ : Injective γ) (hq : Circle.degree (ContinuousMap.fst.comp γ) = q)
    (hp : Circle.degree (ContinuousMap.snd.comp γ) = p) :
    (Slope.ofCoprime p q hpq).IsRepresentedBy (range γ) := by
  have hN : IsNontrivialSimpleClosedCurve (range γ) := by
    refine ⟨γ, (γ.continuous.isClosedEmbedding hγ).isEmbedding, rfl, fun hn => ?_⟩
    have h1 := Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right ContinuousMap.fst)
    have h2 := Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right ContinuousMap.snd)
    obtain rfl := hq.symm.trans h1
    obtain rfl := hp.symm.trans h2
    simp [IsCoprime] at hpq
  obtain ⟨p', q', h', hiso⟩ := exists_areAmbientIsotopic_torusCurve hN
  have hrep : (Slope.ofCoprime p' q' h').IsRepresentedBy (range γ) := ⟨hN, Quotient.sound hiso⟩
  suffices Slope.ofCoprime p q hpq = Slope.ofCoprime p' q' h' from this ▸ hrep
  obtain ⟨c, hc, hcr, hc1, hc2⟩ := Knot.exists_parametrisation_of_isRepresentedBy hrep
  have hce := (c.continuous.isClosedEmbedding hc).isEmbedding
  have hγe := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  let σ : Circle ≃ₜ Circle :=
    (hγe.toHomeomorph.trans (Homeomorph.setCongr hcr.symm)).trans hce.toHomeomorph.symm
  have hσ : γ = c.comp (σ : C(Circle, Circle)) := ContinuousMap.ext fun z =>
    (congrArg Subtype.val (hce.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hcr.symm (hγe.toHomeomorph z)))).symm
  have hq' : Circle.degree (ContinuousMap.fst.comp c) = q' :=
    (Circle.degree_eq_of_homotopic hc1.symm).trans (Circle.degree_zpow q')
  have hp' : Circle.degree (ContinuousMap.snd.comp c) = p' :=
    (Circle.degree_eq_of_homotopic hc2.symm).trans (Circle.degree_zpow p')
  rw [hσ, ← ContinuousMap.comp_assoc, Circle.degree_comp, hq'] at hq
  rw [hσ, ← ContinuousMap.comp_assoc, Circle.degree_comp, hp'] at hp
  refine (Slope.ofCoprime_eq_iff hpq h').2 ?_
  rcases Circle.degree_homeomorph σ with hs | hs <;> rw [hs] at hp hq
  · exact Or.inl ⟨by simpa using hp.symm, by simpa using hq.symm⟩
  · exact Or.inr ⟨by simpa using hp.symm, by simpa using hq.symm⟩

/-- A coprime pair with non-zero second entry gives the slope of its ratio. -/
theorem ofRat_div_eq_ofCoprime {p q : ℤ} (h : IsCoprime p q) (hq : q ≠ 0) :
    Slope.ofRat (((p / q : ℚ)) : OnePoint ℚ) = Slope.ofCoprime p q h := by
  obtain ⟨r, hN, hr⟩ :=
    exists_ofRat_isRepresentedBy (isNontrivialSimpleClosedCurve_range_torusCurve h)
  have he : Slope.ofRat r = Slope.ofCoprime p q h := hr.symm
  induction r using OnePoint.rec with
  | infty => exact absurd ((Slope.ofCoprime_eq_meridian_iff h).1 he.symm) hq
  | coe r =>
    rw [← he]
    refine congrArg _ (congrArg _ ?_)
    rcases (Slope.ofCoprime_eq_iff (Rat.isCoprime_num_den r) h).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, Int.cast_natCast, Rat.num_div_den]
    · rw [eq_neg_iff_add_eq_zero] at h1 h2
      rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2, Int.cast_neg,
        Int.cast_neg, neg_div_neg_eq, Int.cast_natCast, Rat.num_div_den]

end Canon

namespace Manifold3

/-- A 3-manifold in the sphere is orientable. -/
theorem nonempty_orientation_of_sphere {A : Set Canon.SphereThree}
    (hA : TopManifold.IsTopologicalManifold 3 A) : Nonempty (TopManifold.Orientation 3 A) := by
  obtain ⟨o⟩ : Nonempty (TopManifold.Orientation 3 Canon.SphereThree) := by
    simpa [finrank_euclideanSpace_fin] using Manifold.isOrientableB_iff_nonempty_orientation.1
      (⟨Manifold.sphereOrientation 3⟩ : Manifold.IsOrientableB (𝓡 3) Canon.SphereThree)
  exact FiniteTypeFoundations.nonempty_orientation_of_injective hA .of_chartedSpace_euclideanSpace
    o continuous_subtype_val Subtype.val_injective

/-- Boundary circles of one slope are homotopic to one circle of the torus. -/
theorem exists_circles_of_isRepresentedBy {M : Type*} {D : Set M} {T : Canon.Torus → M}
    {r : OnePoint ℚ} (hrep : ∀ a ∈ T ⁻¹' D,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a)) :
    ∃ s : C(Circle, Canon.Torus), ∀ a ∈ T ⁻¹' D, ∃ c : C(Circle, Canon.Torus), Injective c ∧
      range c = connectedComponentIn (T ⁻¹' D) a ∧ c.Homotopic s := by
  obtain ⟨p, q, hpq, hr⟩ : ∃ (p q : ℤ) (h : IsCoprime p q),
      Canon.Slope.ofRat r = Canon.Slope.ofCoprime p q h := by
    induction r using OnePoint.rec with
    | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
    | coe r => exact ⟨r.num, r.den, Rat.isCoprime_num_den r, rfl⟩
  refine ⟨⟨fun z => (z ^ q, z ^ p), by fun_prop⟩, fun a ha => ?_⟩
  obtain ⟨c, hc, hcr, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    Knot.exists_parametrisation_of_isRepresentedBy (hr ▸ hrep a ha)
  exact ⟨c, hc, hcr, ⟨(H₁.prodMk H₂).symm⟩⟩

/-- A two-sided boundary-incompressible surface, injective on fundamental groups and with a boundary
slope in an oriented 3-manifold bounded by a torus, is boundary-incompressible for all paths with
fixed ends. -/
theorem IsBoundaryIncompressible.rel_of_isRepresentedBy {M : Type} [TopologicalSpace M]
    [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
    {D : Set M} (hb : IsBoundaryIncompressible D) (hD : TopManifold.IsProperSubmanifold 3 2 D)
    (h2 : Canon.IsTwoSided D) (hinj : Canon.IsPi1Injective D) {T : Canon.Torus → M}
    (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M) {r : OnePoint ℚ}
    (hrep : ∀ a ∈ T ⁻¹' D,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a)) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) D := by
  obtain ⟨w, hw, -⟩ := h2
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  obtain ⟨s, hs⟩ := exists_circles_of_isRepresentedBy hrep
  refine hb.isBoundaryIncompressibleRel hM o hD.2.1.isCompact hD (q := fun z => w (z.1, φ z.2))
    (hw.continuous.comp (by fun_prop)) (fun x y h => ?_) hinj hT hTr hs
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hw.injective h)
  exact Prod.ext h1 (φ.injective h2)

/-- A properly embedded surface meets the boundary torus in embedded circles. -/
theorem exists_embedding_range_eq {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {D : Set M}
    (hP : Canon.IsProperlyEmbeddedSurface D) {T : Canon.Torus → M} (hT : IsEmbedding T)
    (hTr : range T = TopManifold.boundary 3 M) {a : Canon.Torus} (ha : T a ∈ D) :
    ∃ k : C(Circle, Canon.Torus), IsEmbedding k ∧
      range k = connectedComponentIn (T ⁻¹' D) a := by
  have := hM.t2Space
  let e : Canon.Torus ≃ₜ Canon.manifoldBoundary 3 M :=
    hT.toHomeomorph.trans (Homeomorph.setCongr (hTr.trans hM.boundary_eq_other))
  have he : e '' (T ⁻¹' D) = Subtype.val ⁻¹' D := by
    refine Subset.antisymm (image_subset_iff.2 fun _ h => h) fun z hz => ?_
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    show T (e.symm z) ∈ D
    rw [show T (e.symm z) = z from congrArg Subtype.val (e.apply_symm_apply z)]
    exact hz
  obtain ⟨c, hc, hcr⟩ := hP.exists_boundary_circle (z := e a) ha
  refine ⟨⟨e.symm ∘ c, e.symm.continuous.comp c.continuous⟩, e.symm.isEmbedding.comp hc, ?_⟩
  rw [show range (_ : C(Circle, Canon.Torus)) = e.symm '' range c from range_comp e.symm c, hcr,
    ← he, ← e.image_connectedComponentIn ha, ← image_comp, e.symm_comp_self, image_id]

/-- The boundary of a tubular neighbourhood of a surface has boundary circles of the slope of the
surface. -/
theorem IsTubularBoundary.isRepresentedBy {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {S D : Set M} (hSD : IsTubularBoundary S D)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    {T : Canon.Torus → M} (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
    {r : OnePoint ℚ} (hne : (T ⁻¹' S).Nonempty) (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a)) :
    (T ⁻¹' D).Nonempty ∧ ∀ a ∈ T ⁻¹' D,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a) := by
  have := hM.t2Space
  have h2 := hSD.isTwoSided_other hM.toOther hDp
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hDp h2.toManifold3 hM
  obtain ⟨τ, g, hτ, hfix, hg, hcl, h1, hinj, hgS, hfr, -⟩ := hSD
  refine ⟨?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨x, hx⟩ := TubularBoundary.surjective_proj (h := g) hgS ⟨T a, ha⟩
    have hxT : (x : M) ∈ range T := by
      rw [hTr, TubularBoundary.coe_mem_boundary_iff hSp hDp hτ hfix hg hcl hinj hgS x,
        ← TubularBoundary.coe_proj hgS x, hx, ← hTr]
      exact mem_range_self a
    obtain ⟨b, hb'⟩ := hxT
    exact ⟨b, by rw [mem_preimage, hb']; exact x.2⟩
  obtain ⟨k, hke, hk⟩ := exists_embedding_range_eq hM hP hT hTr ha
  rw [← hk]
  exact TubularBoundary.isRepresentedBy_range hM hSp hDp hτ hfix hg hcl h1 hinj hgS hfr hT hTr
    hrep k hke fun z =>
      connectedComponentIn_subset (T ⁻¹' D) a (hk.subset (mem_range_self z))

/-- An essential surface of a compact 3-manifold in the sphere whose boundary is a torus, with
boundary circles of one slope, yields a connected two-sided π₁- and boundary π₁-injective surface
with that slope. -/
theorem IsEssentialSurface.exists_orientable_component {M : Set Canon.SphereThree} [CompactSpace M]
    {S : Set M} (hS : IsEssentialSurface S) {T : Canon.Torus → M} (hT : IsEmbedding T)
    (hTr : range T = TopManifold.boundary 3 M) {r : OnePoint ℚ} (hne : (T ⁻¹' S).Nonempty)
    (hrep : ∀ a ∈ T ⁻¹' S,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) a)) :
    ∃ X : Set M, Canon.IsProperlyEmbeddedSurface X ∧ Canon.IsOrientableSlopeSurface X ∧
      Canon.IsPi1Injective X ∧ (T ⁻¹' X).Nonempty ∧
      (∀ a ∈ T ⁻¹' X,
        (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' X) a)) ∧
      ∀ p ∈ X, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
        p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ X ↔ (e x).1 2 = 0 := by
  obtain ⟨hSp, -, htwo, hone, hM⟩ := hS
  -- the surface, or its double, is two-sided, injective and has the same slope
  obtain ⟨D, hDp, h2, hlD, hbD, ⟨a₀, ha₀⟩, hrepD⟩ :
      ∃ D : Set M, TopManifold.IsProperSubmanifold 3 2 D ∧ Canon.IsTwoSided D ∧
        IsLoopIncompressible D ∧ IsBoundaryIncompressible D ∧
        (T ⁻¹' D).Nonempty ∧ ∀ a ∈ T ⁻¹' D,
          (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a) := by
    by_cases h : IsTwoSided S
    · exact ⟨S, hSp, h.toOther hM (TopManifold.IsProperSubmanifold.isTopologicalManifold hSp hM),
        (htwo h).1, (htwo h).2, hne, hrep⟩
    obtain ⟨D, hSD, hDp, hl, hb⟩ := hone h
    exact ⟨D, hDp, hSD.isTwoSided_other hM.toOther hDp, hl, hb,
      hSD.isRepresentedBy hM hSp hDp hT hTr hne hrep⟩
  -- its component at a point of the torus
  have hP := TopManifold.IsProperSubmanifold.isProperlyEmbeddedSurface hDp h2.toManifold3 hM
  have hDs := hP.isSurface
  have hinj := (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther hP h2).1 hlD
  obtain ⟨o⟩ := nonempty_orientation_of_sphere hM
  have hbR := hbD.rel_of_isRepresentedBy hM o hDp h2 hinj hT hTr hrepD
  have hb' : Canon.IsBoundaryPi1Injective D := by
    have hbM := hM.boundary_eq_other
    have hbD' : ∀ z : D, z ∈ Canon.manifoldBoundary 2 D ↔ (z : M) ∈ TopManifold.boundary 3 M :=
      fun z => by
        rw [← (hDp.isTopologicalManifold hM).boundary_eq_other]
        exact hDp.mem_boundary_subtype_iff z
    rintro x y hx hy α ⟨β, hβ, hαβ⟩
    obtain ⟨β', hβ', hh⟩ := hbR x y α ((hbD' x).1 hx) ((hbD' y).1 hy)
      ⟨β, range_subset_iff.2 fun t => hbM.symm ▸ hβ t, hαβ⟩
    exact ⟨β', fun t => (hbD' _).2 (hβ' t), hh⟩
  set X := connectedComponentIn D (T a₀) with hX
  refine ⟨X, h2.isProperlyEmbeddedSurface_connectedComponentIn hDs hP.isClosed ha₀,
    ⟨isConnected_connectedComponentIn_iff.2 ha₀, h2.connectedComponentIn hDs ha₀,
      hb'.connectedComponentIn hDs ha₀⟩,
    hinj.connectedComponentIn _, ⟨a₀, mem_connectedComponentIn ha₀⟩, fun a ha => ?_,
    fun p hp => ?_⟩
  · have haD : a ∈ T ⁻¹' D := connectedComponentIn_subset D (T a₀) ha
    have hsub : connectedComponentIn (T ⁻¹' D) a ⊆ T ⁻¹' X := by
      rw [← image_subset_iff, hX, connectedComponentIn_eq ha]
      exact (isPreconnected_connectedComponentIn.image T hT.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem T (mem_connectedComponentIn haD))
          (image_subset_iff.2 (connectedComponentIn_subset _ _))
    have heq : connectedComponentIn (T ⁻¹' X) a = connectedComponentIn (T ⁻¹' D) a :=
      (connectedComponentIn_mono a (preimage_mono (connectedComponentIn_subset D (T a₀)))).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn haD) hsub)
    rw [heq]
    exact hrepD a haD
  · have hopen := (hDs.isOpenEmbedding_inclusion_component ha₀).isOpen_range
    rw [range_inclusion] at hopen
    obtain ⟨U, hU, hUX⟩ := isOpen_induced_iff.1 hopen
    obtain ⟨e, hpe, he⟩ := Canon.exists_halfSpaceChart_of_charts
      (hDp.exists_middleLevelChart (connectedComponentIn_subset D _ hp))
    have hiff : ∀ z ∈ D, z ∈ U ↔ z ∈ X := fun z hz =>
      Set.ext_iff.1 hUX ⟨z, hz⟩
    refine ⟨e.restrOpen U hU, ⟨hpe, (hiff p (connectedComponentIn_subset D _ hp)).2 hp⟩,
      fun z hz => ?_⟩
    show z ∈ X ↔ (e z).1 2 = 0
    rw [← he z hz.1]
    exact ⟨fun h => connectedComponentIn_subset D _ h, fun h => (hiff z h).1 hz.2⟩

end Manifold3

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The boundary circles of given slope on the boundary torus of a tube have that slope in the
coordinates of its solid torus. -/
theorem Tube.isRepresentedBy_preimage_torusMap (T : Tube K) {S : Set (Metric.sphere _ _)}
    {p q : ℤ} (hpq : IsCoprime p q) (hS : T.HasSlopeCurves S p q) {a : Canon.Torus}
    (ha : a ∈ T.boundaryParam 0 1 ⁻¹' S) :
    (Canon.Slope.ofCoprime p q hpq).IsRepresentedBy
      (connectedComponentIn (T.boundaryParam 0 1 ⁻¹' S) a) := by
  set Φ := T.boundaryParam 0 1 with hΦ
  have hΦi : Injective Φ := T.injective_boundaryParam 0 (Or.inl rfl)
  have hval : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hΦe : IsEmbedding Φ :=
    (Continuous.isClosedEmbedding ((T.isOpenEmbedding_circleTube 0).continuous.comp
      ((continuous_fst.zpow 1).prodMk (hval.comp (continuous_snd.zpow 1)))) hΦi).isEmbedding
  have hset : S ∩ T.boundaryTorus 0 = Φ '' (Φ ⁻¹' S) := by
    rw [image_preimage_eq_inter_range, T.range_boundaryParam 0 (Or.inl rfl)]
  have hC := hS.2 (Φ a) (hset ▸ mem_image_of_mem Φ ha)
  obtain ⟨γ, hγ, hγr, h1, h2⟩ := hC.exists_loop
  have hr : range γ = connectedComponentIn (Φ ⁻¹' S) a := by
    have hfun : (fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) = Φ ∘ γ :=
      funext fun u => by simp [hΦ, Tube.boundaryParam, Tube.circleTube]
    rw [hfun, range_comp, hset] at hγr
    refine Subset.antisymm ?_ fun z hz => ?_
    · have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have hsub : range γ ⊆ Φ ⁻¹' S := by
        rintro _ ⟨u, rfl⟩
        obtain ⟨b, hb, hbu⟩ := connectedComponentIn_subset _ _
          (hγr.subset (mem_image_of_mem Φ (mem_range_self u)))
        rwa [← hΦi hbu]
      obtain ⟨b, hb, hba⟩ := hγr.superset (mem_connectedComponentIn (mem_image_of_mem Φ ha))
      exact (isPreconnected_range γ.continuous).subset_connectedComponentIn (hΦi hba ▸ hb) hsub
    · obtain ⟨b, hb, hbz⟩ := hγr.superset ((isPreconnected_connectedComponentIn.image Φ
        hΦe.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem Φ (mem_connectedComponentIn ha))
          (image_mono (connectedComponentIn_subset _ _)) (mem_image_of_mem Φ hz))
      exact hΦi hbz ▸ hb
  rw [← hr]
  exact Canon.isRepresentedBy_range_of_degree hpq γ hγ h1 h2

/-- A boundary slope other than that of the meridian of a knot in the 3-sphere is the slope of a
connected two-sided essential surface in the exterior of its image. -/
theorem IsBoundarySlope.mem_orientableBoundarySlopes {a b : ℤ} (hb : b ≠ 0)
    (h : IsBoundarySlope (Manifold.sphereOrientation 3) K a b) :
    (((a / b : ℚ)) : OnePoint ℚ) ∈ Canon.orientableBoundarySlopes K.carrier := by
  obtain ⟨-, p, q, hpq, hab, T, S, hess, h0, hor, -, hcurves⟩ := h
  have hq : q ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.1 (show b * p = 0 by rw [← hab, mul_zero]) with h | rfl
    · exact hb h
    · exact absurd hpq (by simp [IsCoprime])
  have hdiv : (a / b : ℚ) = p / q := by
    rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hq)]
    exact_mod_cast hab.trans (mul_comm b p)
  rw [hdiv]
  obtain ⟨ho, hF, hcore⟩ := T.isPreferred_solidTorus h0 hor
  have hτ := T.isTube_solidTorus
  have := hτ.compactSpace_knotExterior
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hbe : IsEmbedding b := Canon.StateSurface.isEmbedding_boundaryTorus hτ
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have hbr : range b = TopManifold.boundary 3 (Canon.knotExterior T.solidTorus) := by
    rw [hM.boundary_eq_other,
      hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
  let e : Canon.knotExterior T.solidTorus ≃ₜ ↥T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  have hpre : b ⁻¹' (e.symm '' S) = T.boundaryParam 0 1 ⁻¹' (Subtype.val '' S) := by
    have hval : ∀ t, ((e (b t) : ↥T.exterior) : Metric.sphere _ _) = T.boundaryParam 0 1 t :=
      fun t => (T.solidTorus_boundaryMap t).trans (by simp [Tube.boundaryParam, Tube.circleTube])
    ext t
    constructor
    · rintro ⟨y, hy, hyt⟩
      exact ⟨y, hy, by rw [← hval, ← hyt, e.apply_symm_apply]⟩
    · rintro ⟨y, hy, hyt⟩
      exact ⟨y, hy, e.injective ((e.apply_symm_apply y).trans
        (Subtype.ext (hyt.trans (hval t).symm)))⟩
  have hrep : ∀ t ∈ b ⁻¹' (e.symm '' S),
      (Canon.Slope.ofRat (((p / q : ℚ)) : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (b ⁻¹' (e.symm '' S)) t) := fun t ht => by
    rw [hpre] at ht ⊢
    rw [Canon.ofRat_div_eq_ofCoprime hpq hq]
    exact T.isRepresentedBy_preimage_torusMap hpq hcurves ht
  have hne : (b ⁻¹' (e.symm '' S)).Nonempty := by
    rw [hpre]
    obtain ⟨_, hy, hyT⟩ := hcurves.1
    obtain ⟨t, rfl⟩ := (T.range_boundaryParam 0 (Or.inl rfl)).superset hyT
    exact ⟨t, hy⟩
  obtain ⟨X, hXp, hXo, hXi, hXn, hXr, hXf⟩ :=
    (hess.image e.symm).exists_orientable_component hbe hbr hne hrep
  exact ⟨T.solidTorus, hτ, ho, hF, hcore, X, hXo,
    Canon.HasBoundarySlope.of_isPi1Injective hτ hXp hXo.1 hXi hXo.2.2 hXn hXr hXf⟩

end Knot
