/-
Immersed surfaces with complex tangent planes are holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.Index.EndMultiplicity
import Canon.Lemmas.EmbeddedContact.Nearby.ComplexSurface
import Canon.Lemmas.EmbeddedContact.Nearby.PunctureDiscs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NarrowedChart
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.Manifold.SmoothStructureUnique

/-!
# Complex surfaces are curves

An immersed punctured surface whose tangent planes are complex lines is covered by holomorphic discs
and punctured discs. They are the charts of a complex structure on the surface, for which the map to
the product of the line with the contact manifold is holomorphic.

## Main definition

* `EmbeddedContact.IsSurfaceDisc X w b x`: the disc `b` about the point `x` in the surface `w`.

## Main results

* `EmbeddedContact.exists_complexStructure`: the complex structure.
* `EmbeddedContact.HasComplexPlanes.exists_isTamedCurve`: the surface is a holomorphic curve.
-/

open Filter Function Manifold3 Metric Set Topology
open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

open Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {w : Parametrisation M} [CompactSpace w.Domain]
  [T2Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain] {o o' : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {P N : Set M →₀ ℕ}

variable (X w) in
/-- The map `b` is an injective disc about `x` in the surface, which is holomorphic off the
punctures; only `x` may be one. -/
structure IsSurfaceDisc (b : ℂ → w.Domain) (x : w.Domain) : Prop where
  map_zero : b 0 = x
  continuousOn : ContinuousOn b (ball 0 1)
  injOn : InjOn b (ball 0 1)
  mapsTo : MapsTo b (ball 0 1 \ {0}) w.interior
  map_nhds : map b (𝓝 0) = 𝓝 x
  isHolomorphicMap : IsHolomorphicMap X (ball 0 1 ∩ b ⁻¹' w.interior) (w.map ∘ b)

/-- **Discs about all points** of an immersed surface with complex tangent planes. -/
theorem HasComplexPlanes.exists_isSurfaceDisc (hα : IsContactForm o α) (hX : IsInvariantStructure X)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
    (hm : IsWeightedCurve X univ (fun x => (w.interior ∩ w.map ⁻¹' {x}).ncard))
    (hf : ∀ x, (w.interior ∩ w.map ⁻¹' {x}).Finite)
    (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'})
    (hPN : w.HasEnds α P N)
    (hch : ∀ C ∈ (P + N).support, ∀ σ, ∃ K Φ, IsFibredChart α' X σ C K Φ ∧
      ∀ n, IsNondegenerateTube n K) (x : w.Domain) :
    ∃ b, IsSurfaceDisc X w b x ∧ (x ∈ w.punctures → ∀ σ C k, w.IsEnd α x σ C k →
      ∃ d, (planeMap {0} (w.map ∘ b)).IsEnd α' (0 : ℂ) σ C d) := by
  by_cases hx : x ∈ w.interior
  · obtain ⟨b, h2, h3, h4, h5, h6, h7, -⟩ := hc.exists_disc hX hw hi hx
      (w.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    exact ⟨b, ⟨h2, h4, h6, h5.mono_left sdiff_subset, h3, h7.1.mono inter_subset_left, fun z hz =>
      h7.2 z hz.1⟩, fun h => (hx h).elim⟩
  · have hxp := not_not.1 hx
    obtain ⟨s, C, k, he, -⟩ := id hPN
    have hC := hPN.mem_support hxp (he x hxp)
    have hP : IsOrbitSet α (P + N) := fun C hC => (Finset.mem_union.1 (Finsupp.support_add hC)).elim
      (hPN.isOrbitSet.1 C) (hPN.isOrbitSet.2 C)
    obtain ⟨U, hU, hUd⟩ := exists_mem_nhdsSet_forall_disjoint hα hP (hP _ hC)
    obtain ⟨K, Φ, hΦ, hn⟩ := hch _ hC (s x)
    obtain ⟨K', Φ', hΦ', hn', hΦU⟩ := hΦ.exists_narrowed hn hU
    obtain ⟨b, d, h2, h3, h4, h5, h6, h7, h8⟩ := exists_punctureDisc hα hX hw hi hc hm hf h1 hPN hUd
      hΦ' hn' hΦU hxp (he x hxp)
    have h9 : ball 0 1 ∩ b ⁻¹' w.interior = ball 0 1 \ {0} := by
      refine Set.ext fun a => ⟨fun ha => ⟨ha.1, fun h => ?_⟩, fun ha => ⟨ha.1, h5 ha⟩⟩
      exact ha.2 (by rwa [show a = 0 from h, h2])
    refine ⟨b, ⟨h2, h3, h4, h5, h6, h9 ▸ h7⟩, fun _ σ C' k' h => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := (he x hxp).unique h
    exact ⟨d, h8⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A holomorphic map is an immersion where its derivative is not zero. -/
theorem IsHolomorphicMap.injective_curveDeriv {U : Set ℂ} {φ : ℂ → ℝ × M}
    (h : IsHolomorphicMap X U φ) {z : ℂ} (hz : z ∈ U) (h0 : curveDeriv (planeMap ∅ φ) z ≠ 0) :
    Injective (curveDeriv (planeMap ∅ φ) z) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => by_contra fun hne => h0 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := h.2 z hz c
  rw [hc, map_zero] at h1
  have h2 : v = (v / c).re • c + (v / c).im • (Complex.I * c) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ v hne]
  rw [h2, map_add, map_smul, map_smul, hc, h1]
  simp

omit [T2Space M] [CompactSpace M] [CompactSpace w.Domain] [T2Space w.Domain]
  [IsManifold 𝓘(ℂ) ω w.Domain] in
/-- A surface in a chart. -/
private theorem contMDiffAt_extChartAt_comp {z : w.Domain}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (w.map z) ∘ w.map) z ∧ (Injective (curveDeriv w z) →
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (w.map z) ∘ w.map) z)) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
    (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (w.map z)) (w.map z) := contMDiffAt_extChartAt
  refine ⟨h1.comp z h, fun hi => ?_⟩
  rw [mfderiv_comp z (h1.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))]
  have h2 := pairDeriv_eq_mfderiv (h.mdifferentiableAt (by simp))
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp
    fun a c hac => hi ((h2 a).trans (hac.trans (h2 c).symm))

section Structure

variable {b : w.Domain → ℂ → w.Domain} (hb : ∀ x, IsSurfaceDisc X w (b x) x)
  (hX : IsInvariantStructure X)
  (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
  (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
  (h1 : ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'})

omit [T2Space M] [CompactSpace M] [CompactSpace w.Domain]

include hX hw hi hc h1 in
/-- Discs in the surface are open and immersed. -/
theorem IsSurfaceDisc.map_nhds_eq {b : ℂ → w.Domain} {x : w.Domain} (hb : IsSurfaceDisc X w b x)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : map b (𝓝 a) = 𝓝 (b a) ∧
      (b a ∈ w.interior → curveDeriv (planeMap ∅ (w.map ∘ b)) a ≠ 0) := by
  by_cases hba : b a ∈ w.interior
  · have h2 := map_nhds_eq_of_injOn hX hw hi hc h1
      (hb.continuousOn.isOpen_inter_preimage isOpen_ball w.isOpen_interior)
        (hb.continuousOn.mono inter_subset_left) (hb.injOn.mono inter_subset_left)
          (fun a ha => ha.2) hb.isHolomorphicMap ⟨ha, hba⟩
    exact ⟨h2.1, fun _ => h2.2⟩
  · have h0 : a = 0 := by_contra fun h => hba (hb.mapsTo ⟨ha, h⟩)
    exact ⟨by rw [h0, hb.map_nhds, hb.map_zero], fun h => (hba h).elim⟩

variable {v : Parametrisation M} {φ : w.Domain ≃ₜ v.Domain} (hφ : ∀ z, v.map (φ z) = w.map z)
  (hp : v.punctures = w.punctures.map φ.toEquiv.toEmbedding)
  (hat : ∀ y, ∃ x, (chartAt ℂ y).target = ball 0 1 ∧
    EqOn (chartAt ℂ y).symm (φ ∘ b x) (ball 0 1))

include hp in
omit [T2Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem mem_interior_iff {z : w.Domain} : φ z ∈ v.interior ↔ z ∈ w.interior := by
  simp [Parametrisation.interior, hp]

include hb hX hw hi hc h1 hφ hp hat in
/-- The surface with the new structure is holomorphic and immersed. -/
private theorem contMDiffAt_and_curveDeriv [IsManifold 𝓘(ℂ) ω v.Domain] {y : v.Domain}
    (hy : y ∈ v.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map y ∧
      (∀ h, curveDeriv v y (Complex.I * h) = X (v.map y).2 (curveDeriv v y h)) ∧
        Injective (curveDeriv v y) := by
  obtain ⟨x, h2, h3⟩ := hat y
  have hys := mem_chart_source ℂ y
  have h4 {y' : v.Domain} (hy' : y' ∈ (chartAt ℂ y).source) : φ (b x (chartAt ℂ y y')) = y' :=
    (h3 (h2 ▸ (chartAt ℂ y).map_source hy')).symm.trans ((chartAt ℂ y).left_inv hy')
  have hay : chartAt ℂ y y ∈ ball 0 1 ∩ b x ⁻¹' w.interior :=
    ⟨h2 ▸ (chartAt ℂ y).map_source hys, (mem_interior_iff hp).1 (by rwa [h4 hys])⟩
  have h5 : v.map =ᶠ[𝓝 y] (w.map ∘ b x) ∘ chartAt ℂ y := by
    filter_upwards [chart_source_mem_nhds ℂ y] with y' hy'
    exact (congrArg v.map (h4 hy')).symm.trans (hφ _)
  have h6 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map y :=
    (((hb x).isHolomorphicMap.1.contMDiffAt (((hb x).continuousOn.isOpen_inter_preimage isOpen_ball
      w.isOpen_interior).mem_nhds hay)).comp y (contMDiffOn_chart.contMDiffAt
        (chart_source_mem_nhds ℂ y))).congr_of_eventuallyEq h5
  have h7 : v.map ∘ (chartAt ℂ y).symm =ᶠ[𝓝 (chartAt ℂ y y)] w.map ∘ b x := by
    filter_upwards [isOpen_ball.mem_nhds hay.1] with z hz
    exact (congrArg v.map (h3 hz)).trans (hφ _)
  have h8 (h : ℂ) : curveDeriv v y h =
      curveDeriv (planeMap ∅ (w.map ∘ b x)) (chartAt ℂ y y) h :=
    (congrFun (pairDeriv_comp_chartAt_symm (h6.of_le (by simp))) h).symm.trans
      (congrFun (pairDeriv_congr h7) h)
  refine ⟨h6, fun h => ?_, fun h h' e => ?_⟩
  · rw [h8, h8, h5.self_of_nhds]
    exact (hb x).isHolomorphicMap.2 _ hay h
  · rw [h8, h8] at e
    exact (hb x).isHolomorphicMap.injective_curveDeriv hay
      (((hb x).map_nhds_eq hX hw hi hc h1 hay.1).2 hay.2) e

include hb hφ hat in
omit [T2Space w.Domain] [IsManifold 𝓘(ℂ) ω w.Domain] in
/-- The ends of the surface with the new structure. -/
private theorem isEnd_of_planeMap {p : w.Domain} (hpp : p ∈ w.punctures) {σ : ℤˣ} {C : Set M}
    {d : ℕ} (h : (planeMap {0} (w.map ∘ b p)).IsEnd α' (0 : ℂ) σ C d) :
    v.IsEnd α' (φ p) σ C d := by
  obtain ⟨x, h2, h3⟩ := hat (φ p)
  have hys := mem_chart_source ℂ (φ p)
  have ha : chartAt ℂ (φ p) (φ p) ∈ ball (0 : ℂ) 1 := h2 ▸ (chartAt ℂ (φ p)).map_source hys
  have h4 : b x (chartAt ℂ (φ p) (φ p)) = p :=
    φ.injective ((h3 ha).symm.trans ((chartAt ℂ (φ p)).left_inv hys))
  have h0 : chartAt ℂ (φ p) (φ p) = 0 :=
    by_contra fun h0 => (hb x).mapsTo ⟨ha, h0⟩ (h4.symm ▸ hpp)
  obtain rfl : x = p := by rwa [h0, (hb x).map_zero] at h4
  refine h.congr ((Parametrisation.eventually_endPoint (u := planeMap {0} (w.map ∘ b x))
    (p := (0 : ℂ)) σ (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos))).mono
      fun r hr t => ?_)
  have h5 := (congrArg v.map (h3 (hr t))).trans (hφ _)
  refine h5.symm.trans (congrArg (fun a => v.map ((chartAt ℂ (φ x)).symm a)) ?_)
  rw [h0]
  rfl

include hb hX hw hi hc h1 in
/-- **The complex structure** in which the discs are charts. -/
theorem exists_complexStructure : ∃ (v : Parametrisation M) (φ : w.Domain ≃ₜ v.Domain),
    IsManifold 𝓘(ℂ) ω v.Domain ∧ (∀ z, v.map (φ z) = w.map z) ∧
      v.punctures = w.punctures.map φ.toEquiv.toEmbedding ∧
      (∀ y, ∃ x, (chartAt ℂ y).target = ball 0 1 ∧
        EqOn (chartAt ℂ y).symm (φ ∘ b x) (ball 0 1)) ∧
      ∀ z ∈ w.interior, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z := by
  have hsm (z : w.Domain) (hz : z ∈ w.interior) :=
    (contMDiffAt_extChartAt_comp (hw.contMDiffAt (w.isOpen_interior.mem_nhds hz))).1
  obtain ⟨t, c, hman, hat, -⟩ := exists_chartedSpace (q := b) (fun _ => isOpen_ball)
    (fun x => (hb x).injOn) (fun x => ⟨x, 0, mem_ball_self one_pos, (hb x).map_zero⟩)
    fun i j a ha a' ha' h => by
      by_cases hbi : b i a ∈ w.interior
      · have hV (x : w.Domain) : IsOpen (ball 0 1 ∩ b x ⁻¹' w.interior) :=
          (hb x).continuousOn.isOpen_inter_preimage isOpen_ball w.isOpen_interior
        have h2 := (hb j).map_nhds_eq hX hw hi hc h1 ha'
        have hbj : b j a' ∈ w.interior := h ▸ hbi
        exact exists_transition hX h1 (hV i) (hV j) ⟨ha, hbi⟩ ⟨ha', hbj⟩ (hb i).isHolomorphicMap
          (hb j).isHolomorphicMap ((hb i).continuousOn.continuousAt (isOpen_ball.mem_nhds ha)) h2.1
            h.symm hbi (h2.2 hbj)
      · have h0 : a = 0 := by_contra fun h0 => hbi ((hb i).mapsTo ⟨ha, h0⟩)
        have h0' : a' = 0 := by_contra fun h0 => hbi (h ▸ (hb j).mapsTo ⟨ha', h0⟩)
        subst h0 h0'
        rw [(hb i).map_zero, (hb j).map_zero] at h
        subst h
        exact ⟨id, analyticAt_id, rfl, .of_forall fun _ => rfl⟩
  obtain rfl : t = w.topology := by
    refine TopologicalSpace.ext_nhds fun y => ?_
    obtain ⟨x, h2, h3⟩ := hat (chartAt ℂ y) (chart_mem_atlas ℂ y)
    have hy := mem_chart_source ℂ y
    have ha : chartAt ℂ y y ∈ ball (0 : ℂ) 1 := h2 ▸ (chartAt ℂ y).map_source hy
    have h4 := (chartAt ℂ y).symm.map_nhds_eq ((chartAt ℂ y).map_source hy)
    rw [(chartAt ℂ y).left_inv hy] at h4
    rw [← h4, Filter.map_congr (h3.eventuallyEq_of_mem (isOpen_ball.mem_nhds ha)),
      ((hb x).map_nhds_eq hX hw hi hc h1 ha).1, ← h3 ha, (chartAt ℂ y).left_inv hy]
  let v : Parametrisation M := @Parametrisation.mk M w.Domain w.topology c w.punctures w.map
  have hvm : IsManifold 𝓘(ℂ) ω v.Domain := hman
  let φ : w.Domain ≃ₜ v.Domain := Homeomorph.refl w.Domain
  have hp : v.punctures = w.punctures.map φ.toEquiv.toEmbedding := Finset.map_refl.symm
  have hat' (y : v.Domain) : ∃ x, (chartAt ℂ y).target = ball 0 1 ∧
    EqOn (chartAt ℂ y).symm (φ ∘ b x) (ball 0 1) := hat _ (chart_mem_atlas ℂ y)
  refine ⟨v, φ, hvm, fun _ => rfl, hp, hat', fun z hz => ?_⟩
  have h2 := contMDiffAt_and_curveDeriv hb hX hw hi hc h1 (fun _ => rfl) hp hat' (y := φ z) hz
  have h3 := contMDiffAt_extChartAt_comp h2.1
  exact @Manifold.contMDiffAt_id_of_injective_mfderiv ℂ ℂ _ _ _ 𝓘(ℝ, ℂ) ℂ ℂ _ _ _ 𝓘(ℝ, ℂ) _
    w.Domain _ w.chartedSpace c _ _ _ _ _ z (hsm z hz) h3.1 (h3.2 h2.2.2)

end Structure

/-- **Immersed surfaces with complex tangent planes** and ends at closed orbits are holomorphic
curves, for another complex structure on the surface. -/
theorem HasComplexPlanes.exists_isTamedCurve [ConnectedSpace w.Domain] (hα : IsContactForm o α)
    (hα' : IsContactForm o' α') (hX : IsInvariantStructure X)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w) {z₀ : w.Domain}
    (hz₀ : z₀ ∈ w.interior) (h0 : ∀ z ∈ w.interior, w.map z = w.map z₀ → z = z₀)
    (hPN : w.HasEnds α P N) (hch : ∀ C ∈ (P + N).support, ∀ σ, ∃ K Φ, IsFibredChart α' X σ C K Φ ∧
      ∀ n, IsNondegenerateTube n K) :
    ∃ (v : Parametrisation M) (φ : w.Domain → v.Domain), v.IsTamedCurve α' X ∧ v.HasEnds α' P N ∧
      (∀ ζ ∈ v.interior, Injective (curveDeriv v ζ)) ∧ BijOn φ w.interior v.interior ∧
        IsCarried w v φ := by
  obtain ⟨s, C, k, he, hP, hN⟩ := id hPN
  obtain ⟨hm, hf, h1⟩ := hc.isWeightedCurve_ncard hX hw hi
    (fun p hp => (he p hp).tendsto_abs_atTop) hz₀ h0
  choose b hb hbe using hc.exists_isSurfaceDisc hα hX hw hi hm hf h1 hPN hch
  obtain ⟨v, φ, hvm, hφ, hp, hat, hφs⟩ := exists_complexStructure hb hX hw hi hc h1
  have := φ.compactSpace
  have := φ.t2Space
  have hφi {z : w.Domain} : φ z ∈ v.interior ↔ z ∈ w.interior := mem_interior_iff hp
  have key {y : v.Domain} (hy : y ∈ v.interior) :=
    contMDiffAt_and_curveDeriv hb hX hw hi hc h1 hφ hp hat hy
  have hend (p : w.Domain) (hpp : p ∈ w.punctures) : v.IsEnd α' (φ p) (s p) (C p) (k p) := by
    obtain ⟨d, hd⟩ := hbe p hpp _ _ _ (he p hpp)
    have h2 := isEnd_of_planeMap hb hφ hat hpp hd
    rwa [(he p hpp).eq_of_homeomorph hα hα' φ ?_ ?_ (.of_forall hφ) h2]
    · filter_upwards [nhdsNE_le_cofinite p w.punctures.finite_toSet.compl_mem_cofinite] with z hz
      exact hw.continuousOn.continuousAt (w.isOpen_interior.mem_nhds hz)
    · filter_upwards [nhdsNE_le_cofinite (φ p) v.punctures.finite_toSet.compl_mem_cofinite]
        with z hz using (key hz).1.continuousAt
  have hsum (τ : ℤˣ) : ∑ z ∈ w.punctures with s z = τ, Finsupp.single (C z) (k z) =
      ∑ z ∈ v.punctures with s (φ.symm z) = τ,
        Finsupp.single (C (φ.symm z)) (k (φ.symm z)) := by
    simp [hp, Finset.sum_filter]
  refine ⟨v, φ, ⟨‹_›, ‹_›, φ.surjective.connectedSpace φ.continuous, hvm, fun y hy =>
    (key hy).1.contMDiffWithinAt, fun y hy => (key hy).2.1, fun p hpv => ?_, φ z₀, hφi.2 hz₀,
      fun y hy hyz => ?_, fun h => ?_⟩, ⟨s ∘ φ.symm, C ∘ φ.symm, k ∘ φ.symm, fun p hpv => ?_,
        hP.trans (hsum 1), hN.trans (hsum (-1))⟩, fun y hy => (key hy).2.2, ⟨fun z => hφi.2,
          φ.injective.injOn, fun y hy => ⟨φ.symm y, hφi.1 (by simpa), by simp⟩⟩, fun z => hφi.2,
            fun z hz => hφs z hz.1, fun z _ => hφ z⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (hp ▸ hpv)
    exact ⟨_, _, _, hend q hq⟩
  · obtain ⟨z, rfl⟩ := φ.surjective y
    exact congrArg φ (h0 z (hφi.1 hy) (by rwa [← hφ, ← hφ]))
  · exact one_ne_zero ((key (hφi.2 hz₀)).2.2 (by rw [h]; rfl))
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (hp ▸ hpv)
    simpa using hend q hq

end EmbeddedContact
