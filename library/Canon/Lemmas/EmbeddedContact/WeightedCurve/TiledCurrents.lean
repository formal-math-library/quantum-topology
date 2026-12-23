/-
Holomorphic currents in a symplectisation, cut into pieces.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveEnergy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscIntegral
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FarCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SumLimits

/-!
# Currents in pieces

The components of a holomorphic current are cut into pieces, each in one chart of its surface. All
pieces together, with the multiplicities of the components, are a current in pieces as in
`EmbeddedContact.IsTiledCurrent`.

## Main results

* `EmbeddedContact.exists_isTiledCurrent`: curves with multiplicities in pieces.
* `EmbeddedContact.IsTamedCurrent.exists_isTiledCurrent`: currents in pieces.
-/

open scoped Manifold ContDiff Topology
open Complex Set Filter Metric Manifold3 Function MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

section Integrals

/-- Integrals over a part of the plane of continuous functions that vanish off a compact set. -/
theorem integrableOn_of_isCompact {P L U B : Set ℂ} {G : ℂ → ℂ → ℝ} (hP : MeasurableSet P)
    (hPU : P ⊆ U) (hL : IsCompact L) (hLU : L ⊆ U) (hG : ContinuousOn (uncurry G) (univ ×ˢ U))
    (hB : IsCompact B) (h : ∀ z ∈ B, ∀ ζ ∈ P, ζ ∉ L → G z ζ = 0) :
    (∀ z ∈ B, IntegrableOn (G z) P) ∧ ContinuousOn (fun z => ∫ ζ in P, G z ζ) B := by
  obtain ⟨C, hC⟩ := (hB.prod hL).exists_bound_of_continuousOn
    (hG.mono (prod_mono (subset_univ _) hLU))
  have hb : Integrable (L.indicator fun _ => C) (MeasureTheory.volume.restrict P) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrableOn_const hL.measure_lt_top.ne)).restrict
  have h0 (z : ℂ) (hz : z ∈ B) : ∀ᵐ ζ ∂MeasureTheory.volume.restrict P,
      ‖G z ζ‖ ≤ L.indicator (fun _ => C) ζ := by
    refine ae_restrict_of_forall_mem hP fun ζ hζ => ?_
    by_cases hζL : ζ ∈ L
    · rw [indicator_of_mem hζL]
      exact hC (z, ζ) ⟨hz, hζL⟩
    · rw [indicator_of_notMem hζL, h z hz ζ hζ hζL, norm_zero]
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (MeasureTheory.volume.restrict P) :=
    (hG.comp (Continuous.prodMk_right z).continuousOn fun ζ hζ =>
      ⟨trivial, hPU hζ⟩).aestronglyMeasurable hP
  exact ⟨fun z hz => hb.mono' (hm z) (h0 z hz), continuousOn_of_dominated (fun z _ => hm z) h0 hb
    (ae_restrict_of_forall_mem hP fun ζ hζ => hG.comp (Continuous.prodMk_left ζ).continuousOn
      fun z _ => ⟨trivial, hPU hζ⟩)⟩

theorem continuousOn_fourDet {T : Type*} [TopologicalSpace T] {s : Set T} {a b v w : T → ℂ × ℂ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hv : ContinuousOn v s)
    (hw : ContinuousOn w s) : ContinuousOn (fun t => fourDet (a t) (b t) (v t) (w t)) s := by
  simp only [fourDet_eq]
  fun_prop

variable {M : Type*} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}
  {Φ : ℂ × ℂ → ℝ × M} {W : Set (ℂ × ℂ)}

/-- **Double integrals over pieces** are sums over the pieces. -/
theorem integral_integral_boxMeasure (hA : ∀ j, MeasurableSet (A j)) {G : ℂ → Fin N × ℂ → ℝ}
    {B : Set ℂ} (hB : MeasurableSet B)
    (h : ∀ j, ∀ z ∈ B, IntegrableOn (fun ζ => G z (j, ζ)) (boxPart A φ Φ W j))
    (h' : ∀ j, IntegrableOn (fun z => ∫ ζ in boxPart A φ Φ W j, G z (j, ζ)) B) :
    ∫ z in B, ∫ t, G z t ∂boxMeasure d A φ Φ W =
      ∑ j, d j * ∫ z in B, ∫ ζ in boxPart A φ Φ W j, G z (j, ζ) := by
  rw [setIntegral_congr_fun hB fun z hz =>
    integral_boxMeasure hA (integrable_boxMeasure hA fun j => h j z hz),
    integral_finsetSum _ fun j _ => (h' j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end Integrals

/-- **Counts of intersections** with finitely many sets add up. -/
theorem IsDiscCount.sum {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : Type*} [Fintype κ] {S : κ → Set (ℝ × M)}
    {c : κ → (ℂ → ℝ × M) → ℤ} (h : ∀ k, IsDiscCount (S k) (c k)) (n : κ → ℤ) :
    IsDiscCount (⋃ k, S k) fun D => ∑ k, n k * c k D where
  eq_of_eqOn D D' hD := Finset.sum_congr rfl fun k _ => congrArg _ ((h k).eq_of_eqOn D D' hD)
  eq_of_homotopy H hH hb := Finset.sum_congr rfl fun k _ => congrArg _ ((h k).eq_of_homotopy H hH
    fun t ht z hz h' => hb t ht z hz (mem_iUnion_of_mem k h'))
  eq_neg D hD hb := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h k).eq_neg D hD fun z hz h' => hb z hz (mem_iUnion_of_mem k h'), mul_neg]
  eq_sum D B hD hB hBd hb := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h k).eq_sum D B hD hB hBd fun z hz h' => hb z hz (mem_iUnion_of_mem k h'),
      Finset.mul_sum]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

section Curve

omit [CompactSpace M]

variable {u : Parametrisation M} {N : ℕ} {b : Fin N → u.Domain} {A : Fin N → Set u.Domain}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsChartPartition.image_sdiff_subset (hA : IsChartPartition b A) (j : Fin N) :
    chartAt ℂ (b j) '' (A j \ u.punctures) ⊆
      (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' u.interior := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hA.subset_source j hz.1
  exact ⟨(chartAt ℂ (b j)).map_source h1, by
    rw [mem_preimage, (chartAt ℂ (b j)).left_inv h1]; exact hz.2⟩

namespace Parametrisation.IsTamedCurve

variable (hu : u.IsTamedCurve α X) (hA : IsChartPartition b A)
include hu hA

omit [T2Space M] in
/-- The regular points of a curve near a given one fill a part of the pieces. -/
theorem exists_volume_pos (hX : IsInvariantStructure X) {x : ℝ × M} (hx : x ∈ u.image)
    {W : Set (ℝ × M)} (hW : W ∈ 𝓝 x) : ∃ j, 0 < MeasureTheory.volume
      {ζ ∈ chartAt ℂ (b j) '' (A j \ u.punctures) | u.map ((chartAt ℂ (b j)).symm ζ) ∈ W ∧
        curveDeriv (planeMap ∅ (u.map ∘ (chartAt ℂ (b j)).symm)) ζ ≠ 0} := by
  obtain ⟨z₀, hz₀, rfl⟩ := hx
  have := hu.2.1
  have := hu.2.2.2.1
  have h0 : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real u.Domain
  have hi := hu.isOpen_interior
  have := Parametrisation.neBot_nhdsNE z₀
  -- a regular point near the given one
  obtain ⟨z, h1, h2⟩ : ∃ z, (∀ᶠ y in 𝓝 z, y ∈ u.interior ∧ u.map y ∈ W) ∧ curveDeriv u z ≠ 0 := by
    have h1 : ∀ᶠ y in 𝓝 z₀, y ∈ u.interior ∧ u.map y ∈ W := (Eventually.and (hi.mem_nhds hz₀)
      ((hu.2.2.2.2.1.continuousOn.continuousAt (hi.mem_nhds hz₀)).eventually hW))
    exact ((h1.eventually_nhds.filter_mono nhdsWithin_le_nhds).and
      (hu.eventually_curveDeriv_ne_zero hX hz₀)).exists
  have h3 : ∀ᶠ y in 𝓝 z, (y ∈ u.interior ∧ u.map y ∈ W) ∧ curveDeriv u y ≠ 0 := by
    refine h1.and ?_
    have h3 := eventually_nhdsWithin_iff.1
      (hu.eventually_curveDeriv_ne_zero hX h1.self_of_nhds.1)
    filter_upwards [h3] with y hy
    by_cases hyz : y = z
    exacts [hyz ▸ h2, hy hyz]
  by_contra! h4
  let χ := chartAt ℂ z
  let E (j : Fin N) : Set ℂ := {ζ ∈ chartAt ℂ (b j) '' (A j \ u.punctures) |
    u.map ((chartAt ℂ (b j)).symm ζ) ∈ W ∧
      curveDeriv (planeMap ∅ (u.map ∘ (chartAt ℂ (b j)).symm)) ζ ≠ 0}
  let T (j : Fin N) : Set ℂ := (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' χ.source
  have h5 (j : Fin N) : MeasureTheory.volume ((χ ∘ (chartAt ℂ (b j)).symm) '' (E j ∩ T j)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
      (measure_mono_null inter_subset_left (nonpos_iff_eq_zero.1 (h4 j)))
    have h5 : ContDiffOn ℂ ω (χ ∘ (chartAt ℂ (b j)).symm) (T j) := by
      simpa [contDiffPregroupoid, χ, T] using ((contDiffGroupoid ω 𝓘(ℂ)).compatible
        (chart_mem_atlas ℂ (b j)) (chart_mem_atlas ℂ z)).1
    exact ((h5.differentiableOn (by simp)).restrictScalars ℝ).mono inter_subset_right
  refine (Measure.measure_pos_of_mem_nhds MeasureTheory.volume (χ.image_mem_nhds
    (mem_chart_source ℂ z) (inter_mem h3 (χ.open_source.mem_nhds (mem_chart_source ℂ z))))).ne'
      (measure_mono_null ?_ (measure_iUnion_null h5))
  rintro _ ⟨y, ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩, rfl⟩
  obtain ⟨j, hj, -⟩ := hA.existsUnique_mem y
  have hyj := hA.subset_source j hj
  have h6 := (chartAt ℂ (b j)).left_inv hyj
  have h7 : chartAt ℂ (b j) y ∈ chartAt ℂ (b j) '' (A j \ u.punctures) := ⟨y, ⟨hj, hy1⟩, rfl⟩
  refine mem_iUnion.2 ⟨j, chartAt ℂ (b j) y, ⟨⟨h7, by rwa [h6], fun h => hy3 ?_⟩,
    (chartAt ℂ (b j)).map_source hyj, by rwa [mem_preimage, h6]⟩, congrArg χ h6⟩
  have h8 : chartAt ℂ (b j) y ∈ u.chartDomain (b j) (u.map y).2 :=
    ⟨(chartAt ℂ (b j)).map_source hyj, by rw [h6]; exact ⟨hy1, mem_extChartAt_source _⟩⟩
  rw [← h6]
  refine (hu.fderiv_inCharts_eq_zero_iff h8).1
    (((hu.isHolomorphicMap_chart (b j)).fderiv_chartMap_eq_zero_iff
      ((chartAt ℂ (b j)).isOpen_inter_preimage_symm hi) ⟨hA.image_sdiff_subset j h7, ?_⟩).2 h)
  exact h8.2.2

/-- The density of a disc on a piece is integrable, and the integral depends continuously on the
point of the disc. -/
theorem integrableOn_disc {W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × M}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hW : IsOpen W) (hΦ : IsBox X W Φ J) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) {ρ : ℂ × ℂ → ℝ} (hρ : Continuous ρ) (hρ' : HasCompactSupport ρ)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ x ∈ tsupport ρ, D z - x ∈ W) (j : Fin N) :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    let P := boxPart (fun j => chartAt ℂ (b j) '' (A j \ u.punctures)) φ Φ W j
    let G (z ζ : ℂ) := ρ (D z - inBox φ Φ W (j, ζ)) * fourDet (fderiv ℝ D z 1) (fderiv ℝ D z I)
      (boxVector φ Φ W (j, ζ)) (J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ)))
    (∀ z ∈ closedBall (0 : ℂ) 1, IntegrableOn (G z) P) ∧
      ContinuousOn (fun z => ∫ ζ in P, G z ζ) (closedBall 0 1) := by
  intro φ P G
  let U : Set ℂ := {ζ ∈ (chartAt ℂ (b j)).target ∩ (chartAt ℂ (b j)).symm ⁻¹' u.interior |
    φ j ζ ∈ Φ '' W}
  have hU0 := (chartAt ℂ (b j)).isOpen_inter_preimage_symm hu.isOpen_interior
  have hU : IsOpen U := (hu.isHolomorphicMap_chart (b j)).1.continuousOn.isOpen_inter_preimage hU0
    (hΦ.isOpen_image hW hW subset_rfl)
  have hPU : P ⊆ U := fun ζ hζ => ⟨hA.image_sdiff_subset j hζ.1, hζ.2⟩
  have hP : MeasurableSet P := by
    convert (hA.measurableSet_sdiff j).inter hU.measurableSet using 1
    exact Set.ext fun ζ => ⟨fun hζ => ⟨hζ.1, hPU hζ⟩, fun hζ => ⟨hζ.1, hζ.2.2⟩⟩
  have hK : IsCompact ((fun p : ℂ × ℂ × ℂ => D p.1 - p.2) '' (closedBall 0 1 ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall _ _).prod hρ'.isCompact).image
      ((hD.continuous.comp continuous_fst).sub continuous_snd)
  set K₁ := (fun p : ℂ × ℂ × ℂ => D p.1 - p.2) '' (closedBall 0 1 ×ˢ tsupport ρ)
  have hKW : K₁ ⊆ W := by
    rintro _ ⟨⟨z, x⟩, hz, rfl⟩
    exact h z hz.1 x hz.2
  obtain ⟨L, hL, hLU, hLP⟩ := hu.exists_isCompact_chart hA
    (hK.image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hKW)) j
  have hy (ζ : ℂ) (hζ : ζ ∈ U) := hΦ.contDiffAt_invFunOn hW hU0 (hu.isHolomorphicMap_chart (b j))
    hζ.1 hζ.2
  have h0 {f : ℂ → ℂ × ℂ} (hf : ContinuousOn f U) :
      ContinuousOn (fun p : ℂ × ℂ => f p.2) (univ ×ˢ U) :=
    hf.comp continuousOn_snd fun p hp => hp.2
  have h1 : ContinuousOn (fun ζ => inBox φ Φ W (j, ζ)) U := fun ζ hζ =>
    (hy ζ hζ).1.continuousAt.continuousWithinAt
  have h2 (v : ℂ) : ContinuousOn (fun ζ => fderiv ℝ (fun ζ => inBox φ Φ W (j, ζ)) ζ v) U :=
    fun ζ hζ => (((hy ζ hζ).1.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have h3 : ContinuousOn (fun ζ => J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))) U :=
    (h2 I).congr fun ζ hζ => (hy ζ hζ).2.2.symm
  have h4 (v : ℂ) : ContinuousOn (fun p : ℂ × ℂ => fderiv ℝ D p.1 v) (univ ×ˢ U) :=
    (((hD.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      continuous_fst).continuousOn
  refine integrableOn_of_isCompact hP hPU hL
    (fun ζ hζ => ⟨⟨(hLU hζ).1, (hLU hζ).2.1⟩, image_mono hKW (hLU hζ).2.2⟩) ((hρ.comp_continuousOn
    ((hD.continuous.comp continuous_fst).continuousOn.sub (h0 h1))).mul
      (continuousOn_fourDet (h4 1) (h4 I) (h0 (h2 1)) (h0 h3))) (isCompact_closedBall _ _)
        fun z hz ζ hζ hζL => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun hx =>
          hζL (hLP ζ hζ.1 ?_)) _
  exact ⟨_, ⟨(z, D z - inBox φ Φ W (j, ζ)), ⟨hz, hx⟩, sub_sub_cancel _ _⟩, invFunOn_eq hζ.2⟩

end Parametrisation.IsTamedCurve

end Curve

/-- **Curves in pieces**, with multiplicities. -/
theorem exists_isTiledCurrent (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    {κ : Type*} [Fintype κ] {n : κ → ℕ} (hn : ∀ k, 0 < n k) {u : κ → Parametrisation M}
    {P Q : κ → Set M →₀ ℕ} {c : κ → (ℂ → ℝ × M) → ℤ}
    (hu : ∀ k, (u k).IsTamedCurve α X ∧ (u k).HasEnds α (P k) (Q k) ∧
      IsIntersectionCount α (u k) (c k) ∧ IsDiscCount (u k).image (c k)) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (A : Fin N → Set ℂ) (φ : Fin N → ℂ → ℝ × M),
      IsTiledCurrent d A φ α X (∑ k, n k • P k) (∑ k, n k • Q k) (⋃ k, (u k).image)
        fun D => ∑ k, n k * c k D := by
  have hT (k : κ) : T2Space (u k).Domain := (hu k).1.2.1
  have hA (k : κ) : ∃ (N : ℕ) (b : Fin N → (u k).Domain) (A : Fin N → Set (u k).Domain),
      IsChartPartition b A := by
    have := (hu k).1.1
    exact exists_isChartPartition
  choose N b A hA using hA
  -- the pieces of all components
  let ι := Σ k, Fin (N k)
  let f : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A' (i : ι) : Set ℂ := chartAt ℂ (b i.1 i.2) '' (A i.1 i.2 \ (u i.1).punctures)
  let φ (i : ι) : ℂ → ℝ × M := (u i.1).map ∘ (chartAt ℂ (b i.1 i.2)).symm
  have hsum (F : ι → ℝ) : ∑ i, F (f.symm i) = ∑ k, ∑ j, F ⟨k, j⟩ :=
    (Equiv.sum_comp f.symm F).trans (Fintype.sum_sigma F)
  have hpiece (F : (ℂ → ℝ × M) → ℂ → ℝ) : pieceIntegral (fun i => n (f.symm i).1) (A' ∘ f.symm)
      (φ ∘ f.symm) F = ∑ k, n k * pieceIntegral 1 (fun j => A' ⟨k, j⟩) (fun j => φ ⟨k, j⟩) F := by
    refine (hsum fun i => n i.1 * ∫ ζ in A' i, F (φ i) ζ).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [pieceIntegral, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.one_apply, Nat.cast_one, one_mul]
  refine ⟨Fintype.card ι, fun i => n (f.symm i).1, A' ∘ f.symm, φ ∘ f.symm,
    fun i => (hA _).measurableSet_sdiff _, fun i => ?_, fun x hx W hW => ?_,
    .sum (fun k => (hu k).2.2.2) _, fun g g' hg hg' hc hc' => ?_,
    fun g a b hg ha hb => ⟨fun i => ?_, ?_⟩, fun W Φ J K D hW hΦ hJ hD hDW => ?_⟩
  · exact ⟨_, (chartAt ℂ _).isOpen_inter_preimage_symm (u _).isOpen_interior,
      (hA _).image_sdiff_subset _, fun ζ hζ => mem_iUnion_of_mem _ ⟨_, hζ.2, rfl⟩,
      (hu _).1.isHolomorphicMap_chart _⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := (hu k).1.exists_volume_pos (hA k) hX.toIsInvariantStructure hk hW
    have h1 (i : ι) (hi : i = ⟨k, j⟩) : 0 < n i.1 ∧ 0 < MeasureTheory.volume
        {ζ ∈ A' i | φ i ζ ∈ W ∧ curveDeriv (planeMap ∅ (φ i)) ζ ≠ 0} := by
      rw [hi]
      exact ⟨hn k, hj⟩
    exact ⟨f ⟨k, j⟩, h1 _ (f.symm_apply_apply _)⟩
  · rw [hpiece]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _
      ((hA k).pieceIntegral_planeJacobian_eq_zero (hu k).1 hg hg' hc hc').2
  · exact ((hA _).pieceIntegral_tamingDensity_eq hα hX (hu _).1 (hu _).2.1 hg ha hb).1 _
  · rw [hpiece, action_sum, action_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((hA k).pieceIntegral_tamingDensity_eq hα hX (hu k).1 (hu k).2.1 hg ha hb).2,
      action_nsmul, action_nsmul]
    ring
  · intro ρ ε hρ hρ0 hρε hρ1 hDW hDS
    have hρc : HasCompactSupport ρ :=
      isCompact_of_isClosed_isBounded (isClosed_tsupport ρ) (isBounded_ball.subset hρε)
    have hDρ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (x : ℂ × ℂ) (hx : x ∈ tsupport ρ) :
        D z - x ∈ W := hDW z (mem_closedBall_zero_iff.1 hz) (by simpa using hρε hx)
    let P (i : ι) : Set ℂ := {ζ ∈ A' i | φ i ζ ∈ Φ '' W}
    let y (i : ι) (ζ : ℂ) : ℂ × ℂ := invFunOn Φ W (φ i ζ)
    let G (i : ι) (z ζ : ℂ) : ℝ := ρ (D z - y i ζ) * fourDet (fderiv ℝ D z 1) (fderiv ℝ D z I)
      (fderiv ℝ (y i) ζ 1) (J (y i ζ) (fderiv ℝ (y i) ζ 1))
    have h1 (i : ι) : (∀ z ∈ closedBall (0 : ℂ) 1, IntegrableOn (G i z) (P i)) ∧
        ContinuousOn (fun z => ∫ ζ in P i, G i z ζ) (closedBall 0 1) :=
      (hu i.1).1.integrableOn_disc (hA i.1) hW hΦ hD hρ.continuous hρc hDρ i.2
    have h2 (i : ι) : IntegrableOn (fun z => ∫ ζ in P i, G i z ζ) (ball 0 1) :=
      ((h1 i).2.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have h3 (k : κ) :
        ∑ j, ∫ z in ball 0 1, ∫ ζ in P ⟨k, j⟩, G ⟨k, j⟩ z ζ = c k (Φ ∘ D) := by
      rw [← hasDiscIntegral_of_isChartPartition hα hX he (hu k).1 (hA k) (hu k).2.2.1 (hu k).2.2.2
        hW hΦ hJ hD ρ ε hρ hρ0 hρε hρ1 hDW fun z hz x hx =>
          hDS z hz x ⟨hx.1, mem_iUnion_of_mem k hx.2⟩]
      refine Eq.trans ?_ (integral_integral_boxMeasure (φ := fun j => φ ⟨k, j⟩)
        (G := fun z t => G ⟨k, t.1⟩ z t.2) (fun j => (hA k).measurableSet_sdiff j)
        measurableSet_ball (fun j z hz => (h1 ⟨k, j⟩).1 z (ball_subset_closedBall hz))
          fun j => h2 ⟨k, j⟩).symm
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.one_apply, Nat.cast_one, one_mul]; rfl
    refine (integral_integral_boxMeasure (φ := φ ∘ f.symm) (G := fun z t => G (f.symm t.1) z t.2)
      (fun i => (hA _).measurableSet_sdiff _)
      measurableSet_ball (fun i z hz => (h1 (f.symm i)).1 z (ball_subset_closedBall hz))
        fun i => h2 (f.symm i)).trans ?_
    refine (hsum fun i => n i.1 * ∫ z in ball 0 1, ∫ ζ in P i, G i z ζ).trans ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, Int.cast_natCast, ← h3, Finset.mul_sum]

/-- **Currents in pieces.** -/
theorem IsTamedCurrent.exists_isTiledCurrent (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsTamedCurrent α X p m 𝒞) :
    ∃ (c : (ℂ → ℝ × M) → ℤ) (N : ℕ) (d : Fin N → ℕ) (A : Fin N → Set ℂ) (φ : Fin N → ℂ → ℝ × M),
      IsCurrentCount α X 𝒞 c ∧ IsTiledCurrent d A φ α X p m {x | currentWeight 𝒞 x ≠ 0} c ∧
      ∀ (σ : ℤˣ) (a : ℕ → ℝ), Tendsto a atTop atTop →
        TendstoCurve α X univ (fun _ => {x | currentWeight 𝒞 x ≠ 0}) (fun _ => c)
          (fun n => (σ : ℤ) * a n) (cylinderWeight (if σ = 1 then p else m)) := by
  obtain ⟨u, P, Q, hu, rfl, rfl⟩ := h
  choose c hc hc' using fun k => exists_isIntersectionCount hα he (hu k).1
  have hn (k : ↥𝒞.support) : 0 < 𝒞 (k : Set (ℝ × M)) :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 k.2)
  have hS : {x | currentWeight 𝒞 x ≠ 0} = ⋃ k, (u k).image := by
    ext x
    rw [mem_iUnion, mem_ofPred_eq, currentWeight_ne_zero_iff]
    exact ⟨fun ⟨S, hS, hx⟩ => ⟨⟨S, hS⟩, (hu ⟨S, hS⟩).2.1.ge hx⟩,
      fun ⟨k, hx⟩ => ⟨k, k.2, (hu k).2.1.le hx⟩⟩
  rw [hS]
  obtain ⟨N, d, A, φ, h⟩ := EmbeddedContact.exists_isTiledCurrent hα he hX hn
    fun k => ⟨(hu k).1, (hu k).2.2, hc k, hc' k⟩
  refine ⟨_, N, d, A, φ, ⟨u, c, fun k => ⟨(hu k).1, (hu k).2.1, hc k⟩, fun D => rfl⟩, h,
    fun σ a ha => ?_⟩
  have h1 := tendstoCurve_sum hα hn (q := fun k => if σ = 1 then P k else Q k)
    (fun k => ?_) (fun k _ => hc' k) fun k =>
      tendstoCurve_cylinderWeight hα he hX (hu k).1 (hu k).2.2 (hc k) (hc' k) σ ha
  · split_ifs at h1 ⊢ <;> exact h1
  · split_ifs
    exacts [(hu k).2.2.isOrbitSet.1, (hu k).2.2.isOrbitSet.2]

end EmbeddedContact
