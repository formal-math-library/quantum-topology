/-
An immersed chart over a rectangle of the strip of a band, and directions read in it.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity

/-!
# Immersed charts over a band

The strip over a band, with the complex structure pulled back along it, is a surface in which a
compact convex region lies in one chart, however often its image winds round the band.  That chart
is an immersed chart of the surface below, and in it a curve with a given velocity in band
coordinates has the direction of that vector under the derivative of the coordinate.

## Main results

* `FloerAnalysis.Isotopy.IsBand.exists_immersedChart`: the chart and the coordinate.
* `FloerAnalysis.Isotopy.IsBand.signedArea_fderiv_immersedCoord_pos`: the coordinate is positive.
* `FloerAnalysis.Isotopy.IsBand.turn_chartVelocity_immersed`: the directions.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- The band read in an immersed chart near a point is the coordinate. -/
theorem eventuallyEq_immersedCoord {h : ℂ → S} {O : Set ℂ} {χ : ℂ → OpenPartialHomeomorph S ℂ}
    (hh : IsImmersedChart h O χ) {ζ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hζ : ∀ p ∈ U, ζ p ∈ O ∧ h (ζ p) = G p) {p : ℝ × ℝ} (hp : p ∈ U) (hc : ContinuousAt ζ p) :
    ζ =ᶠ[𝓝 p] fun q => χ (ζ p) (G q) := by
  filter_upwards [hU.mem_nhds hp, hc.eventually_mem
    ((χ (ζ p)).open_target.mem_nhds (hh.mem_target _ (hζ p hp).1))] with q hq hqt
  rw [← (hζ q hq).2]
  exact (hh.mem_source_of_mem_target (hζ p hp).1 hqt).2.symm

namespace IsBand

variable (hG : IsBand G)
include hG

/-- The coordinate is positive. -/
theorem signedArea_fderiv_immersedCoord_pos (hpos : IsPositiveAt G 0) {h : ℂ → S} {O : Set ℂ}
    {χ : ℂ → OpenPartialHomeomorph S ℂ} (hh : IsImmersedChart h O χ) {ζ : ℝ × ℝ → ℂ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hζ : ∀ p ∈ U, ζ p ∈ O ∧ h (ζ p) = G p)
    (hζc : ContinuousOn ζ U) {p : ℝ × ℝ} (hp : p ∈ U) (hp1 : |p.2| < 1) :
    0 < signedArea (fderiv ℝ ζ p (1, 0)) (fderiv ℝ ζ p (0, 1)) := by
  obtain ⟨hpO, hpG⟩ := hζ p hp
  rw [(eventuallyEq_immersedCoord hh hU hζ hp (hζc.continuousAt (hU.mem_nhds hp))).fderiv_eq]
  exact signedArea_fderiv_pos (hh.mem_maximalAtlas _ hpO)
    ((hG.contMDiff.of_le (by simp)).contMDiffAt) (hpG ▸ (hh.mem_source hpO).1)
    (hG.bandArea_pos hpos hp1)

/-- **The direction in an immersed chart.**  A closed curve whose velocity at a point is a
non-zero real multiple of the image of `v` under the derivative of the band has there the
direction of the image of `v` under that of the coordinate. -/
theorem turn_chartVelocity_immersed {h : ℂ → S} {O : Set ℂ} {χ : ℂ → OpenPartialHomeomorph S ℂ}
    (hh : IsImmersedChart h O χ) {ζ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hζ : ∀ p ∈ U, ζ p ∈ O ∧ h (ζ p) = G p) (hζc : ContinuousOn ζ U) {p : ℝ × ℝ} (hp : p ∈ U)
    {c : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    {σ : Circle} (hσ : c σ = G p) {r : ℝ} (hr : r ≠ 0) {v : ℝ × ℝ}
    (hv : velocity c σ = r * bandDeriv G p v) :
    turn (chartVelocity (χ (ζ p)) c σ) = turn (fderiv ℝ ζ p v) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hpO, hpG⟩ := hζ p hp
  obtain ⟨hsrc, -⟩ := hh.mem_source hpO
  rw [hpG] at hsrc
  obtain ⟨-, hcv⟩ := chartVelocity_eq (hh.mem_maximalAtlas _ hpO) hc (s := σ) (hσ ▸ hsrc)
  set e := chartAt ℂ (G p)
  have he : G p ∈ e.source := mem_chart_source ℂ _
  obtain ⟨hd, -⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G p)) (hh.mem_maximalAtlas _ hpO) he
    hsrc
  set k := deriv (χ (ζ p) ∘ e.symm) (e (G p))
  have hd' : HasFDerivAt ζ (k • bandDeriv G p) p := by
    refine (((hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
      (hG.hasFDerivAt_bandDeriv p)).congr_fderiv
        (by ext <;> simp [mul_comm, k, e])).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_immersedCoord hh hU hζ hp (hζc.continuousAt (hU.mem_nhds hp)),
      hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)]
      with q hq hqe
    simp only [Function.comp_apply]
    rw [hq, show e.symm (chartAt ℂ (G p) (G q)) = G q from e.left_inv hqe]
  rw [hd'.fderiv, hcv, hσ, hv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, Index.turn_real_mul hr]

/-- **An immersed chart over a compact convex region of the strip.**  On the inner part of the
region the band has a continuously differentiable coordinate with values in one immersed chart,
also when the band carries the region several times round. -/
theorem exists_immersedChart {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) (hKs : K ⊆ bandStrip) :
    ∃ (h : ℂ → S) (O : Set ℂ) (χ : ℂ → OpenPartialHomeomorph S ℂ) (ζ : ℝ × ℝ → ℂ),
      IsImmersedChart h O χ ∧ ContDiffOn ℝ 1 ζ (interior K) ∧
      ∀ p ∈ interior K, ζ p ∈ O ∧ h (ζ p) = G p := by
  classical
  -- the strip with the structure pulled back along the band
  set P : bandStrip → S := fun q => G q with hP
  have hloc : IsLocalHomeomorph P := hG.isLocalHomeomorph_strip
  let _ : ChartedSpace ℂ bandStrip := hloc.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) ω bandStrip := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface bandStrip := {}
  have : PreconnectedSpace bandStrip :=
    Subtype.preconnectedSpace convex_bandStrip.isPreconnected
  have hdiff : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω P :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
  choose Φ hΦs hΦe using hdiff
  -- the region as part of the strip
  set emb : ℝ × ℝ → bandStrip := fun q =>
    if hq : q ∈ bandStrip then ⟨q, hq⟩ else ⟨(0, 0), by simp [mem_bandStrip]⟩ with hemb
  have hval : ∀ q ∈ bandStrip, (emb q : ℝ × ℝ) = q := fun q hq => by simp [hemb, hq]
  have hembc : ContinuousOn emb K :=
    IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun q hq => hval q (hKs hq))
  obtain ⟨φ, hφ, hsrc⟩ := exists_chart_of_injOn hKc hK hne hembc fun q hq q' hq' he => by
    rw [← hval q (hKs hq), ← hval q' (hKs hq'), he]
  set χ : ℂ → OpenPartialHomeomorph S ℂ := fun z =>
    (Φ (φ.symm z)).toOpenPartialHomeomorph.symm.trans φ with hχdef
  have hh : IsImmersedChart (fun z => P (φ.symm z)) φ.target χ := by
    refine ⟨φ.open_target, fun z _ => ?_, fun z hz => ⟨hz, hΦs _⟩,
      fun z _ w hw => (hΦe _ hw.2).symm⟩
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp
        ((Φ (φ.symm z)).contMDiffOn_invFun.mono fun q hq => hq.1) fun q hq => hq.2
    · exact (Φ (φ.symm z)).contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun q hq => hq.1) fun q hq => hq.2
  set ζ : ℝ × ℝ → ℂ := fun q => φ (emb q)
  have hζ : ∀ q ∈ interior K, ζ q ∈ φ.target ∧ P (φ.symm (ζ q)) = G q := fun q hq => by
    have hs := hsrc (mem_image_of_mem emb hq)
    refine ⟨φ.map_source hs, ?_⟩
    rw [show φ.symm (ζ q) = emb q from φ.left_inv hs]
    show G (emb q) = G q
    rw [hval q (hKs (interior_subset hq))]
  have hζc : ContinuousOn ζ (interior K) :=
    φ.continuousOn.comp (hembc.mono interior_subset) fun q hq => hsrc (mem_image_of_mem emb hq)
  refine ⟨_, _, χ, ζ, hh, fun q hq => ?_, hζ⟩
  obtain ⟨hqO, hqG⟩ := hζ q hq
  have hd : ContDiffAt ℝ 1 (fun r => χ (ζ q) (G r)) q :=
    contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas
      (mem_maximalAtlas_real (hh.mem_maximalAtlas _ hqO))
      (hqG ▸ (hh.mem_source hqO).1)).of_le (by simp)).comp q
        ((hG.contMDiff.of_le (by simp)).contMDiffAt))
  exact (hd.congr_of_eventuallyEq (eventuallyEq_immersedCoord hh isOpen_interior hζ hq
    (hζc.continuousAt (isOpen_interior.mem_nhds hq)))).contDiffWithinAt

end IsBand

end FloerAnalysis.Isotopy
