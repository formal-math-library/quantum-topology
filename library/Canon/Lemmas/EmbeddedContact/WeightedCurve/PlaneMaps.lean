/-
Holomorphic maps of the plane to the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Coincidence
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Repeats

/-!
# Holomorphic maps of the plane

For an almost complex structure on the product of the line with a three-manifold that is invariant
under translations, the critical points of a holomorphic map of the plane are isolated, and two such
maps through one point either meet only there or coincide near it.

## Main results

* `EmbeddedContact.IsHolomorphicMap.isHolomorphicOn_chartMap`: holomorphic maps in charts.
* `EmbeddedContact.IsHolomorphicMap.exists_factor`: two maps through one point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HolomorphicCurve FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {U V : Set ℂ} {φ ψ : ℂ → ℝ × M}
  {x₀ : M} {a b z : ℂ}

/-- The part of `U` that `φ` maps to the chart at `x₀`. -/
def chartPart (x₀ : M) (φ : ℂ → ℝ × M) (U : Set ℂ) : Set ℂ :=
  {z ∈ U | (φ z).2 ∈ (extChartAt (𝓡 3) x₀).source}

namespace IsHolomorphicMap

private theorem chartStructure_extChartAt {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (w : ℝ × Space) : chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v))
    (DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source x) hx) w)

private theorem chartStructure_chartStructure (hX : IsInvariantStructure X) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × Space) :
    chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x = y :=
    ⟨_, (extChartAt (𝓡 3) x₀).map_target hy, (extChartAt (𝓡 3) x₀).right_inv hy⟩
  have h1 := DFunLike.congr_fun (lineChange_comp hx (mem_extChartAt_source x)) w
  change lineChange x x₀ x (lineChange x₀ x x w) = w at h1
  rw [← h1, chartStructure_extChartAt hx, chartStructure_extChartAt hx, hX.apply_apply, map_neg]

/-- The differential in a chart. -/
private theorem fderiv_chartMap (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ z)
    (hz : (φ z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    fderiv ℝ (fun ζ : ℂ => (((φ ζ).1, extChartAt (𝓡 3) x₀ (φ ζ).2) : ℝ × Space)) z =
      (lineChange (φ z).2 x₀ (φ z).2).comp (curveDeriv (planeMap ∅ φ) z) := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (φ z').1) z ((planeMap ∅ φ).heightDeriv z) :=
    (mdifferentiableAt_fst.comp z hφ).hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (φ z').2) z ((planeMap ∅ φ).projDeriv z) :=
    (mdifferentiableAt_snd.comp z hφ).hasMFDerivAt
  rw [extChartAt_source] at hz
  have hx := hasMFDerivAt_extChartAt (I := 𝓡 3) hz
  rw [mfderiv_chartAt_eq_tangentCoordChange hz] at hx
  exact ((hasMFDerivAt_iff_hasFDerivAt.1 hf).prodMk
    (hasMFDerivAt_iff_hasFDerivAt.1 (hx.comp z hp))).fderiv

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_chartPart (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (x₀ : M) :
    IsOpen (chartPart x₀ φ U) :=
  (continuous_snd.comp_continuousOn hφ.1.continuousOn).isOpen_inter_preimage hU
    (isOpen_extChartAt_source x₀)

omit [IsManifold (𝓡 3) ∞ M] in
theorem mdifferentiableAt (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (hz : z ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ z :=
  (hφ.1.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)

/-- **Holomorphic maps in charts** are holomorphic. -/
theorem isHolomorphicOn_chartMap (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (x₀ : M) :
    IsHolomorphicOn (fun p => chartStructure X x₀ p.2)
      (fun ζ : ℂ => (((φ ζ).1, extChartAt (𝓡 3) x₀ (φ ζ).2) : ℝ × Space)) (chartPart x₀ φ U) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := hφ.1.contMDiffAt (hU.mem_nhds hz.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun ζ => extChartAt (𝓡 3) x₀ (φ ζ).2) z :=
      (contMDiffAt_extChartAt' (by simpa using hz.2)).comp z (contMDiffAt_snd.comp z h1)
    exact ((contMDiffAt_fst.comp z h1).contDiffAt.prodMk h2.contDiffAt).contDiffWithinAt
  · rw [fderiv_chartMap (hφ.mdifferentiableAt hU hz.1) hz.2]
    change lineChange _ _ _ _ + chartStructure X x₀ (extChartAt (𝓡 3) x₀ (φ z).2)
      (lineChange _ _ _ (curveDeriv (planeMap ∅ φ) z Complex.I)) = 0
    rw [chartStructure_extChartAt hz.2, ← hφ.2 z hz.1, Complex.I_mul_I, ← map_add, map_neg]
    exact (congrArg _ (add_neg_cancel _)).trans (map_zero _)

/-- The critical points in charts. -/
theorem fderiv_chartMap_eq_zero_iff (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U)
    (hz : z ∈ chartPart x₀ φ U) :
    fderiv ℝ (fun ζ : ℂ => (((φ ζ).1, extChartAt (𝓡 3) x₀ (φ ζ).2) : ℝ × Space)) z = 0 ↔
      curveDeriv (planeMap ∅ φ) z = 0 := by
  rw [fderiv_chartMap (hφ.mdifferentiableAt hU hz.1) hz.2]
  refine ⟨fun h => ?_, fun h => by rw [h, ContinuousLinearMap.comp_zero]⟩
  rw [← (curveDeriv (planeMap ∅ φ) z).id_comp, ← lineChange_comp (mem_extChartAt_source _) hz.2,
    ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_zero]

/-- **Two maps through one point**, the second one immersed, have no other common points near it, or
the first one is a holomorphic reparametrisation of the second. -/
theorem exists_factor (hX : IsInvariantStructure X) (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U)
    (hψ : IsHolomorphicMap X V ψ) (hV : IsOpen V) (ha : a ∈ U) (hb : b ∈ V) (h : φ a = ψ b)
    (hd : curveDeriv (planeMap ∅ ψ) b ≠ 0) :
    (∃ N ∈ 𝓝 a, ∃ N' ∈ 𝓝 b, ∀ z ∈ N, ∀ w ∈ N', φ z = ψ w → z = a) ∨
      ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ a ∧ θ a = b ∧ ∀ᶠ z in 𝓝 a, φ z = ψ (θ z) := by
  let x₀ := (φ a).2
  have ha' : a ∈ chartPart x₀ φ U := ⟨ha, mem_extChartAt_source _⟩
  have hb' : b ∈ chartPart x₀ ψ V := ⟨hb, h ▸ mem_extChartAt_source (φ a).2⟩
  have hi {z w : ℂ} (hz : z ∈ chartPart x₀ φ U) (hw : w ∈ chartPart x₀ ψ V) :
      (((φ z).1, extChartAt (𝓡 3) x₀ (φ z).2) : ℝ × Space) =
        (((ψ w).1, extChartAt (𝓡 3) x₀ (ψ w).2) : ℝ × Space) ↔ φ z = ψ w :=
    ⟨fun h => Prod.ext (Prod.ext_iff.1 h).1 ((extChartAt (𝓡 3) x₀).injOn hz.2 hw.2
      (Prod.ext_iff.1 h).2), fun h => by rw [h]⟩
  have hUa := (hφ.isOpen_chartPart hU x₀).mem_nhds ha'
  have hVb := (hψ.isOpen_chartPart hV x₀).mem_nhds hb'
  rcases eventually_ne_or_exists_factor (isOpen_univ.prod (isOpen_extChartAt_target x₀))
    ((hX.contDiffOn x₀).comp contDiffOn_snd fun _ hp => hp.2)
    (fun _ hp => chartStructure_chartStructure hX hp.2) (hφ.isOpen_chartPart hU x₀)
    (hψ.isOpen_chartPart hV x₀) (hφ.isHolomorphicOn_chartMap hU x₀)
    (hψ.isHolomorphicOn_chartMap hV x₀) ha' hb' ((hi ha' hb').2 h)
    (show (((φ a).1, extChartAt (𝓡 3) x₀ (φ a).2) : ℝ × Space) ∈
        univ ×ˢ (extChartAt (𝓡 3) x₀).target from
      ⟨trivial, (extChartAt (𝓡 3) x₀).map_source ha'.2⟩)
    ((hψ.fderiv_chartMap_eq_zero_iff hV hb').not.2 hd) with ⟨N, hN, N', hN', h1⟩ | ⟨θ, hθ, hθa, h1⟩
  · exact Or.inl ⟨_, inter_mem hN hUa, _, inter_mem hN' hVb, fun z hz w hw hzw =>
      h1 z hz.1 w hw.1 ((hi hz.2 hw.2).2 hzw)⟩
  · refine Or.inr ⟨θ, hθ, hθa, ?_⟩
    filter_upwards [h1, hUa, hθ.continuousAt.eventually_mem (hθa ▸ hVb)] with z hz hz1 hz2
    exact (hi hz1 hz2).1 hz

end IsHolomorphicMap

end EmbeddedContact
