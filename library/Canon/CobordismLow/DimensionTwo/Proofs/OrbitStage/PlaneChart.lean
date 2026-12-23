import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitBox
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CriticalFamilies
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Boxes of orbits in plane coordinates

The chart of a box of orbits is read with the coordinate across the orbits first, so that the
second vector is the derivative along the second coordinate.  The last time in these coordinates
is critical exactly at the critical points, and its derivatives along the second coordinate are
those along the orbits.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.OrbitBox.planeChart`, `OrbitBox.time`.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.mem_criticalSet_iff`: critical points.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.mixedPartial_time`: orbit derivatives.
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The chart of a box in plane coordinates: across the orbits, then along them. -/
def OrbitBox.planeChart (B : OrbitBox x W f)
    (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) : Coords N :=
  B.chart (q.1.swap, q.2)

/-- The last time in plane coordinates. -/
def OrbitBox.time (B : OrbitBox x W f) (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) : ℝ :=
  (B.planeChart q).2 1

namespace OrbitBox

variable (B : OrbitBox x W f) {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len}

/-- Exchanging the coordinates keeps the square. -/
theorem swap_mem (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    (q.1.swap, q.2) ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params := by
  refine ⟨?_, hq.2⟩
  have h := hq.1
  simp only [mem_ball_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap] at h ⊢
  rwa [max_comm]

/-- The plane chart stays in the domain. -/
theorem planeChart_mem_domain (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    (B.planeChart q, q.2) ∈ B.domain :=
  B.mem_domain _ (B.swap_mem hq)

/-- The plane chart stays in the members. -/
theorem planeChart_mem_total (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    inclPoint N (B.planeChart q, q.2) ∈ x.family.total :=
  B.mem_total _ (B.swap_mem hq)

/-- The plane chart is smooth along the fibres. -/
theorem isSmoothAlongFibres_planeChart :
    IsSmoothAlongFibres B.planeChart (ball 0 B.radius ×ˢ B.params) :=
  (B.isSmoothAlongFibres_chart.comp_right (isOpen_ball.prod B.isOpen_params)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))).mono
      fun _ hq ↦ B.swap_mem hq

/-- The last time in plane coordinates is smooth along the fibres. -/
theorem isSmoothAlongFibres_time :
    IsSmoothAlongFibres B.time (ball 0 B.radius ×ˢ B.params) :=
  B.isSmoothAlongFibres_planeChart.comp_left (lastTimeLinear N)

/-- Along the second coordinate the plane chart runs with the second vector. -/
theorem fibreDeriv_planeChart (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    fibreDeriv B.planeChart q (0, 1) = f (B.planeChart q, q.2) 1 := by
  have h := (B.isSmoothAlongFibres_chart.hasFDerivAt (B.swap_mem hq)).comp (f := Prod.swap) q.1
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  show fderiv ℝ (fun e ↦ B.chart (e.swap, q.2)) q.1 (0, 1) = _
  rw [show fderiv ℝ (fun e ↦ B.chart (e.swap, q.2)) q.1 = _ from h.fderiv]
  exact B.fibreDeriv_chart _ (B.swap_mem hq)

/-- The plane chart is immersive: the coordinates invert it. -/
theorem injective_fibreDeriv_planeChart (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    Function.Injective (fibreDeriv B.planeChart q) := by
  have hc := HasFDerivAt.comp (g := fun y ↦ B.coord (y, q.2)) q.1
    (B.isSmoothAlongFibres_coord.hasFDerivAt (B.planeChart_mem_domain hq))
    (B.isSmoothAlongFibres_planeChart.hasFDerivAt hq)
  have he : (fun e ↦ B.coord (B.planeChart (e, q.2), q.2)) =ᶠ[𝓝 q.1] Prod.swap := by
    filter_upwards [isOpen_ball.mem_nhds hq.1] with e he
    exact B.coord_chart _ (B.swap_mem (q := (e, q.2)) ⟨he, hq.2⟩)
  have h := hc.unique ((((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt).congr_of_eventuallyEq he)
  refine Function.Injective.of_comp (f := fibreDeriv B.coord (B.planeChart q, q.2)) fun u v huv ↦ ?_
  have hu := (DFunLike.congr_fun h u).symm.trans (huv.trans (DFunLike.congr_fun h v))
  exact Prod.ext (congrArg Prod.snd hu) (congrArg Prod.fst hu)

/-- The differential of the time is the time component of that of the chart. -/
theorem fderiv_time (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) (w : ℝ × ℝ) :
    fderiv ℝ (fun e ↦ B.time (e, q.2)) q.1 w = (fibreDeriv B.planeChart q w).2 1 := by
  let π := lastTimeLinear N
  exact DFunLike.congr_fun (π.hasFDerivAt.comp q.1
    (B.isSmoothAlongFibres_planeChart.hasFDerivAt hq)).fderiv w

/-- The derivatives of the chart are combinations of the frame. -/
theorem exists_eq_sum_frame (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) (v : ℝ × ℝ) :
    ∃ c : Fin 2 → ℝ, fibreDeriv B.planeChart q v = ∑ i, c i • f (B.planeChart q, q.2) i := by
  have hmem := B.planeChart_mem_total hq
  have hW := B.domain_subset (B.planeChart_mem_domain hq)
  have hev : {e | inclPoint N (B.planeChart (e, q.2), q.2) ∈ x.family.total} ∈ 𝓝 q.1 :=
    mem_of_superset (isOpen_ball.mem_nhds hq.1)
      fun e he ↦ B.planeChart_mem_total (q := (e, q.2)) ⟨he, hq.2⟩
  have hcone : fibreDeriv B.planeChart q v ∈ tangentConeAt ℝ
      {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} (B.planeChart q) :=
    tangentConeAt_mono (image_subset_iff.2 fun e he ↦ he)
      ((B.isSmoothAlongFibres_planeChart.hasFDerivAt hq).hasFDerivWithinAt.mapsTo_tangent_cone
        (show v ∈ tangentConeAt ℝ
            {e | inclPoint N (B.planeChart (e, q.2), q.2) ∈ x.family.total} q.1 by
          rw [tangentConeAt_of_mem_nhds hev]; trivial))
  have hvert : inclLinear 2 N (fibreDeriv B.planeChart q v) ∈ verticalTangent x.family.total
      (inclPoint N (B.planeChart q, q.2)) := by
    rw [verticalTangent_inclPoint hN.zero]
    exact Submodule.mem_map_of_mem (Submodule.subset_span hcone)
  rw [← Slices.span_frame_eq x ⟨_, hmem⟩] at hvert
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvert
  refine ⟨c, ?_⟩
  have h := congrArg (projLinear 2 N) hc
  simpa [map_sum, hf.2.2 _ hW hmem, projLinear_inclLinear] using h.symm

/-- **Critical points.** A point of the box is critical exactly when the differential of the time
there vanishes. -/
theorem mem_criticalSet_iff (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :
    (B.planeChart q, q.2) ∈ criticalSet x N ↔ fderiv ℝ (fun e ↦ B.time (e, q.2)) q.1 = 0 := by
  have hmem := B.planeChart_mem_total hq
  have hW := B.domain_subset (B.planeChart_mem_domain hq)
  have hspan := B.exists_eq_sum_frame hN hf hq
  have hv : ∀ i, ((value x ⟨_, hmem⟩).1 i).2 1 = (f (B.planeChart q, q.2) i).2 1 := fun i ↦ by
    rw [hf.2.2 _ hW hmem i]
    simp [inclLinear]
  refine ⟨fun ⟨_, h⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ⟨hmem, fun i ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := hspan v
    rw [B.fderiv_time hq, hc]
    simp [Fin.sum_univ_two, ← hv, h]
  · have hh : ∀ w, (fibreDeriv B.planeChart q w).2 1 = 0 := fun w ↦ by
      rw [← B.fderiv_time hq, h]
      rfl
    have h1 : (f (B.planeChart q, q.2) 1).2 1 = 0 := by
      rw [← B.fibreDeriv_planeChart hq]
      exact hh _
    obtain ⟨c, hc⟩ := hspan (1, 0)
    have hc0 : c 0 ≠ 0 := fun h0 ↦ by
      have he : fibreDeriv B.planeChart q (1, 0) = fibreDeriv B.planeChart q (c 1 • (0, 1)) := by
        rw [map_smul, B.fibreDeriv_planeChart hq, hc, Fin.sum_univ_two, h0, zero_smul, zero_add]
      simpa using congrArg Prod.fst (B.injective_fibreDeriv_planeChart hq he)
    rw [hv]
    fin_cases i
    · have := hh (1, 0)
      rw [hc] at this
      simpa [Fin.sum_univ_two, h1, hc0] using this
    · exact h1

/-- Along the second coordinate a function on the ambient space is differentiated along the second
vector. -/
theorem planePartial_comp (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params)
    {g : Coords N × Canon.TopologicalSimplex b.len → ℝ}
    (hg : DifferentiableAt ℝ (fun e ↦ g (e, q.2)) (B.planeChart q)) {G : ℝ × ℝ → ℝ}
    (hG : G =ᶠ[𝓝 q.1] fun e ↦ g (B.planeChart (e, q.2), q.2)) :
    planePartial true G q.1 = fibreDeriv g (B.planeChart q, q.2)
      (f (B.planeChart q, q.2) 1) := by
  rw [planePartial, hG.fderiv_eq, ← B.fibreDeriv_planeChart hq,
    (show HasFDerivAt (fun e ↦ g (B.planeChart (e, q.2), q.2)) _ q.1 from
      HasFDerivAt.comp (g := fun z ↦ g (z, q.2)) q.1 hg.hasFDerivAt
        (B.isSmoothAlongFibres_planeChart.hasFDerivAt hq)).fderiv]
  rfl

/-- **Orbit derivatives.** The derivatives of the time along the second coordinate are those along
the orbits. -/
theorem mixedPartial_time (hf : IsFrameExtension x W f)
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) {G : ℝ × ℝ → ℝ}
    (hG : G =ᶠ[𝓝 q.1] fun e ↦ B.time (e, q.2)) :
    mixedPartial 0 1 G q.1 = (f (B.planeChart q, q.2) 1).2 1 ∧
      mixedPartial 0 2 G q.1 = orbitSecond f (B.planeChart q, q.2) ∧
      mixedPartial 0 3 G q.1 = orbitThird f (B.planeChart q, q.2) := by
  obtain ⟨hW, hfs, -⟩ := hf
  let π := lastTimeLinear N
  have hV : IsSmoothAlongFibres (fun p ↦ f p 1) W :=
    hfs.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1)
  have hv : IsSmoothAlongFibres (fun p ↦ (f p 1).2 1) W := hV.comp_left π
  have hs : IsSmoothAlongFibres (orbitSecond f) W :=
    isSmoothAlongFibres_clm_apply (hv.fibreDeriv hW) hV hW
  have hd : ∀ {g : Coords N × Canon.TopologicalSimplex b.len → ℝ}, IsSmoothAlongFibres g W →
      ∀ e ∈ ball (0 : ℝ × ℝ) B.radius,
        DifferentiableAt ℝ (fun z ↦ g (z, q.2)) (B.planeChart (e, q.2)) := fun hg e he ↦
    (hg.1 _ (B.domain_subset (B.planeChart_mem_domain (q := (e, q.2)) ⟨he, hq.2⟩))).differentiableAt
      (by simp)
  have hnhds := isOpen_ball.mem_nhds hq.1
  have h1 : mixedPartial 0 1 G =ᶠ[𝓝 q.1] fun e ↦ (f (B.planeChart (e, q.2), q.2) 1).2 1 := by
    filter_upwards [hG.eventuallyEq_nhds, hnhds] with e he heO
    exact (B.planePartial_comp (q := (e, q.2)) ⟨heO, hq.2⟩ (g := fun p ↦ p.1.2 1)
      π.differentiableAt he).trans (DFunLike.congr_fun π.fderiv _)
  have h2 : mixedPartial 0 2 G =ᶠ[𝓝 q.1] fun e ↦ orbitSecond f (B.planeChart (e, q.2), q.2) := by
    filter_upwards [h1.eventuallyEq_nhds, hnhds] with e he heO
    exact B.planePartial_comp (q := (e, q.2)) ⟨heO, hq.2⟩ (g := fun p ↦ (f p 1).2 1)
      (hd hv e heO) he
  exact ⟨h1.eq_of_nhds, h2.eq_of_nhds,
    B.planePartial_comp hq (g := orbitSecond f) (hd hs _ hq.1) h2⟩

end OrbitBox

end CobordismLow.DimensionTwo.Framed
