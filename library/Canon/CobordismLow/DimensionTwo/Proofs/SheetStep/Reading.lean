import Canon.CobordismLow.DimensionTwo.Proofs.Framed.BoxData
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.PlaneChart
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Criterion

/-!
# Framed points read in the plane coordinates of a box of orbits

In the plane coordinates of a box of orbits the first vector of the frame is `α ∂_x + β ∂_v` with
continuous coefficients, `α` nowhere zero, and the second is `∂_v`.  A point of the box is then
framed exactly when, if the last time is critical there, its jet with the values of the label on
the coordinate vectors is framed.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.OrbitBox.planeLabel`: the label on the coordinate vectors.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_frameCoefficients`.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.isCriticalIn_isFramed_iff`.
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed.OrbitBox

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  (B : OrbitBox x W f)

/-- The points of a box with their parameters vary continuously. -/
theorem continuousOn_planePoint :
    ContinuousOn (fun q ↦ (B.planeChart q, q.2)) (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) :=
  B.isSmoothAlongFibres_planeChart.continuousOn.prodMk continuousOn_snd

/-- **The frame in plane coordinates.** The first vector of the frame has continuous coefficients
in plane coordinates, the one across the orbits nowhere zero. -/
theorem exists_frameCoefficients (hN : Generic.IsChartBound x.family N)
    (hf : IsFrameExtension x W f) :
    ∃ α β : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ,
      ContinuousOn α (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) ∧
      ContinuousOn β (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) ∧
      ∀ q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params, α q ≠ 0 ∧
        fibreDeriv B.planeChart q (α q, β q) = f (B.planeChart q, q.2) 0 := by
  let U : Set ((ℝ × ℝ) × Canon.TopologicalSimplex b.len) := ball 0 B.radius ×ˢ B.params
  let w : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ × ℝ := fun q ↦
    (fibreDeriv B.coord (B.planeChart q, q.2) (f (B.planeChart q, q.2) 0)).swap
  have hmaps : MapsTo (fun q ↦ (B.planeChart q, q.2)) U B.domain := fun _ hq ↦
    B.planeChart_mem_domain hq
  have hw : ContinuousOn w U :=
    continuous_swap.comp_continuousOn
      (((B.isSmoothAlongFibres_coord.fibreDeriv B.isOpen_domain).continuousOn.comp
        B.continuousOn_planePoint hmaps).clm_apply
        ((continuous_apply 0).comp_continuousOn (hf.2.1.continuousOn.comp
          B.continuousOn_planePoint fun q hq ↦ B.domain_subset (hmaps hq))))
  refine ⟨fun q ↦ (w q).1, fun q ↦ (w q).2, hw.fst, hw.snd, fun q hq ↦ ?_⟩
  have hW := B.domain_subset (hmaps hq)
  have hmem := B.planeChart_mem_total hq
  -- the coordinates invert the derivative of the chart
  have hinv : ∀ v, fibreDeriv B.coord (B.planeChart q, q.2) (fibreDeriv B.planeChart q v) =
      v.swap := fun v ↦ by
    have hc := HasFDerivAt.comp (g := fun y ↦ B.coord (y, q.2)) q.1
      (B.isSmoothAlongFibres_coord.hasFDerivAt (hmaps hq))
      (B.isSmoothAlongFibres_planeChart.hasFDerivAt hq)
    have he : (fun e ↦ B.coord (B.planeChart (e, q.2), q.2)) =ᶠ[𝓝 q.1] Prod.swap := by
      filter_upwards [isOpen_ball.mem_nhds hq.1] with e he
      exact B.coord_chart _ (B.swap_mem (q := (e, q.2)) ⟨he, hq.2⟩)
    exact DFunLike.congr_fun (hc.unique ((((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt).congr_of_eventuallyEq he)) v
  -- the first vector is in the image of the derivative of the chart
  obtain ⟨c, hc⟩ := B.exists_eq_sum_frame hN hf hq (1, 0)
  rw [Fin.sum_univ_two, ← B.fibreDeriv_planeChart hq] at hc
  have hc0 : c 0 ≠ 0 := fun h0 ↦ by
    have he : fibreDeriv B.planeChart q (1, 0) = fibreDeriv B.planeChart q (c 1 • (0, 1)) := by
      rw [map_smul, hc, h0, zero_smul, zero_add]
    simpa using congrArg Prod.fst (B.injective_fibreDeriv_planeChart hq he)
  have hf0 : f (B.planeChart q, q.2) 0 =
      fibreDeriv B.planeChart q ((c 0)⁻¹ • ((1, 0) - c 1 • (0, 1))) := by
    rw [map_smul, map_sub, map_smul, hc, add_sub_cancel_right, inv_smul_smul₀ hc0]
  have hwq : w q = (c 0)⁻¹ • ((1, 0) - c 1 • (0, 1)) := by
    simp only [w]
    rw [hf0, hinv, Prod.swap_swap]
  show (w q).1 ≠ 0 ∧ fibreDeriv B.planeChart q (w q) = _
  rw [hwq]
  exact ⟨by simpa using hc0, hf0.symm⟩

open Classical in
/-- The values of the label on the coordinate vectors, the first vector of the frame being
`α ∂_x + β ∂_v` and the second `∂_v`. -/
def planeLabel (α β : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ)
    (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) : ℝ × ℝ :=
  if h : inclPoint N (B.planeChart q, q.2) ∈ x.family.total then
    (((value x ⟨_, h⟩).2.1 - β q * (value x ⟨_, h⟩).2.2) / α q, (value x ⟨_, h⟩).2.2)
  else 0

variable {α β : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ}
  {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len}

/-- The label on the coordinate vectors at a point of the box. -/
theorem planeLabel_eq (h : inclPoint N (B.planeChart q, q.2) ∈ x.family.total) :
    B.planeLabel α β q =
      (((value x ⟨_, h⟩).2.1 - β q * (value x ⟨_, h⟩).2.2) / α q, (value x ⟨_, h⟩).2.2) :=
  dif_pos h

/-- The label on the coordinate vectors varies continuously on the box. -/
theorem continuousOn_planeLabel
    (hα : ContinuousOn α (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params))
    (hβ : ContinuousOn β (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params))
    (hne : ∀ q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params, α q ≠ 0) :
    ContinuousOn (B.planeLabel α β) (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let pt : ↥(ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) → x.family.total := fun q ↦
    ⟨_, B.planeChart_mem_total q.2⟩
  have hpt : Continuous pt := Continuous.subtype_mk ((continuous_inclPoint N).comp
    (continuousOn_iff_continuous_domRestrict.1 B.continuousOn_planePoint)) _
  have hlab := ((x.str : TangentField labelType x.family.total).continuous_value.comp hpt).snd
  refine (((hlab.fst.sub ((continuousOn_iff_continuous_domRestrict.1 hβ).mul hlab.snd)).div
    (continuousOn_iff_continuous_domRestrict.1 hα) fun q ↦ hne q.1 q.2).prodMk hlab.snd).congr
      fun q ↦ ?_
  exact (B.planeLabel_eq (B.planeChart_mem_total q.2)).symm

/-- **Framed points of a box.** A point of the box is framed exactly when, if the last time is
critical there, the jet in plane coordinates with the label on the coordinate vectors is framed,
whatever the slope. -/
theorem isCriticalIn_isFramed_iff (hN : Generic.IsChartBound x.family N)
    (hf : IsFrameExtension x W f) (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params)
    (hα : α q ≠ 0) (hαβ : fibreDeriv B.planeChart q (α q, β q) = f (B.planeChart q, q.2) 0)
    (slope : ℝ × ℝ →L[ℝ] ℝ) :
    IsCriticalIn CriticalData.IsFramed x
        ⟨inclPoint N (B.planeChart q, q.2), B.planeChart_mem_total hq⟩ ↔
      (fibreDeriv B.time q = 0 →
        (ofJet (planeJet B.time slope (B.planeLabel α β q) q)).IsFramed) := by
  have hmem := B.planeChart_mem_total hq
  have hW := B.domain_subset (B.planeChart_mem_domain hq)
  have hp : inclLinear 2 N (B.planeChart q) = (inclPoint N (B.planeChart q, q.2)).1 := by
    rw [inclPoint_eq]
  have key : ∀ c, IsFrameChart (fibre x.family.total q.2)
      (inclPoint N (B.planeChart q, q.2)).1 (value x ⟨_, hmem⟩).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
      ((criticalData c (value x ⟨_, hmem⟩).2).IsFramed ↔
        (ofJet (planeJet B.time slope (B.planeLabel α β q) q)).IsFramed) := fun c hc hcrit ↦ by
    refine (isFramed_criticalData_box (isOpen_ball.prod B.isOpen_params)
      B.isSmoothAlongFibres_planeChart hq ⟨_, hmem⟩ hp (fun e he ↦ ?_) hα
      (β := β q) ?_ ?_ hc hcrit).2.trans ?_
    · have h := B.planeChart_mem_total he
      rw [inclPoint_eq] at h
      exact h
    · rw [hαβ, hf.2.2 _ hW hmem]
    · rw [B.fibreDeriv_planeChart hq, hf.2.2 _ hW hmem]
    · rw [B.planeLabel_eq hmem]
      exact Iff.rfl
  have hcrit_iff : fibreDeriv B.time q = 0 ↔ (B.planeChart q, q.2) ∈ criticalSet x N :=
    (B.mem_criticalSet_iff hN hf hq).symm
  refine ⟨fun h h0 ↦ ?_, fun h c hc hcrit ↦
    (key c hc hcrit).2 (h (hcrit_iff.2 ⟨hmem, (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit⟩))⟩
  obtain ⟨c, hc⟩ := Slices.exists_isFrameChart x ⟨_, hmem⟩
  have hcrit := (Slices.fderiv_lastTime_eq_zero_iff hc).2 (hcrit_iff.1 h0).2
  exact (key c hc hcrit).1 (h c hc hcrit)

end CobordismLow.DimensionTwo.Framed.OrbitBox
