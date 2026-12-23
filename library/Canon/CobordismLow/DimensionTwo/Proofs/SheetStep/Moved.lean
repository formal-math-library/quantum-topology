import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitJet
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Box

/-!
# Sheet boxes under small moves

The conditions of a sheet box hold on a compact set, so they survive moves which change the
time component of the second vector and the second orbit derivative by little and keep the label
on the second vector.

## Main results

* `CobordismLow.DimensionTwo.Framed.SheetBox.exists_moved`.
-/

open CategoryTheory Set Metric Canon.Bordism
open CobordismLow.Generic (Move)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The time component of the second vector and the second orbit derivative are continuous on the
domain of an extension. -/
theorem IsFrameExtension.continuousOn_orbitSecond (hf : IsFrameExtension x W f) :
    ContinuousOn (fun q ↦ (f q 1).2 1) W ∧ ContinuousOn (orbitSecond f) W :=
  ⟨(hf.continuousOn_lieIter_lastTime 1).congr fun q _ ↦ (lieIter_lastTimeCoord f q).1.symm,
    (hf.continuousOn_lieIter_lastTime 2).congr fun q _ ↦ (lieIter_lastTimeCoord f q).2.1.symm⟩

/-- **Moved sheet boxes.** Small moves carry a sheet box to one with the same square, parameters
and core. -/
theorem SheetBox.exists_moved (hf : IsFrameExtension x W f) (B : SheetBox x W f) :
    ∃ η > 0, ∀ {F : Move 2 N (Canon.TopologicalSimplex b.len)}
      {y : StructuredFamily (fieldStructure labelType) m k b}
      {W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
      {f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N},
      IsMovedExtension F x W f y W' f' →
      (∀ q ∈ W, inclPoint N q ∈ x.family.total →
        |(f' (F.chartMap q, q.2) 1).2 1 - (f q 1).2 1| < η ∧
          |orbitSecond f' (F.chartMap q, q.2) - orbitSecond f q| < η) →
      (∀ q, ∀ (h : inclPoint N q ∈ x.family.total)
        (h' : inclPoint N (F.chartMap q, q.2) ∈ y.family.total),
        (value y ⟨_, h'⟩).2.2 = (value x ⟨_, h⟩).2.2) →
      ∃ B' : SheetBox y W' f', B'.radius = B.radius ∧ B'.params = B.params ∧
        B'.coreParams = B.coreParams ∧ (∀ q, B'.chart q = F.chartMap (B.chart q, q.2)) ∧
        ∀ q, (F.chartMap q, q.2) ∈ B'.core ↔ q ∈ B.core := by
  have hr := B.radius_pos
  have hsub : closedBall 0 (3 * B.radius / 4) ×ˢ B.coreParams ⊆
      ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball (by linarith)) B.coreParams_subset
  obtain ⟨hc₁, hc₂⟩ := hf.continuousOn_orbitSecond
  have hchart : ContinuousOn (fun q ↦ (B.chart q, q.2)) (ball 0 B.radius ×ˢ B.params) :=
    B.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd
  have hWmem : MapsTo (fun q ↦ (B.chart q, q.2)) (ball 0 B.radius ×ˢ B.params) W := fun q hq ↦
    B.domain_subset (B.mem_domain q hq)
  have hK : IsCompact (closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ B.coreParams) :=
    (isCompact_closedBall _ _).prod B.isCompact_coreParams
  obtain ⟨η₁, hη₁, hle₁⟩ := hK.exists_forall_le' (a := (0 : ℝ))
    (f := fun q ↦ B.sign * orbitSecond f (B.chart q, q.2))
    (continuousOn_const.mul ((hc₂.comp hchart hWmem).mono hsub)) B.curved
  let E : Set (ℝ × Canon.TopologicalSimplex b.len) :=
    Icc (-(3 * B.radius / 4)) (3 * B.radius / 4) ×ˢ B.coreParams
  have hE : IsCompact E := isCompact_Icc.prod B.isCompact_coreParams
  have hpt : ∀ v ∈ Icc (-(B.radius / 2)) (B.radius / 2), ∀ z ∈ E,
      ((v, z.1), z.2) ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params := fun v hv z hz ↦ by
    refine ⟨?_, B.coreParams_subset hz.2⟩
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hedge : ∀ v ∈ Icc (-(B.radius / 2)) (B.radius / 2), ContinuousOn
      (fun z : ℝ × Canon.TopologicalSimplex b.len ↦
        B.sign * (f (B.chart ((v, z.1), z.2), z.2) 1).2 1) E := fun v hv ↦
    continuousOn_const.mul ((hc₁.comp hchart hWmem).comp (g := fun q ↦ (f (B.chart q, q.2) 1).2 1)
      (f := fun z : ℝ × Canon.TopologicalSimplex b.len ↦ ((v, z.1), z.2)) (by fun_prop)
      fun z hz ↦ hpt v hv z hz)
  have hlo : -(B.radius / 2) ∈ Icc (-(B.radius / 2)) (B.radius / 2) := ⟨le_rfl, by linarith⟩
  have hhi : B.radius / 2 ∈ Icc (-(B.radius / 2)) (B.radius / 2) := ⟨by linarith, le_rfl⟩
  obtain ⟨η₂, hη₂, hle₂⟩ := hE.exists_forall_le' (a := (0 : ℝ)) (hedge _ hlo).neg
    fun z hz ↦ neg_pos.2 (B.edges z.1 hz.1 z.2 hz.2).1
  obtain ⟨η₃, hη₃, hle₃⟩ := hE.exists_forall_le' (a := (0 : ℝ)) (hedge _ hhi)
    fun z hz ↦ (B.edges z.1 hz.1 z.2 hz.2).2
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃),
    fun {F y W' f'} hM hsmall hlab ↦ ?_⟩
  obtain ⟨B', hB₁, hB₂, hB₃, hB₄, hB₅⟩ := hM.exists_orbitBox B.toOrbitBox
  have hkey : ∀ {u u' e : ℝ}, |u' - u| < e → e ≤ B.sign * u → 0 < B.sign * u' :=
    fun {u u' e} h h' ↦ by
    have := abs_lt.1 h
    rcases B.sign_eq with s | s <;> rw [s] at h' ⊢ <;> linarith
  have hkey' : ∀ {u u' e : ℝ}, |u' - u| < e → e ≤ -(B.sign * u) → B.sign * u' < 0 :=
    fun {u u' e} h h' ↦ by
    have := abs_lt.1 h
    rcases B.sign_eq with s | s <;> rw [s] at h' ⊢ <;> linarith
  have hat : ∀ q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params,
      |(f' (B'.chart q, q.2) 1).2 1 - (f (B.chart q, q.2) 1).2 1| < min η₁ (min η₂ η₃) ∧
        |orbitSecond f' (B'.chart q, q.2) - orbitSecond f (B.chart q, q.2)| <
          min η₁ (min η₂ η₃) := fun q hq ↦ by
    rw [hB₄]
    exact hsmall _ (hWmem hq) (B.mem_total q hq)
  refine ⟨{ B' with
    sign := B.sign
    sign_eq := B.sign_eq
    curved := fun q hq ↦ ?_
    label_ne_zero := fun hs q hq ↦ ?_
    edges := fun X hX p hp ↦ ?_ }, hB₁, hB₂, hB₃, hB₄, hB₅⟩
  · rw [hB₁, hB₃] at hq
    exact hkey (hat q (hsub hq)).2 ((min_le_left _ _).trans (hle₁ q hq))
  · rw [hB₁, hB₃] at hq
    rw [hB₄]
    intro h
    rw [hlab (B.chart q, q.2) (B.mem_total q (hsub hq)) h]
    exact B.label_ne_zero hs q hq _
  · rw [hB₁, hB₃] at *
    exact ⟨hkey' (hat _ (hpt _ hlo (X, p) ⟨hX, hp⟩)).1
        (((min_le_right _ _).trans (min_le_left _ _)).trans (hle₂ (X, p) ⟨hX, hp⟩)),
      hkey (hat _ (hpt _ hhi (X, p) ⟨hX, hp⟩)).1
        (((min_le_right _ _).trans (min_le_right _ _)).trans (hle₃ (X, p) ⟨hX, hp⟩))⟩

end CobordismLow.DimensionTwo.Framed
