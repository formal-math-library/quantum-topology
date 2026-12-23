import Canon.CobordismGeneral.Generation.Proofs.Data.AxisRows
import Canon.CobordismGeneral.Generation.Proofs.Slopes.AxisOpen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The room of second derivatives along the axis of data

Data of births which differ only in rows with one time before the last keep the conditions of the
step and along the axis on the line between them.  The conditions along the axis are open, so data
which meet them without second derivative have room: they meet them for every second derivative
below a bound which is continuous in the data, whatever the positive cubic coefficient.

## Main definitions

* `CobordismGeneral.Generation.axisRoom H T L`: the distance from the data which fail.

## Main results

* `axisStep_birthJet_segment`, `birthStep_birthJet_segment`: lines of rows.
* `axisRoom_pos`, `axisStep_of_lt_axisRoom`, `continuous_axisRoom`: the room.
-/

open Matrix Set Metric
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData
open CobordismGeneral.Shear (lowerTimes)

variable {n j : ℕ} {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}
  {T T' : Coord (n + 1) →L[ℝ] Coord n} {L : Fin (n + 1) → Coord (n + 1)} {c d t : ℝ}

/-- The time before the last of rows between two with the same. -/
theorem birthAxis_segment (hax : birthAxis T' = birthAxis T) :
    birthAxis ((1 - t) • T + t • T') = birthAxis T := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have e := DFunLike.congr_fun hax u
  simp only [birthAxis, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at e ⊢
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, e]
  ring

/-- The jets of rows with one time before the last differ only in the slope. -/
theorem ofJet_birthJet_congr (hax : birthAxis T' = birthAxis T) :
    ofJet (birthJet H T' L c d) =
      { ofJet (birthJet H T L c d) with slope := fun u ↦ lowerTimes (T' u) } := by
  simp [ofJet, birthJet, hax]

/-- The differential of the times between two. -/
theorem lowerTimes_segment :
    (fun u ↦ lowerTimes (((1 - t) • T + t • T') u)) =
      (1 - t) • (fun u ↦ lowerTimes (T u)) + t • fun u ↦ lowerTimes (T' u) := by
  funext u
  simp

/-- **The conditions along the axis on a line of rows** with one time before the last. -/
theorem axisStep_birthJet_segment (hax : birthAxis T' = birthAxis T) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (ofJet (birthJet H T L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L c d)).IsAxisSlope j)
    (h' : (ofJet (birthJet H T' L c d)).IsAxisSlope j) :
    (ofJet (birthJet H ((1 - t) • T + t • T') L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H ((1 - t) • T + t • T') L c d)).IsAxisSlope j := by
  rw [ofJet_birthJet_congr (birthAxis_segment hax), lowerTimes_segment]
  rw [ofJet_birthJet_congr hax] at h'
  refine ⟨IsAllowed.congr (J := ofJet (birthJet H T L c d)) rfl rfl (fun _ _ ↦ rfl) h.1, ?_⟩
  intro hj hn P v hP hPv hv hker
  obtain ⟨h₁, h₂⟩ := h.2 hj hn P v hP hPv hv hker
  obtain ⟨h₁', h₂'⟩ := h' hj hn P v hP hPv hv hker
  have he : ∀ u, lowerTimes (T' u) (rowDir (Fin.last j)) =
      lowerTimes (T u) (rowDir (Fin.last j)) := fun u ↦ by
    rw [← birthAxis_eq_rowDir, ← birthAxis_eq_rowDir, hax]
  have hsum : ∀ u, ((1 - t) • (fun u ↦ lowerTimes (T u)) + t • fun u ↦ lowerTimes (T' u)) u
      (rowDir (Fin.last j)) = lowerTimes (T u) (rowDir (Fin.last j)) := fun u ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    ring
  refine ⟨fun u hu hneg htimed hor ↦ ?_, h₂.trans_eq (congrArg (· * _) (hsum v).symm)⟩
  rw [birthPairing_slope]
  have hor₀ := hor.imp_left fun e ↦ (hsum u).symm.trans e
  exact (convex_Ioi (0 : ℝ)) (h₁ u hu hneg htimed hor₀)
    (h₁' u hu hneg htimed (hor₀.imp_left fun e ↦ (he u).trans e)) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)

/-- **The slope of a birth on a line of rows** with one time before the last. -/
theorem birthStep_birthJet_segment (hax : birthAxis T' = birthAxis T) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (ofJet (birthJet H T L c d)).IsBirthSlope j)
    (h' : (ofJet (birthJet H T' L c d)).IsBirthSlope j) :
    (ofJet (birthJet H ((1 - t) • T + t • T') L c d)).IsBirthSlope j := by
  rw [ofJet_birthJet_congr (birthAxis_segment hax), lowerTimes_segment]
  rw [ofJet_birthJet_congr hax] at h'
  exact convex_isBirthSlope (ofJet (birthJet H T L c d)) j h h' (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)

/-- The data with second derivative, with the Hessian made symmetric, which fail the conditions
along the axis, and those with a large second derivative. -/
def failingData (n j : ℕ) : Set ((Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ×
    (Coord (n + 1) →L[ℝ] Coord n) × (Fin (n + 1) → Coord (n + 1)) × ℝ) :=
  {z | ¬((ofJet (birthJet ((2 : ℝ)⁻¹ • (z.1 + z.1.flip)) z.2.1 z.2.2.1 z.2.2.2 1)).IsAllowed
      (j + 1) ∧
    (ofJet (birthJet ((2 : ℝ)⁻¹ • (z.1 + z.1.flip)) z.2.1 z.2.2.1 z.2.2.2 1)).IsAxisSlope j)} ∪
  {z | 1 ≤ |z.2.2.2|}

/-- The distance of data without second derivative from those which fail. -/
def axisRoom (j : ℕ) (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ)
    (T : Coord (n + 1) →L[ℝ] Coord n) (L : Fin (n + 1) → Coord (n + 1)) : ℝ :=
  infDist (H, T, L, (0 : ℝ)) (failingData n j)

/-- The failing data form a closed set. -/
theorem isClosed_failingData : IsClosed (failingData n j) := by
  let f : (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) × (Coord (n + 1) →L[ℝ] Coord n) ×
      (Fin (n + 1) → Coord (n + 1)) × ℝ → SymmetricJet (n + 1) := fun z ↦
    ⟨birthJet ((2 : ℝ)⁻¹ • (z.1 + z.1.flip)) z.2.1 z.2.2.1 z.2.2.2 1,
      birthJet_symm fun u w ↦ by simp [add_comm]⟩
  have hflip : Continuous fun H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ ↦ H.flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Coord (n + 1)) (Coord (n + 1)) ℝ).continuous
  have hf : Continuous f := (continuous_birthJet.comp
    (((continuous_fst.add (hflip.comp continuous_fst)).const_smul (2 : ℝ)⁻¹).prodMk
      ((continuous_snd.fst).prodMk ((continuous_snd.snd.fst).prodMk
        ((continuous_snd.snd.snd).prodMk continuous_const))))).subtype_mk _
  exact (((isOpenCondition_axisStep j).isOpen.preimage hf).isClosed_compl).union
    (isClosed_le continuous_const (continuous_snd.snd.snd.abs))

/-- There are failing data. -/
theorem nonempty_failingData : (failingData n j).Nonempty :=
  ⟨(0, 0, 0, 1), Or.inr (by simp)⟩

/-- **The room is positive** where the data without second derivative meet the conditions. -/
theorem axisRoom_pos (hH : ∀ u w, H u w = H w u) (hd : 0 < d)
    (h : (ofJet (birthJet H T L 0 d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L 0 d)).IsAxisSlope j) : 0 < axisRoom j H T L := by
  refine (isClosed_failingData.notMem_iff_infDist_pos nonempty_failingData).1 ?_
  rintro (hbad | hbad)
  · refine hbad ?_
    have e : (2 : ℝ)⁻¹ • (H + H.flip) = H :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
        simp [hH w u]
        ring
    change (ofJet (birthJet ((2 : ℝ)⁻¹ • (H + H.flip)) T L 0 1)).IsAllowed (j + 1) ∧ _
    rw [e]
    exact axisStep_birthJet_congr rfl (fun _ _ ↦ rfl) hd one_pos h
  · norm_num at hbad

/-- **Below the room** the conditions hold, for every positive cubic coefficient. -/
theorem axisStep_of_lt_axisRoom (hH : ∀ u w, H u w = H w u) (hd : 0 < d)
    (hc : |c| < axisRoom j H T L) :
    (ofJet (birthJet H T L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L c d)).IsAxisSlope j := by
  have hmem : (H, T, L, c) ∉ failingData n j := fun hmem ↦ by
    refine (infDist_le_dist_of_mem (x := (H, T, L, (0 : ℝ))) hmem).not_gt ?_
    simpa [Prod.dist_eq, Real.dist_eq, axisRoom] using hc
  have e : (2 : ℝ)⁻¹ • (H + H.flip) = H :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
      simp [hH w u]
      ring
  have h := not_not.1 (not_or.1 hmem).1
  simp only [e] at h
  exact axisStep_birthJet_congr rfl (fun _ _ ↦ rfl) one_pos hd h

/-- The room is continuous in the data. -/
theorem continuous_axisRoom {Z : Type*} [TopologicalSpace Z]
    {H : Z → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {T : Z → Coord (n + 1) →L[ℝ] Coord n}
    {L : Z → Fin (n + 1) → Coord (n + 1)} (hH : Continuous H) (hT : Continuous T)
    (hL : Continuous L) : Continuous fun z ↦ axisRoom j (H z) (T z) (L z) :=
  (continuous_infDist_pt _).comp (hH.prodMk (hT.prodMk (hL.prodMk continuous_const)))

end CobordismGeneral.Generation
