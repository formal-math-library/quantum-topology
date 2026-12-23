/-
Traces of legs changed near their faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.AxisChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FacePush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown

/-!
# Traces changed near their faces

In the coordinates `(u, v, depth)` at a face a trace of a leg is a curve of falling depth that is
framed by the middle sheet.  Near the face nothing else is asked, so such a curve may replace the
end of a trace.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.followedBy`: a curve followed by another one.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.det3_faceVector`: the sheets at a face.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_nearFace`: nearer to the faces than a
  compact set.
* `FieldTheoryResults.Orbifold.Rigidity.IsLegTrace.splice`: the end of a trace replaced.
-/

open Set Filter Function Metric RibbonGraphB
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

namespace FaceCoordinates

/-- The linear part at a face in the coordinates along its leg. -/
theorem legCoord_faceDiffeo (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    legCoord j (faceDiffeo j w) = legCoord j (faceDiffeo j 0) +
      (legVector j).symm (faceVector j w) := by
  have e : ∀ x, legCoord j x = (legVector j).symm (x - legPoint j 0) := fun x => by
    conv_rhs => rw [← legPoint_legCoord j x, legPoint_eq_legVector]
    simp
  rw [e, e, faceDiffeo_eq_add, add_sub_right_comm, map_add]

/-- The depth along the leg is a quarter of that at the face. -/
theorem legVector_symm_faceVector_depth (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    ((legVector j).symm (faceVector j w)).2.2 = w.2.2 / 4 := by
  have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (legCoord_faceDiffeo j w)
  simpa [legCoord, bary_faceDiffeo_self] using h.symm

/-- **The sheets at a face.**  Framing by the middle sheet reads the same in the coordinates at
the face and along its leg. -/
theorem det3_faceVector (j : Fin 4) (x y : ℝ × ℝ × ℝ) :
    outward (isUpper j) * det3 ((legVector j).symm (faceVector j x)) (sheet j)
      ((legVector j).symm (faceVector j y)) = det3 x sheetDir y := by
  have h : ∀ (w : ℝ × ℝ × ℝ) j, (legVector j).symm (faceVector j w) =
      ![(2 * w.1 + 2 * w.2.1 - w.2.2 / 3, -2 * w.2.1 - w.2.2 / 3, w.2.2 / 4),
        (-2 * w.2.1 - w.2.2 / 3, 2 * w.1 + 2 * w.2.1 - w.2.2 / 3, w.2.2 / 4),
        (-2 * w.2.1 - w.2.2 / 3, -2 * w.1 - w.2.2 / 3, w.2.2 / 4),
        (-2 * w.1 - w.2.2 / 3, -2 * w.2.1 - w.2.2 / 3, w.2.2 / 4)] j := by
    intro w j
    rw [ContinuousLinearEquiv.symm_apply_eq]
    fin_cases j <;>
      simp [faceVector, legVector_apply, vertex, ← legPoint_barycentre, legPoint, DualModel.side,
        faceSide, isUpper, outward, Fin.succAbove] <;>
      refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [h, h]
  fin_cases j <;> simp [det3, sheet, sheetDir, isUpper, outward] <;> ring

/-- Points near the barycentres of the faces are in their quarters, nearer to the faces than a
given compact set inside. -/
theorem exists_nearFace {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openTetrahedron) :
    ∃ R > (0 : ℝ), R ≤ 1 / 12 ∧ ∀ (j : Fin 4), ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R,
      faceDiffeo j w ∈ quarterRegion j ∧ ∀ p ∈ K, w.2.2 / 4 < (legCoord j p).2.2 := by
  have h : ∀ j : Fin 4, ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), faceDiffeo j w ∈ quarterRegion j ∧
      ∀ p ∈ K, w.2.2 / 4 < (legCoord j p).2.2 := fun j => by
    refine .and ((faceDiffeo j).continuous.continuousAt.eventually_mem
      ((isOpen_quarterRegion j).mem_nhds (by
        simpa [faceRegion, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using zero_mem_faceRegion j))) ?_
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    have hc : Continuous fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
        (legCoord j x.2).2.2 - x.1.2.2 / 4 :=
      (((contDiff_legCoord j).continuous.comp continuous_snd).snd.snd).sub
        (continuous_fst.snd.snd.div_const 4)
    refine (hc.continuousAt.eventually_mem ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds ?_)).mono
      fun x hx => sub_pos.1 hx
    show 0 < (legCoord j p).2.2 - (0 : ℝ × ℝ × ℝ).2.2 / 4
    simpa [legCoord] using hKo hp j
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 h)
  exact ⟨min R (1 / 12), lt_min hR (by norm_num), min_le_right _ _,
    fun j w hw => hsub (ball_subset_ball (min_le_left _ _) hw) j⟩

/-- The curve `z` up to `l₀`, then `y`. -/
def followedBy (l₀ : ℝ) (z y : ℝ → ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  if u ≤ l₀ then z u else y u

variable {l₀ m : ℝ} {z y : ℝ → ℝ × ℝ × ℝ} {u : ℝ}

/-- Where the second curve starts like the first, the joined curve is the first. -/
theorem followedBy_eventuallyEq_left (h : EqOn y z (Icc l₀ m)) (hu : u < m) :
    followedBy l₀ z y =ᶠ[𝓝 u] z := by
  filter_upwards [Iio_mem_nhds hu] with x hx
  unfold followedBy
  split
  · rfl
  · exact h ⟨(lt_of_not_ge ‹_›).le, hx.le⟩

/-- Beyond the splice the joined curve is the second. -/
theorem followedBy_eventuallyEq_right (hu : l₀ < u) : followedBy l₀ z y =ᶠ[𝓝 u] y :=
  eventually_of_mem (Ioi_mem_nhds hu) fun _ hx => if_neg (not_le.2 hx)

end FaceCoordinates

open FaceCoordinates

/-- **The end of a trace replaced.**  A curve in the coordinates at the face that starts as the
end of a trace, falls to the face framed by the middle sheet and is nearer to it than the set
finishes the trace. -/
theorem IsLegTrace.splice {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ} {z n : ℝ → ℝ × ℝ × ℝ}
    (h : IsLegTrace K j l z n) {l₀ m R : ℝ} (h0 : 0 ≤ l₀) (hm : l₀ < m) (hml : m < l)
    (hR : R ≤ 1 / 12)
    (hnear : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R,
      faceDiffeo j w ∈ quarterRegion j ∧ ∀ p ∈ K, w.2.2 / 4 < (legCoord j p).2.2)
    {w x : ℝ → ℝ × ℝ × ℝ} (hw : ContDiffOn ℝ 1 w (Icc l₀ l)) (hx : ContinuousOn x (Ico l₀ l))
    (heq : ∀ u ∈ Icc l₀ m, faceDiffeo j (w u) = z u ∧ faceVector j (x u) = n u)
    (hball : ∀ u ∈ Icc l₀ l, w u ∈ ball (0 : ℝ × ℝ × ℝ) R)
    (hpos : ∀ u ∈ Ico l₀ l, 0 < (w u).2.2) (hend : (w l).2.2 = 0)
    (hdown : ∀ u ∈ Icc l₀ l, (derivWithin w (Icc l₀ l) u).2.2 < 0)
    (hframed : ∀ u ∈ Ico l₀ l, det3 (derivWithin w (Icc l₀ l) u) FaceCoordinates.sheetDir (x u) < 0) :
    IsLegTrace K j l (followedBy l₀ z fun u => faceDiffeo j (w u))
      (followedBy l₀ n fun u => faceVector j (x u)) := by
  set z' := followedBy l₀ z fun u => faceDiffeo j (w u) with hz'
  set n' := followedBy l₀ n fun u => faceVector j (x u) with hn'
  have hEz : EqOn (fun u => faceDiffeo j (w u)) z (Icc l₀ m) := fun u hu => (heq u hu).1
  have hEn : EqOn (fun u => faceVector j (x u)) n (Icc l₀ m) := fun u hu => (heq u hu).2
  have hleft : ∀ u < m, z' =ᶠ[𝓝 u] z ∧ n' =ᶠ[𝓝 u] n := fun u hu =>
    ⟨followedBy_eventuallyEq_left hEz hu, followedBy_eventuallyEq_left hEn hu⟩
  have hright : ∀ u, l₀ < u → z' =ᶠ[𝓝 u] (fun u => faceDiffeo j (w u)) ∧
      n' =ᶠ[𝓝 u] fun u => faceVector j (x u) := fun u hu =>
    ⟨followedBy_eventuallyEq_right hu, followedBy_eventuallyEq_right hu⟩
  have hl₀l : l₀ < l := hm.trans hml
  have hset : ∀ u, l₀ < u → (Icc 0 l : Set ℝ) =ᶠ[𝓝 u] Icc l₀ l := fun u hu => by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    exact propext ⟨fun h => ⟨(le_of_lt hy), h.2⟩, fun h => ⟨h0.trans h.1, h.2⟩⟩
  have hmem : ∀ u ∈ Icc 0 l, l₀ < u → u ∈ Icc l₀ l := fun u hu hu' => ⟨hu'.le, hu.2⟩
  have hsd : ContDiff ℝ ∞ (faceDiffeo j) := (faceDiffeo j).contMDiff.contDiff
  have hzC : ContDiffOn ℝ 1 z' (Icc 0 l) := fun u hu => by
    rcases lt_or_ge u m with hum | hum
    · exact (h.contDiffOn u hu).congr_of_eventuallyEq
        ((hleft u hum).1.filter_mono nhdsWithin_le_nhds) (hleft u hum).1.self_of_nhds
    · have hu' := hm.trans_le hum
      refine ((((hsd.of_le (by simp)).comp_contDiffOn hw) u (hmem u hu hu')).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hu'))
          fun y hy => ⟨le_of_lt hy.2, hy.1.2⟩)).congr_of_eventuallyEq
        ((hright u hu').1.filter_mono nhdsWithin_le_nhds) (hright u hu').1.self_of_nhds
  have hvel : ∀ u ∈ Icc 0 l, l₀ < u →
      derivWithin (fun v => legCoord j (z' v)) (Icc 0 l) u =
        (legVector j).symm (faceVector j (derivWithin w (Icc l₀ l) u)) := fun u hu hu' => by
    have hev : (fun v => legCoord j (z' v)) =ᶠ[𝓝 u]
        fun v => legCoord j (faceDiffeo j 0) + (legVector j).symm (faceVector j (w v)) :=
      (hright u hu').1.mono fun v hv => (congrArg (legCoord j) hv).trans (legCoord_faceDiffeo j _)
    rw [(hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq hev.self_of_nhds,
      derivWithin_congr_set (hset u hu')]
    exact (((((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
      (faceVector j)).hasFDerivAt.comp_hasDerivWithinAt u
      ((hw.differentiableOn one_ne_zero) u (hmem u hu hu')).hasDerivWithinAt).const_add _
      ).derivWithin (uniqueDiffOn_Icc hl₀l u (hmem u hu hu'))
  have hvel' : ∀ u ∈ Icc 0 l, u < m → derivWithin (fun v => legCoord j (z' v)) (Icc 0 l) u =
      derivWithin (fun v => legCoord j (z v)) (Icc 0 l) u := fun u _ hum => by
    have hev : (fun v => legCoord j (z' v)) =ᶠ[𝓝 u] fun v => legCoord j (z v) :=
      (hleft u hum).1.mono fun v hv => congrArg (legCoord j) hv
    exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq hev.self_of_nhds
  refine ⟨h.pos, hzC, fun u hu => ?_, fun u hu => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, ?_, fun u hu p hp e => ?_⟩
  · rcases lt_or_ge u m with hum | hum
    · exact (h.continuousOn_framing u hu).congr_of_eventuallyEq
        ((hleft u hum).2.filter_mono nhdsWithin_le_nhds) (hleft u hum).2.self_of_nhds
    · have hu' := hm.trans_le hum
      refine (((faceVector j).continuous.comp_continuousOn hx) u ⟨hu'.le, hu.2⟩
        |>.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hu'))
          fun y hy => ⟨le_of_lt hy.2, hy.1.2⟩)).congr_of_eventuallyEq
        ((hright u hu').2.filter_mono nhdsWithin_le_nhds) (hright u hu').2.self_of_nhds
  · rcases lt_or_ge u m with hum | hum
    · rw [(hleft u hum).1.self_of_nhds]
      exact h.mem u hu
    · have hu' := hm.trans_le hum
      rw [(hright u hu').1.self_of_nhds]
      exact faceDiffeo_mem_openTetrahedron j
        (ball_subset_ball hR (hball u ⟨hu'.le, hu.2.le⟩)) (hpos u ⟨hu'.le, hu.2⟩)
  · rw [(hleft 0 (h0.trans_lt hm)).1.self_of_nhds]
    exact h.start
  · rw [(hright l hl₀l).1.self_of_nhds, bary_faceDiffeo_self, hend, zero_div]
  · rcases lt_or_ge u m with hum | hum
    · rw [(hleft u hum).1.self_of_nhds]
      exact h.quarter u hu
    · rw [(hright u (hm.trans_le hum)).1.self_of_nhds]
      exact (hnear _ (hball u ⟨(hm.trans_le hum).le, hu.2⟩)).1.2
  · rcases lt_or_ge u m with hum | hum
    · rw [hvel' u hu hum]
      exact h.approach u hu
    · have hu' := hm.trans_le hum
      rw [hvel u hu hu', legVector_symm_faceVector_depth]
      linarith [hdown u (hmem u hu hu')]
  · rcases lt_or_ge u m with hum | hum
    · rw [hvel' u (Ico_subset_Icc_self hu) hum, (hleft u hum).1.self_of_nhds,
        (hleft u hum).2.self_of_nhds]
      exact h.framed u hu
    · have hu' := hm.trans_le hum
      rw [hvel u (Ico_subset_Icc_self hu) hu', fderiv_legCoord, (hright u hu').2.self_of_nhds,
        ContinuousLinearEquiv.coe_coe, det3_faceVector]
      exact hframed u ⟨hu'.le, hu.2⟩
  · rw [hvel' 0 (left_mem_Icc.2 h.pos.le) (h0.trans_lt hm)]
    exact h.frontUp
  · rcases lt_or_ge u m with hum | hum
    · rw [(hleft u hum).1.self_of_nhds] at e ⊢
      rcases h.beside u hu p hp e with ⟨e0, e1⟩ | h'
      · exact Or.inl ⟨e0, e1.trans (hleft 0 (h0.trans_lt hm)).1.self_of_nhds.symm⟩
      · exact Or.inr h'
    · have hu' := hm.trans_le hum
      refine Or.inr fun p' hp' => ?_
      rw [(hright u hu').1.self_of_nhds]
      show bary (faceDiffeo j (w u)) j < _
      rw [bary_faceDiffeo_self]
      exact (hnear _ (hball u (hmem u hu hu'))).2 p' hp'

end FieldTheoryResults.Orbifold.Rigidity

end
