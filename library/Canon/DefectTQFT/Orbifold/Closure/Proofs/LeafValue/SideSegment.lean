/-
The face at an inner side leg of an upright position in the straight coordinates.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FlatSpot

/-!
# The segment at an inner side leg

A side leg over a shared edge meets that of the neighbour on the same sheet.  Near the face the
position is the move at the faces alone.  Before the segment it keeps the straight chart; on the
segment, from whichever side the bend is made, the straight coordinates start at the middle of the
edge with a velocity between those of the two straight pieces and keep the first direction of the
face.

## Main results

* `FurtherProofs.Orbifold.exists_sideMate`: the neighbour of a side leg over a shared edge.
* `FurtherProofs.Orbifold.LayerPosition.map_sew_side`: near the face only the straight move acts.
* `FurtherProofs.Orbifold.LayerPosition.contMDiffAt_map_sew_side`: it is smooth there.
* `FurtherProofs.Orbifold.LayerPosition.exists_sideSegment`: the segment in the coordinates.
-/

open Set Filter Function Topology Metric DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron)
open DefectTQFT.TetraSystem (faceDiffeo)
open TangleB (spaceEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}

/-- The place of a side leg is that of its corner and of no other. -/
theorem sideLeg_spec (x : RegionIndex g) (right : Bool) :
    (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) ≠
        poleIdx (regionAbove x) ∧
      ∀ l, sideLeg x right = liftPosition (poleIdx (regionAbove x)) l →
        l = (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) := by
  have key : ∀ b r : Bool, (bif r then leftIdx b else rightIdx b) ≠ poleIdx b ∧
      ∀ l, liftPosition (poleIdx b) (bif r then leftIdx b else rightIdx b) =
        liftPosition (poleIdx b) l → l = (bif r then leftIdx b else rightIdx b) := by decide
  exact key _ _

/-- The end of a leg is this far from the middle. -/
theorem norm_spaceEquiv_leg_one (j : Fin 4) :
    ‖spaceEquiv (DualModel.leg j 1)‖ ^ 2 = 2 / 9 := by
  rw [norm_spaceEquiv_sq, DualModel.leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ j),
    Fin.sum_univ_four]
  fin_cases j <;> simp [DualModel.vertex] <;> norm_num

variable {h₀ : 1 + g ≤ g + 2} {K₀ : ℝ × ℝ × ℝ → ℂ}

section Double

variable (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀)

/-- A tetrahedron with the cell of that of a layer is that one. -/
theorem eq_layerTetrahedron_of_cell {t : Fin (doubleCollar hδ hK).card} {x : RegionIndex g}
    {c : Bool} (h : ∀ y, (doubleCollar hδ hK).cell t y =
      (doublePattern hδ hK).layerPoint (!regionAbove x)
        (doubleIndex g (x, c), poleIdx (regionAbove x)) y) :
    t = layerTetrahedron hδ hK x c := by
  rcases (doubleCollar hδ hK).cell_injective t (layerTetrahedron hδ hK x c) TetraSystem.centre
    TetraSystem.centre (Finset.card_le_one.2 fun i hi =>
      absurd (Finset.mem_filter.1 hi).2 (show (1 : ℝ) / 4 ≠ 0 by norm_num))
    ((h _).trans (cell_layerTetrahedron hδ hK x c _).symm) with ⟨e, -⟩ | ⟨j, -, -, hj, -⟩
  · exact e
  · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)

/-- **Over a shared edge a side leg meets that of the neighbour**, on the same sheet. -/
theorem exists_sideMate {x : RegionIndex g} {c right : Bool}
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hx : (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b) :
    ∃ x', regionAbove x' = regionAbove x ∧
      regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
        some (x', bif right then leftIdx (regionAbove x') else rightIdx (regionAbove x')) ∧
      b = (layerTetrahedron hδ hK x' c, sideLeg x' right) := by
  obtain ⟨hp, hinj⟩ := sideLeg_spec x right
  obtain ⟨x₁, c₁, hcell, -, -, hlayer⟩ :=
    doubleCollar_faces hδ hK _ (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (x₁, c₁)) (eq_layerTetrahedron_of_cell hδ hK hcell)
  obtain ⟨h₁, h₂, -, -⟩ := liftPosition_spec (!regionAbove x) (poleIdx (regionAbove x)) _ hp
  obtain ⟨b', hb', hbcore⟩ := hlayer (sideLeg x right) h₁ h₂
  obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hab)
  obtain ⟨x₀, c₀, p, -, ha2, hca, hcases⟩ :=
    doubleCollar_edge_cases hδ hK hab (layerTetrahedron_notCore hδ hK x c) hbcore
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (x₀, c₀)) (eq_layerTetrahedron_of_cell hδ hK hca)
  obtain rfl := hinj p ha2
  rcases hcases with ⟨hnone, -⟩ | ⟨x', p', hsome, habove, hb2, hcb⟩
  · rw [hnone] at hx
    exact absurd hx (by simp)
  · obtain ⟨-, rfl, -⟩ := sideEdge_across hsome
    exact ⟨x', habove, hsome, Prod.ext (eq_layerTetrahedron_of_cell hδ hK hcb) hb2⟩

end Double

variable {hδ : IsRegionPattern g δ}
  {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-- **Under the face at a side leg the straight chart shows the picture of the screen.** -/
theorem layerCoord_sew_side (hN : ∀ x q, δ x q = referenceTriangle g N x q) (x : RegionIndex g)
    (c right : Bool) (b : Fin (doubleCollar hδ hK).card × Fin 4) {u s : ℝ} (hu : |u| < 1 / 12)
    (hs : s ∈ Ioc (-(1 / 12) : ℝ) 0) :
    layerCoord g N ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, sideLeg x right) b
        (u, 0, s)) =
      layerBase x + layerFrame x
        ((1 + s) • sideEnd (regionAbove x) right + u • sideEdge (regionAbove x) right) := by
  have hm : ((u, 0, -s) : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, abs_neg,
      abs_of_nonpos hs.2, max_lt_iff]
    exact ⟨hu, by norm_num, by linarith [hs.1]⟩
  rw [(doubleCollar hδ hK).sew_of_le _ _ (show s ≤ 0 from hs.2)]
  refine (layerCoord_chart_screen hδ hK hN (cell_layerTetrahedron hδ hK x c)
    (TetraSystem.faceDiffeo_mem_openStar _ hm (show 0 ≤ -s by linarith [hs.2])).1).trans ?_
  rw [layerScreen_sideFace, sub_neg_eq_add]

/-- A combination of the vertices at the face of a side leg is the picture of the screen. -/
theorem sum_sideFace (x : RegionIndex g) (right : Bool) (u s : ℝ) :
    ∑ i, DualModel.bary (faceDiffeo (sideLeg x right) (u, 0, s)) i •
        layerVertex x (!regionAbove x) (poleIdx (regionAbove x)) i =
      layerBase x + layerFrame x
        ((1 - s) • sideEnd (regionAbove x) right + u • sideEdge (regionAbove x) right) := by
  rw [sum_bary_layerVertex, layerScreen_sideFace]

namespace LayerPosition

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀)

/-- Under a face of a layer off the turning the position is the move at the faces. -/
theorem map_faceMap_side (x : RegionIndex g) (c : Bool) (j : Fin 4) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h : 0 < w.2.2)
    (hfar : 89 / 200 ≤ ‖spaceEquiv (faceDiffeo j w)‖) :
    P.map ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, j) w) =
      P.straight ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, j) w) := by
  have hp := TetraSystem.faceDiffeo_mem_openTetrahedron j hw h
  have hout : (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (faceDiffeo j w) ∉
      roofPart hδ hK := by
    intro hm
    rw [roofPart, ← cellPart_isCollarCore hδ hK] at hm
    exact layerTetrahedron_notCore hδ hK x c (mem_of_chart_mem_cellPart _ hp hm)
  rw [TetraSystem.faceMap, (P.inner_off _ hout).1,
    P.inner_chart x c _ (TetraSystem.openTetrahedron_mem_stdSimplex hp),
    (P.isTwist x).fixed _ hfar]

/-- **Near the middle of a shared edge only the move at the faces acts.** -/
theorem map_sew_side {x x' : RegionIndex g} {c c' : Bool} {j j' : Fin 4}
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, j) =
      some (layerTetrahedron hδ hK x' c', j')) {s : ℝ} (hs : |s| ≤ 17 / 400) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), s),
      P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, j)
          (layerTetrahedron hδ hK x' c', j') w) =
        P.straight ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, j)
          (layerTetrahedron hδ hK x' c', j') w) := by
  set T := doubleCollar hδ hK
  set U : Set (ℝ × ℝ × ℝ) := ball 0 (1 / 12) ∩ ⋂ i ∈ ({j, j'} : Set (Fin 4)),
    {w | 89 / 200 < ‖spaceEquiv (faceDiffeo i (w.1, w.2.1, |w.2.2|))‖}
  have hU : IsOpen U := isOpen_ball.inter ((toFinite _).isOpen_biInter fun i _ =>
    isOpen_lt continuous_const (continuous_norm.comp (spaceEquiv.continuous.comp
      ((faceDiffeo i).continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_abs.comp continuous_snd.snd)))))))
  have hmem : ((0 : ℝ), (0 : ℝ), s) ∈ U := by
    refine ⟨?_, mem_iInter₂.2 fun i _ => ?_⟩
    · simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff]
      exact ⟨by norm_num, by norm_num, by linarith⟩
    · show 89 / 200 < ‖spaceEquiv (faceDiffeo i (0, 0, |s|))‖
      rw [TetraSystem.faceDiffeo_apply, TetraSystem.inward_zero_zero, map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h2 := norm_spaceEquiv_leg_one i
      have h0 := norm_nonneg (spaceEquiv (DualModel.leg i 1))
      have h47 : 47 / 100 < ‖spaceEquiv (DualModel.leg i 1)‖ := by nlinarith
      nlinarith [abs_nonneg s]
  have hoff : ∀ w ∈ U, w.2.2 ≠ 0 → P.map (T.sew (layerTetrahedron hδ hK x c, j)
      (layerTetrahedron hδ hK x' c', j') w) = P.straight (T.sew (layerTetrahedron hδ hK x c, j)
      (layerTetrahedron hδ hK x' c', j') w) := fun w hw h0 => by
    rcases h0.lt_or_gt with h | h
    · rw [T.sew_of_le _ _ h.le]
      refine P.map_faceMap_side x c j (TetraSystem.reflect_mem_ball hw.1) (neg_pos.2 h) ?_
      have := mem_iInter₂.1 hw.2 j (by simp)
      rw [mem_ofPred_eq, abs_of_neg h] at this
      exact this.le
    · rw [T.sew_of_lt _ _ h]
      refine P.map_faceMap_side x' c' j' hw.1 h ?_
      have := mem_iInter₂.1 hw.2 j' (by simp)
      rw [mem_ofPred_eq, abs_of_pos h] at this
      exact this.le
  filter_upwards [hU.mem_nhds hmem] with w hw
  rcases eq_or_ne w.2.2 0 with h0 | h0
  swap
  · exact hoff w hw h0
  have hsew : ContinuousAt (T.sew (layerTetrahedron hδ hK x c, j)
      (layerTetrahedron hδ hK x' c', j')) w :=
    (TetraSystem.continuousOn_sew hab).continuousAt (isOpen_ball.mem_nhds hw.1)
  have hl : Tendsto (fun u : ℝ => (w.1, w.2.1, u)) (𝓝[<] w.2.2) (𝓝 w) :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto' w.2.2 w rfl
      ).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (((P.map.continuous.continuousAt.comp hsew).tendsto.comp hl))
    (((P.straight.continuous.continuousAt.comp hsew).tendsto.comp hl).congr' ?_)
  filter_upwards [hl.eventually (hU.mem_nhds hw), self_mem_nhdsWithin] with u hu hu'
  exact (hoff _ hu (show u ≠ 0 from ((mem_Iio.1 hu').trans_eq h0).ne)).symm

/-- **Along a side leg up to the face the position is smooth in the sewn chart.** -/
theorem contMDiffAt_map_sew_side {x x' : RegionIndex g} {c c' : Bool} {j j' : Fin 4}
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, j) =
      some (layerTetrahedron hδ hK x' c', j')) {s : ℝ} (hs : s ∈ Icc (-(17 / 400) : ℝ) 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun w => P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, j)
        (layerTetrahedron hδ hK x' c', j') w)) (0, 0, s) := by
  rcases hs.2.lt_or_eq with h | rfl
  · set R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => faceDiffeo j (w.1, w.2.1, -w.2.2)
    have hR : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ R (0, 0, s) :=
      ((faceDiffeo j).contMDiff.comp (ContDiff.contMDiff (contDiff_fst.prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.neg)))).contMDiffAt
    have hp : R (0, 0, s) ∈ openTetrahedron := by
      refine TetraSystem.faceDiffeo_mem_openTetrahedron j ?_ (show 0 < -s by linarith)
      simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, abs_neg,
        abs_of_neg h, max_lt_iff]
      exact ⟨by norm_num, by norm_num, by linarith [hs.1]⟩
    refine ((P.straight_smooth x c _ hp).contMDiffAt.comp _ hR).congr_of_eventuallyEq ?_
    filter_upwards [P.map_sew_side hab (s := s) (by rw [abs_of_neg h]; linarith [hs.1]),
      (doubleCollar hδ hK).sew_eventuallyEq_left (layerTetrahedron hδ hK x c, j)
        (layerTetrahedron hδ hK x' c', j') (w := ((0 : ℝ), (0 : ℝ), s)) h] with w hw hw'
    rw [hw, hw']
    rfl
  · have hreg := (P.regular.sew_regular _ _ hab).contMDiffAt
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl]
    exact hreg.congr_of_eventuallyEq (Eventually.of_forall fun w => (TetraSystem.sew_map ..).symm)

/-- Before the segment the move at the faces is off. -/
theorem straight_sew_side (a b : Fin (doubleCollar hδ hK).card × Fin 4)
    (hab : (doubleCollar hδ hK).mate a = some b) {s : ℝ}
    (hs : s ∈ Icc (-(17 / 400) : ℝ) (-P.legLength)) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), s),
      P.straight ((doubleCollar hδ hK).sew a b w) = (doubleCollar hδ hK).sew a b w := by
  have hr := P.legLength_mem.1
  have he : (doubleCollar hδ hK).sew a b (0, 0, s) =
      (doubleCollar hδ hK).legPoint a (1 + 20 / 17 * s) := by
    rw [(doubleCollar hδ hK).sew_of_le a b (show s ≤ 0 by linarith [hs.2]),
      TetraSystem.legPoint_eq_faceMap a (by linarith [hs.1])]
    congr 3
    ring
  have hc : ContinuousAt ((doubleCollar hδ hK).sew a b) (0, 0, s) := by
    refine (TetraSystem.continuousOn_sew hab).continuousAt (isOpen_ball.mem_nhds ?_)
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff,
      abs_of_nonpos (show s ≤ 0 by linarith [hs.2])]
    exact ⟨by norm_num, by norm_num, by linarith [hs.1]⟩
  have hgerm := P.straight_legPoint a (1 + 20 / 17 * s)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← he] at hgerm
  exact hc.eventually hgerm

/-- **The segment at a side leg over a shared edge in the straight coordinates**: from the middle
of the edge, with a velocity between those of the two pieces, keeping the first direction of the
face, and straight on one side. -/
theorem exists_sideSegment (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    {x x' : RegionIndex g} {c right : Bool} (habove : regionAbove x' = regionAbove x)
    (hx : regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
      some (x', bif right then leftIdx (regionAbove x') else rightIdx (regionAbove x')))
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) =
      some (layerTetrahedron hδ hK x' c, sideLeg x' right))
    (hε : 0 < ε) (hr : P.legLength ≤ 17 / 400) :
    let v := layerFrame x (sideEnd (regionAbove x) right)
    let v' := -layerFrame x' (sideEnd (regionAbove x) right)
    let z := fun w => P.straight ((doubleCollar hδ hK).sew
      (layerTetrahedron hδ hK x c, sideLeg x right) (layerTetrahedron hδ hK x' c, sideLeg x' right)
      w)
    ∃ γ : ℝ → ℝ × ℝ × ℝ, Continuous γ ∧ γ 0 = 0 ∧
      (∀ s, |s| < P.legLength →
        layerCoord g N (z (0, 0, s)) =
          layerBase x + layerFrame x (sideEnd (regionAbove x) right) + γ s ∧
        HasDerivAt (fun u => layerCoord g N (z (u, 0, s)))
          (layerFrame x (sideEdge (regionAbove x) right)) 0) ∧
      (∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1, HasDerivAt γ (v + d • (v' - v)) s) ∧
      ((∀ s, 0 ≤ s → γ s = s • v') ∨ ∀ s ≤ (0 : ℝ), γ s = s • v) := by
  intro v v' z
  set a : Fin (doubleCollar hδ hK).card × Fin 4 :=
    (layerTetrahedron hδ hK x c, sideLeg x right)
  set b : Fin (doubleCollar hδ hK).card × Fin 4 :=
    (layerTetrahedron hδ hK x' c, sideLeg x' right)
  obtain ⟨-, hl₁, hleft, hend, hedge⟩ := sideEdge_across hx
  set q₀ := layerBase x + layerFrame x (sideEnd (regionAbove x) right) with hq₀
  have hzero : ((0 : ℝ × ℝ × ℝ)) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := rfl
  have hcentre : layerCoord g N ((doubleCollar hδ hK).sew a b 0) = q₀ := by
    rw [hzero, layerCoord_sew_side hN x c right b (by norm_num) ⟨by norm_num, le_rfl⟩]
    simp [q₀]
  have hna := layerTetrahedron_notCore hδ hK x c
  have hnb := layerTetrahedron_notCore hδ hK x' c
  have line : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ((u, 0, s) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 := fun s =>
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  cases hout : (doubleCollar hδ hK).outgoing a
  · -- the bend is made from the neighbour
    have hba := (doubleCollar hδ hK).mate_symm a b hab
    have hout' : (doubleCollar hδ hK).outgoing b = true := by
      have := (doubleCollar hδ hK).outgoing_mate hab
      simpa [hout] using this
    rcases P.straight_line b a hba hnb hna hout' with
      ⟨y, c', l, Δ, κ, γ, hnone, hl, -, hcell, -⟩ |
      ⟨y, y', c', l, l', χ, F, G, γ, hsome, hl, hl', hcell, -, hcoord, hF, hG, hγc, hseg, hgerm,
        hpos, hneg, htrans⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
        (a₁ := (x', c)) (a₂ := (y, c')) (eq_layerTetrahedron_of_cell hδ hK hcell)
      obtain rfl := (sideLeg_spec x' right).2 l hl
      exact absurd ((regionAcross_symm hx).symm.trans hnone) (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
      (a₁ := (x', c)) (a₂ := (y, c')) (eq_layerTetrahedron_of_cell hδ hK hcell)
    obtain rfl := (sideLeg_spec x' right).2 l hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj
      ((regionAcross_symm hx).symm.trans hsome)
    have hsymm : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12),
        (doubleCollar hδ hK).sew a b w = (doubleCollar hδ hK).sew b a (w.1, w.2.1, -w.2.2) :=
      fun w hw => (TetraSystem.sew_symm hab hw).symm
    have hcentre' : layerCoord g N ((doubleCollar hδ hK).sew b a 0) = q₀ := by
      have h := hsymm 0 (mem_ball_self (by norm_num))
      simp only [Prod.fst_zero, Prod.snd_zero, neg_zero] at h
      rw [← hcentre, h]
      rfl
    simp only [hcentre'] at hF hG hgerm
    have hF₁ : F (1, 0, 0) = layerFrame x (sideEdge (regionAbove x) right) := by
      have h := hF (1, 0, 0)
      rw [sum_sideFace, sub_zero, one_smul, one_smul, map_add, ← add_assoc] at h
      exact add_left_cancel h
    have hF₃ : F (0, 0, 1) = -v := by
      have h := hF (0, 0, 1)
      rw [sum_sideFace, sub_self, zero_smul, zero_smul, add_zero, map_zero, add_zero, hq₀,
        add_assoc] at h
      exact eq_neg_of_add_eq_zero_right (add_eq_left.1 h)
    refine ⟨fun s => γ (-s), hγc.comp continuous_neg, by simpa using hpos 0 le_rfl,
      fun s hs => ?_, fun s hs => ⟨0, ⟨by linarith, zero_le_one⟩, ?_⟩, .inr fun s hs => ?_⟩
    · have hs' : |(-s)| < P.legLength := by rwa [abs_neg]
      have hb : ∀ᶠ u : ℝ in 𝓝 0, ((u, 0, s) : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
        refine (line s).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
        simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff]
        exact ⟨by norm_num, by norm_num, by linarith⟩
      obtain ⟨Γ, L, hΓ, hΓ₀, hL, hLA⟩ := htrans (-s) hs'
      have e : (-s) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (0 : ℝ), -s) := by simp
      rw [e] at hΓ hΓ₀ hL
      refine ⟨?_, ?_⟩
      · show layerCoord g N (P.straight _) = _
        rw [hsymm _ hb.self_of_nhds]
        simp only
        rw [show ((0 : ℝ), (0 : ℝ), -s) = (-s) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) from e.symm,
          hseg (-s) hs', (hgerm (-s) hs').self_of_nhds]
      · have h := (hL.comp_hasDerivAt (0 : ℝ) (line (-s))).const_add q₀
        rw [hLA _ rfl, hF₁] at h
        refine h.congr_of_eventuallyEq ?_
        have hg : ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), -s),
            layerCoord g N (χ (Γ w)) = q₀ + Γ w :=
          hL.continuousAt.eventually (by rw [hΓ₀]; exact hgerm (-s) hs')
        filter_upwards [hb, (line (-s)).continuousAt.eventually (hΓ.and hg)] with u hu hu'
        show layerCoord g N (P.straight _) = _
        rw [hsymm _ hu]
        exact (congrArg (layerCoord g N) hu'.1).trans hu'.2
    · rw [zero_smul, add_zero]
      have h : HasDerivAt (fun s : ℝ => s • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with u hu
      rw [hpos (-u) (by linarith [mem_Iio.1 hu]), hF₃, neg_smul_neg]
    · show γ (-s) = _
      rw [hpos (-s) (by linarith), hF₃, neg_smul_neg]
  · -- the bend is made from this side
    rcases P.straight_line a b hab hna hnb hout with
      ⟨y, c', l, Δ, κ, γ, hnone, hl, -, hcell, -⟩ |
      ⟨y, y', c', l, l', χ, F, G, γ, hsome, hl, hl', hcell, -, hcoord, hF, hG, hγc, hseg, hgerm,
        hpos, hneg, htrans⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
        (a₁ := (x, c)) (a₂ := (y, c')) (eq_layerTetrahedron_of_cell hδ hK hcell)
      obtain rfl := (sideLeg_spec x right).2 l hl
      exact absurd (hx.symm.trans hnone) (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
      (a₁ := (x, c)) (a₂ := (y, c')) (eq_layerTetrahedron_of_cell hδ hK hcell)
    obtain rfl := (sideLeg_spec x right).2 l hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj (hx.symm.trans hsome)
    simp only [hcentre] at hF hG hgerm
    have hF₁ : F (1, 0, 0) = layerFrame x (sideEdge (regionAbove x) right) := by
      have h := hF (1, 0, 0)
      rw [sum_sideFace, habove, sub_zero, one_smul, one_smul, map_add, ← add_assoc, hend,
        hedge] at h
      exact add_left_cancel h
    have hF₃ : F (0, 0, 1) = v' := by
      have h := hF (0, 0, 1)
      rw [sum_sideFace, sub_self, zero_smul, zero_smul, add_zero, map_zero, add_zero, ← hend,
        add_assoc] at h
      exact eq_neg_of_add_eq_zero_right (add_eq_left.1 h)
    have hG₃ : G (0, 0, 1) = v := by
      have h := hG (0, 0, 1)
      rw [sum_sideFace, sub_neg_eq_add, zero_smul, add_zero, add_smul, one_smul, map_add,
        ← add_assoc] at h
      exact add_left_cancel h
    refine ⟨γ, hγc, by simpa using hpos 0 le_rfl, fun s hs => ?_, fun s hs => ?_,
      .inl fun s hs => by rw [hpos s hs, hF₃]⟩
    · have e : s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (0 : ℝ), s) := by simp
      obtain ⟨Γ, L, hΓ, hΓ₀, hL, hLA⟩ := htrans s hs
      rw [e] at hΓ hΓ₀ hL
      refine ⟨?_, ?_⟩
      · show layerCoord g N (P.straight _) = _
        rw [← e, hseg s hs, (hgerm s hs).self_of_nhds]
      · have h := (hL.comp_hasDerivAt (0 : ℝ) (line s)).const_add q₀
        rw [hLA _ rfl, hF₁] at h
        refine h.congr_of_eventuallyEq ?_
        have hg : ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), s), layerCoord g N (χ (Γ w)) = q₀ + Γ w :=
          hL.continuousAt.eventually (by rw [hΓ₀]; exact hgerm s hs)
        filter_upwards [(line s).continuousAt.eventually (hΓ.and hg)] with u hu
        exact (congrArg (layerCoord g N) hu.1).trans hu.2
    · obtain ⟨d, hd, h⟩ := hneg s hs
      rw [hF₃, hG₃] at h
      exact ⟨d, hd, h⟩

end LayerPosition

end FurtherProofs.Orbifold

end
