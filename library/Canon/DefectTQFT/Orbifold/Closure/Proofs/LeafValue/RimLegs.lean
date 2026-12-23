/-
The side legs at the rims of an upright position, separated, in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimFrame
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimProfile

/-!
# The side legs at the rims

Over a long last part of a band the separated end of a side leg at a rim falls to one half, across
from the strands, at the depth of its layer and framed to the viewer.  Before the segment its feet
are straight: it turns with its side, and it falls since the profile does where it is below the
edge, and elsewhere since its height does.  On the segment the profile is below the edge and the
minor with the depth positive, so that the depth turns with the time.

## Main results

* `FurtherProofs.Orbifold.eventually_rimLeg`: the ends of these legs in the ray frame.
-/

open Set Filter Function Topology Metric DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open DefectTQFT.TetraSystem (faceDiffeo)
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (edge edge_pos Surface)
open Canon.StandardSurface (lift plane sign)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} {P : LayerPosition A N Ks ε η r₀}
  {x : RegionIndex g} {c right : Bool} {b : Fin (doubleCollar hδ hK).card × Fin 4}

omit x c right b in
/-- The axis about a time. -/
theorem tendsto_axisTime (t : ℝ) :
    Tendsto (fun r : ℝ => 17 / 20 * (r - 1)) (𝓝 t) (𝓝 (17 / 20 * (t - 1))) :=
  (by fun_prop : Continuous fun r : ℝ => 17 / 20 * (r - 1)).tendsto' _ _ rfl

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

/-- **About the straight piece of a side leg the position is straight**: the foot by the weights,
the weight at the pole and the height. -/
theorem eventually_straightPiece
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    {s : ℝ} (hs : s ∈ Icc (-(17 / 400) : ℝ) (-P.legLength)) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), s),
      let z := BordismB.cylinderDiffeomorph (atomSurface g).surface
        (P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, sideLeg x right) b w))
      z.2 = lift g c (screenDisc g N x (weightScreen x right (rimWeights x right w))) ∧
        0 < weightProfile g N x right (rimWeights x right w) ∧
        (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) z.2 =
          1 - (rimWeights x right w).1 - (rimWeights x right w).2 ∧
        (z.1 : ℝ) = 7 / 8 - (layerScreen (regionAbove x)
          (faceDiffeo (sideLeg x right) (w.1, w.2.1, -w.2.2))).2.2 / 2 := by
  obtain rfl := exists_rimMate hx hab
  have hr := P.legLength_mem.1
  have hball : ((0 : ℝ), (0 : ℝ), s) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff,
      abs_of_nonpos (show s ≤ 0 by linarith [hs.2])]
    exact ⟨by norm_num, by norm_num, by linarith [hs.1]⟩
  have hQ : ContinuousAt (rimWeights x right) (0, 0, s) := by
    refine (Continuous.prodMk (by fun_prop) ?_).continuousAt
    exact (DualModel.contDiff_bary_apply _).continuous.comp
      ((faceDiffeo _).continuous.comp (by fun_prop))
  have h₀ : rimWeights x right (0, 0, s) = (-s / 4, 1 / 3 + s / 12) := by
    rw [rimWeights_apply, mul_zero, add_zero]
  filter_upwards [P.map_sew_side hab (s := s) (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩),
    P.straight_sew_side _ _ hab hs, isOpen_ball.mem_nhds hball,
    continuous_snd.snd.continuousAt.eventually (eventually_lt_nhds (show s < 0 by linarith [hs.2])),
    hQ.fst.eventually (Iio_mem_nhds (show (rimWeights x right (0, 0, s)).1 < 1 / 50 by
      rw [h₀]; linarith [hs.1])),
    hQ.snd.eventually (Ioo_mem_nhds (show 3 / 10 < (rimWeights x right (0, 0, s)).2 by
      rw [h₀]; linarith [hs.1]) (show (rimWeights x right (0, 0, s)).2 < 7 / 20 by
      rw [h₀]; linarith [hs.2]))] with w h₁ h₂ hw hw3 (h50 : _ < _) h37
  obtain ⟨hh, q, hfoot, hq⟩ := sew_side_place hN x c right
    (layerTetrahedron hδ hK x (!c), sideLeg x right) hw hw3.le
  rw [h₁, h₂]
  have he : (rimWeights x right w).1 = q (sideCorners (regionAbove x) right).1 :=
    congrArg Prod.fst hq
  have ho : (rimWeights x right w).2 = q (sideCorners (regionAbove x) right).2 :=
    congrArg Prod.snd hq
  have he₀ : 0 < (rimWeights x right w).1 := by
    show 0 < -w.2.2 / 4
    linarith
  have hsum := pole_add_sideCorners (regionAbove x) right q
  obtain ⟨-, -, -, -, huniq⟩ := sideCorners_spec (regionAbove x) right
  have hscreen : referenceTriangle g N x q =
      screenDisc g N x (weightScreen x right (rimWeights x right w)) := by
    rw [referenceTriangle_eq_weightScreen x right (by linarith [h37.2]), hq]
  refine ⟨by rw [hfoot, hscreen], ?_, ?_, hh⟩
  · rw [weightProfile, ← hscreen, ← hN]
    refine hδ.pos x q fun l => ?_
    by_cases h₃ : l = (sideCorners (regionAbove x) right).1
    · rw [h₃, ← he]; exact he₀
    by_cases h₄ : l = poleIdx (regionAbove x)
    · rw [h₄]; linarith [h37.2]
    · rw [huniq l h₃ h₄, ← ho]; linarith [h37.1]
  · rw [hfoot, cornerWeight_lift hN]
    linarith

omit hN in
/-- The time of the surface on a straight piece. -/
theorem incl_screenLift {u : ℝ × ℝ} (c : Bool) (h : 0 ≤ planeProfile g u) :
    incl (lift g c u) 2 = sign c * √(planeProfile g u) := by
  rw [incl_sheet h]
  rfl

variable {d w₁ w₂ σ : ℝ} {S : LayerSeparation P d w₁ w₂ σ}
  {h₁ μ₀ : ℝ} {cl₀ : ℝ → ℝ}

/-- **On the flat part of a straight piece the time over the last levels falls**, as the height
does, for small parameters. -/
theorem eventually_bandTime_falls (hd : 0 < d)
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hanti : AntitoneOn (fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12))
      (Icc (-(17 / 400)) 0))
    (hder : ∀ s ∈ Icc (-(17 / 400) : ℝ) 0,
      weightProfile g N x right (-s / 4, 1 / 3 + s / 12) < edge →
      ∃ e < 0, HasDerivAt (fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12)) e s)
    (hstart : ∀ᶠ s in 𝓝 (-(17 / 400) : ℝ),
      weightProfile g N x right (-s / 4, 1 / 3 + s / 12) = edge)
    (hc₀ : IsBandLevel g μ₀ cl₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (19 / 20 : ℝ) 1)
    (hs₀ : 17 / 20 * (t₀ - 1) ≤ -P.legLength)
    (hflat : weightProfile g N x right
      (-(17 / 20 * (t₀ - 1)) / 4, 1 / 3 + 17 / 20 * (t₀ - 1) / 12) = edge)
    (hw₁ : 2 / 3 + 17 / 20 * (t₀ - 1) / 6 < w₁)
    (hh₀ : S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t₀ ∈ Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
      outward c * deriv (S.bandTime cl₀ (layerTetrahedron hδ hK x c, sideLeg x right) b p.1) p.2
        < 0 := by
  obtain rfl := exists_rimMate hx hab
  set φ := fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12) with hφdef
  let e' := BordismB.cylinderDiffeomorph (atomSurface g).surface
  let z := fun t => P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, sideLeg x right)
    (layerTetrahedron hδ hK x (!c), sideLeg x right) (axisPoint t))
  let H := fun t => ((e' (S.move (z t))).1 : ℝ)
  set s₀ := 17 / 20 * (t₀ - 1) with hs₀def
  have hs : s₀ ∈ Icc (-(17 / 400) : ℝ) (-P.legLength) := ⟨by linarith [ht₀.1], hs₀⟩
  have haxis : Continuous axisPoint := by unfold axisPoint; fun_prop
  have hz : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ z t₀ := by
    have hax : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ axisPoint t₀ :=
      contMDiffAt_iff_contDiffAt.2 (by unfold axisPoint; fun_prop)
    exact ContMDiffAt.comp (f := axisPoint) t₀
      (P.contMDiffAt_map_sew_side hab (s := s₀) ⟨hs.1, by linarith [ht₀.2]⟩) hax
  have hH₀ : H t₀ ∈ Ioo (1 / 2 : ℝ) 1 := by
    have h := S.legHeight_eq_axis hab ht₀
    rw [h] at hh₀
    exact hh₀
  have hHC : ContDiffAt ℝ ∞ H t₀ :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_subtypeVal_Icc.contMDiffAt.comp _
      (contMDiffAt_fst.comp _ (e'.contMDiff.comp S.move.contMDiff).contMDiffAt)).comp _ hz)
  obtain ⟨hbe, hbe0⟩ := contDiffAt_bandEnd hc₀ hH₀.1
  -- the time is smooth in the parameter and the time
  have hψ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => S.bandTime cl₀
      (layerTetrahedron hδ hK x c, sideLeg x right)
      (layerTetrahedron hδ hK x (!c), sideLeg x right) p.1 p.2) (0, t₀) := by
    have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => (e' (z p.2)).2) (0, t₀) :=
      (((contMDiffAt_snd.comp _ e'.contMDiff.contMDiffAt).comp _ hz).comp ((0 : ℝ), t₀)
        (f := fun p : ℝ × ℝ => p.2) contDiffAt_snd.contMDiffAt)
    have hk : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bandEnd cl₀ p.1 (H p.2)) (0, t₀) :=
      hbe.comp ((0 : ℝ), t₀) (f := fun p : ℝ × ℝ => (p.1, H p.2))
        (contDiffAt_fst.prodMk (hHC.comp (f := fun p : ℝ × ℝ => p.2) ((0 : ℝ), t₀) contDiffAt_snd))
    have hb : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => bandPoint g ((e' (z p.2)).2, bandEnd cl₀ p.1 (H p.2))) (0, t₀) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := bandPoint g)
        (f := fun p : ℝ × ℝ => ((e' (z p.2)).2, bandEnd cl₀ p.1 (H p.2))) _
        (contMDiffAt_bandPoint ?_) (hf.prodMk hk.contMDiffAt))
      rw [show bandEnd cl₀ ((0 : ℝ), t₀).1 (H ((0 : ℝ), t₀).2) = 0 from hbe0]
      exact ⟨le_rfl, (Canon.StandardCollar.level_spec g).1⟩
    exact (contDiffAt_const.add (hb.snd.snd.div_const _)).of_le (WithTop.coe_le_coe.2 le_top)
  -- the places near the time
  have hnear : ∀ᶠ r in 𝓝 t₀, -(17 / 300) < 17 / 20 * (r - 1) ∧
      H r ∈ Ioo (1 / 2 : ℝ) 1 ∧ 2 / 3 + 17 / 20 * (r - 1) / 6 < w₁ ∧
      (e' (z r)).2 = lift g c (screenDisc g N x (weightScreen x right
        (-(17 / 20 * (r - 1)) / 4, 1 / 3 + 17 / 20 * (r - 1) / 12))) ∧
      0 < φ (17 / 20 * (r - 1)) ∧
      (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) (e' (z r)).2 =
        2 / 3 + 17 / 20 * (r - 1) / 6 ∧
      ((e' (z r)).1 : ℝ) = 7 / 8 - (1 + 17 / 20 * (r - 1)) / 24 := by
    filter_upwards [(tendsto_axisTime t₀).eventually (Ioi_mem_nhds (show
        -(17 / 300) < 17 / 20 * (t₀ - 1) by linarith [ht₀.1])),
      hHC.continuousAt.eventually (Ioo_mem_nhds hH₀.1 hH₀.2),
      (((tendsto_axisTime t₀).div_const 6).const_add (2 / 3)).eventually (eventually_lt_nhds hw₁),
      (haxis.tendsto t₀).eventually (eventually_straightPiece hN hx hab hs)] with r hl hH hw hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
    rw [axisPoint, rimWeights_apply, mul_zero, add_zero] at h₁ h₂ h₃
    refine ⟨hl, hH, hw, h₁, h₂, h₃.trans (by ring), h₄.trans ?_⟩
    simp only [axisPoint]
    rw [layerScreen_sideFace]
    simp [sideEnd]
    ring
  -- on the surface it falls weakly
  have hweak : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (19 / 20 : ℝ) 1 →
      outward c * deriv (fun r => S.bandTime cl₀ (layerTetrahedron hδ hK x c, sideLeg x right)
        (layerTetrahedron hδ hK x (!c), sideLeg x right) 0 r) t ≤ 0 := by
    filter_upwards [hnear.eventually_nhds] with t ht htI
    have hev : (fun r => S.bandTime cl₀ (layerTetrahedron hδ hK x c, sideLeg x right)
        (layerTetrahedron hδ hK x (!c), sideLeg x right) 0 r) =ᶠ[𝓝 t]
        fun r => 1 / 2 + sign c * √(φ (17 / 20 * (r - 1))) / (2 * √edge) := by
      filter_upwards [ht] with r ⟨_, hH, _, hf, hpos, _, _⟩
      show 1 / 2 + (bandPoint g (((e' (z r)).2 : Surface g), bandEnd cl₀ 0 (H r))).2.2 /
        (2 * √edge) = _
      rw [(contDiffAt_bandEnd hc₀ hH.1).2]
      refine congrArg (fun y : ℝ => 1 / 2 + y / (2 * √edge)) ?_
      refine (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (bandPoint_zero _)).trans ?_
      exact (congrArg (fun p => incl p 2) hf).trans (incl_screenLift c hpos.le)
    rw [hev.deriv_eq, deriv_const_add', deriv_div_const, deriv_const_mul_field']
    have hroot : deriv (fun r => √(φ (17 / 20 * (r - 1)))) t ≤ 0 := by
      obtain ⟨-, -, -, -, hpos, -, -⟩ := ht.self_of_nhds
      have hmem : 17 / 20 * (t - 1) ∈ Icc (-(17 / 400) : ℝ) 0 :=
        ⟨by linarith [htI.1], by linarith [htI.2]⟩
      rcases (planeProfile_le_edge (g := g) _ : φ (17 / 20 * (t - 1)) ≤ edge).lt_or_eq with h | h
      · obtain ⟨e, he, hd'⟩ := hder _ hmem h
        have hl : HasDerivAt (fun u : ℝ => 17 / 20 * (u - 1)) (17 / 20) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul (17 / 20 : ℝ)
        have hcomp : HasDerivAt (fun u => φ (17 / 20 * (u - 1))) (e * (17 / 20)) t :=
          HasDerivAt.comp (h₂ := φ) t hd' hl
        rw [(hcomp.sqrt hpos.ne').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      · refine le_of_eq (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun r => ?_))
        show √(φ (17 / 20 * (r - 1))) ≤ √(φ (17 / 20 * (t - 1)))
        exact Real.sqrt_le_sqrt ((planeProfile_le_edge (g := g) _).trans h.ge)
    have hc1 : outward c * sign c = 1 := by cases c <;> simp [outward, sign]
    rw [← mul_div_assoc, ← mul_assoc, hc1, one_mul]
    exact div_nonpos_of_nonpos_of_nonneg hroot (by positivity)
  -- a stretch of the flat part up to the time
  obtain ⟨a, ha, hI⟩ : ∃ a < t₀, ∀ r ∈ Icc a t₀, φ (17 / 20 * (r - 1)) = edge ∧
      (-(17 / 300) < 17 / 20 * (r - 1) ∧ H r ∈ Ioo (1 / 2 : ℝ) 1 ∧
      2 / 3 + 17 / 20 * (r - 1) / 6 < w₁ ∧
      (e' (z r)).2 = lift g c (screenDisc g N x (weightScreen x right
        (-(17 / 20 * (r - 1)) / 4, 1 / 3 + 17 / 20 * (r - 1) / 12))) ∧
      0 < φ (17 / 20 * (r - 1)) ∧
      (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) (e' (z r)).2 =
        2 / 3 + 17 / 20 * (r - 1) / 6 ∧
      ((e' (z r)).1 : ℝ) = 7 / 8 - (1 + 17 / 20 * (r - 1)) / 24) := by
    have hedge : ∀ᶠ r in 𝓝[≤] t₀, φ (17 / 20 * (r - 1)) = edge := by
      rcases hs.1.lt_or_eq with h | h
      · filter_upwards [nhdsWithin_le_nhds
          ((tendsto_axisTime t₀).eventually (eventually_gt_nhds h)),
          self_mem_nhdsWithin] with r (hr : _ < _) (hr' : r ≤ t₀)
        exact le_antisymm (planeProfile_le_edge _) (hflat.ge.trans (hanti
          ⟨hr.le, by linarith [ht₀.2]⟩ ⟨hs.1, by linarith [ht₀.2]⟩ (by linarith)))
      · have hstart' : ∀ᶠ u in 𝓝 (17 / 20 * (t₀ - 1)), φ u = edge := by
          rw [← hs₀def, ← h]
          exact hstart
        exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((tendsto_axisTime t₀).eventually hstart')
    obtain ⟨a, ha, hsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
      (hedge.and (nhdsWithin_le_nhds hnear))
    exact ⟨a, ha, fun r hr => hsub hr⟩
  obtain ⟨-, -, hHmem, -, -, -, hweight, hheight⟩ := hI t₀ ⟨ha.le, le_rfl⟩
  -- the height falls there
  have hθ : ∀ r ∈ Icc a t₀, S.threshold (e' (z r)).2 = 5 / 6 - d := fun r hr => by
    obtain ⟨-, -, -, hw, -, -, hwt, -⟩ := hI r hr
    refine S.threshold_eq _ (regionAbove x) ⟨?_, ?_⟩ <;> rw [hwt]
    · linarith [(hI r hr).2.1]
    · exact hw.le
  obtain ⟨hgs, hgd, -⟩ := S.height_smooth (e' (z t₀)).2
  rw [hθ t₀ ⟨ha.le, le_rfl⟩] at hgs hgd
  set k := deriv (S.height (5 / 6 - d)) (7 / 8 - (1 + s₀) / 24) * -((17 / 20) / 24)
  have hk : k < 0 := mul_neg_of_pos_of_neg (hgd _) (by norm_num)
  have hHd : HasDerivWithinAt H k (Icc a t₀) t₀ := by
    have h1 : HasDerivAt (fun r : ℝ => 7 / 8 - (1 + 17 / 20 * (r - 1)) / 24) (-((17 / 20) / 24))
        t₀ := by
      simpa using ((((hasDerivAt_id t₀).sub_const 1).const_mul (17 / 20 : ℝ)).const_add 1
        |>.div_const 24).const_sub (7 / 8 : ℝ)
    refine (((hgs.differentiable (by simp)) _).hasDerivAt.comp t₀ h1).hasDerivWithinAt.congr
      (fun r hr => ?_) ?_
    all_goals
      show ((e' (S.move (z _))).1 : ℝ) = _
      rw [S.move_height]
    · rw [hθ r hr, (hI r hr).2.2.2.2.2.2.2]
      rfl
    · rw [hθ t₀ ⟨ha.le, le_rfl⟩, hheight]
      rfl
  obtain ⟨A', hA', hA0, hAd⟩ := exists_hasDerivAt_bandEnd hc₀ hH₀.1
  set B : ℝ → ℝ := fun e => sign c * (-(A' e * k) / (2 * √(edge - bandEnd cl₀ e (H t₀)))) /
    (2 * √edge) with hBdef
  have hecont : ContinuousAt (fun e => bandEnd cl₀ e (H t₀)) 0 :=
    hbe.continuousAt.comp (f := fun e : ℝ => (e, H t₀)) (x := (0 : ℝ))
      (continuous_id.prodMk continuous_const).continuousAt
  have hedge0 : 0 < √edge := Real.sqrt_pos.2 edge_pos
  refine eventually_deriv_neg_of_mixed hψ hweak (B := B) ?_ ?_ ?_
  · refine (continuousAt_const.mul ((hA'.mul continuousAt_const).neg.div
      (continuousAt_const.mul (continuousAt_const.sub hecont).sqrt) ?_)).div_const _
    show 2 * √(edge - bandEnd cl₀ 0 (H t₀)) ≠ 0
    rw [hbe0, sub_zero]
    positivity
  · have hneg : -(A' 0 * k) / (2 * √edge) / (2 * √edge) < 0 :=
      div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos_of_neg_of_neg hA0 hk))
        (by positivity)) (by positivity)
    have hc1 : outward c * sign c = 1 := by cases c <;> simp [outward, sign]
    rw [hBdef]
    simp only [hbe0, sub_zero]
    rw [← mul_div_assoc, ← mul_assoc, hc1, one_mul]
    exact hneg
  · have hlev := (Canon.StandardCollar.level_spec g).1
    have hdiff : ∀ᶠ e in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => S.bandTime cl₀
        (layerTetrahedron hδ hK x c, sideLeg x right)
        (layerTetrahedron hδ hK x (!c), sideLeg x right) e r) t₀ := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), t₀) rfl
        ).eventually (hψ.eventually (by simp))] with e he
      exact (he.differentiableAt (by norm_num)).comp t₀
        ((differentiableAt_const e).prodMk differentiableAt_id)
    filter_upwards [hdiff, hAd, hecont.eventually (eventually_lt_nhds (show
      bandEnd cl₀ 0 (H t₀) < edge by rw [hbe0]; exact edge_pos))] with e hde hAe hlt he
    have hclosed : ∀ r ∈ Icc a t₀, S.bandTime cl₀ (layerTetrahedron hδ hK x c, sideLeg x right)
        (layerTetrahedron hδ hK x (!c), sideLeg x right) e r =
        1 / 2 + sign c * √(edge - bandEnd cl₀ e (H r)) / (2 * √edge) := fun r hr => by
      obtain ⟨hφ, -, ⟨hH, hH'⟩, hw, hf, hpos, hwt, -⟩ := hI r hr
      have hinv := BordismB.collarProfileInv_nonneg (show 0 ≤ 1 - H r by linarith)
        (show 1 - H r < 1 / 2 by linarith)
      have hp₀ := BordismB.collarProfile_nonneg (mul_nonneg he hinv)
      have hp₁ := BordismB.collarProfile_lt_half (mul_nonneg he hinv)
      have hv : bandEnd cl₀ e (H r) ∈ Ico 0 (Canon.StandardCollar.level g) :=
        hc₀.mem_Ico ⟨by linarith, by linarith⟩
      have hsr : 17 / 20 * (r - 1) ≤ 17 / 20 * (t₀ - 1) := by linarith [hr.2]
      have hsl := (hI r hr).2.1
      obtain ⟨q, -, -, hp, hq⟩ := exists_weightPoint (x := x) (right := right)
        (v := (-(17 / 20 * (r - 1)) / 4, 1 / 3 + 17 / 20 * (r - 1) / 12))
        ⟨by simp only; linarith [ht₀.2], by simp only; linarith⟩
        ⟨by simp only; linarith, by simp only; linarith [ht₀.2]⟩
      have hU : planePoint (screenDisc g N x (weightScreen x right
          (-(17 / 20 * (r - 1)) / 4, 1 / 3 + 17 / 20 * (r - 1) / 12))) =
          discMap g N (referencePoint g x q) := by
        rw [screenDisc, hq]
        exact Complex.eta _
      show 1 / 2 + (bandPoint g ((e' (z r)).2, bandEnd cl₀ e (H r))).2.2 / (2 * √edge) = _
      rw [hf, bandPoint_lift_of_edge c (fun i => by
        rw [hU]
        exact lt_sq_norm_discMap_sub (referencePoint_mem x q)
          (le_abs_im_referencePoint x q (by linarith)) i) hφ hv]
    have hcf : HasDerivWithinAt (fun r => 1 / 2 + sign c * √(edge - bandEnd cl₀ e (H r)) /
        (2 * √edge)) (e * B e) (Icc a t₀) t₀ := by
      have h := (((hAe.comp_hasDerivWithinAt t₀ hHd).const_sub edge).sqrt
        (sub_pos.2 hlt).ne').const_mul (sign c) |>.div_const (2 * √edge) |>.const_add (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [hBdef, comp_apply]
      ring
    exact (uniqueDiffOn_Icc ha _ ⟨ha.le, le_rfl⟩).eq_deriv _
      (hde.hasDerivAt.hasDerivWithinAt.congr (fun r hr => (hclosed r hr).symm)
        (hclosed t₀ ⟨ha.le, le_rfl⟩).symm) hcf

/-- **The straight piece near a time.** -/
theorem eventually_legRead_straight (hd : 0 < d) {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
    (hh₁ : h₁ ∈ Ioo (1 / 2 : ℝ) 1) (hc₀ : IsBandLevel g μ₀ cl₀)
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hbelow : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Ico h₁ 1)
    (hanti : AntitoneOn (fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12))
      (Icc (-(17 / 400)) 0))
    (hder : ∀ s ∈ Icc (-(17 / 400) : ℝ) 0,
      weightProfile g N x right (-s / 4, 1 / 3 + s / 12) < edge →
      ∃ e < 0, HasDerivAt (fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12)) e s)
    (hstart : ∀ᶠ s in 𝓝 (-(17 / 400) : ℝ),
      weightProfile g N x right (-s / 4, 1 / 3 + s / 12) = edge)
    (hw₁ : ∀ s ∈ Icc (-(17 / 400) : ℝ) 0,
      weightProfile g N x right (-s / 4, 1 / 3 + s / 12) = edge → 2 / 3 + s / 6 < w₁)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (19 / 20 : ℝ) 1) (hs₀ : 17 / 20 * (t₀ - 1) ≤ -P.legLength) :
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl),
        (∀ h ∈ Icc h₁ 1, cl h = cl₀ (1 - collarProfile (p.1 * collarProfileInv (1 - h)))) →
        outward c * (deriv (S.legView (R 1) hc a) p.2).2.2 < 0 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a p.2).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
            outward (right == x.isLeft) * ((S.legView (R 1) hc a p.2).2.1 - 1 / 2)) ∧
          HasExcess (R 1) g N (S.legView (R 1) hc a p.2) (· = cl (S.legHeight a p.2)) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) p.2) (S.sewFraming (R 1) hc a b p.2) := by
  intro a
  set s₀ := 17 / 20 * (t₀ - 1) with hs₀def
  have hs : s₀ ∈ Icc (-(17 / 400) : ℝ) (-P.legLength) := ⟨by linarith [ht₀.1], hs₀⟩
  have hs' : s₀ ∈ Icc (-(17 / 400) : ℝ) 0 := ⟨hs.1, by linarith [ht₀.2]⟩
  have hQ : ∀ u r : ℝ, rimWeights x right (u, 0, r) =
      (-r / 4, 1 / 3 + outward (regionAbove x) * u + r / 12) := rimWeights_apply x right
  have hv₀ : rimWeights x right (axisPoint t₀) = (-s₀ / 4, 1 / 3 + s₀ / 12) := by
    rw [axisPoint, hQ, mul_zero, add_zero]
  have hroom : weightScreen x right (rimWeights x right (axisPoint t₀)) ∈ sideRoom x right := by
    rw [hv₀]
    exact weightScreen_mem_sideRoom ⟨by linarith [hs'.2], by linarith [hs.1]⟩
      ⟨by linarith [hs.1], by linarith [hs'.2]⟩
  have haxis : Continuous axisPoint := by unfold axisPoint; fun_prop
  have hcont : ContinuousAt (rimWeights x right) (axisPoint t₀) := by
    refine (Continuous.prodMk (by fun_prop) ?_).continuousAt
    exact (DualModel.contDiff_bary_apply _).continuous.comp
      ((faceDiffeo _).continuous.comp (by fun_prop))
  have hpiece := eventually_straightPiece (P := P) hN hx hab hs
  refine S.eventually_legRead hR hh₁ hc₀ hx hab hbelow ht₀ hcont hroom ?_ ?_ ?_
  · filter_upwards [hpiece] with w ⟨hw, hpos, _⟩
    exact (congrArg (plane (g := g)) hw).trans (plane_sheet hpos.le)
  · intro τ ν hτ _ hν _
    obtain ⟨D, hD, -⟩ := exists_fderiv_weightRead hroom
    rw [hv₀] at hD
    obtain ⟨k₁, k₂⟩ := weightRead_turn hs' hD
    have e₁ : (τ.1, τ.2.1) = (17 / 20 : ℝ) • D (-(1 / 4), 1 / 12) := by
      refine hτ.unique ?_
      rw [← map_smul]
      refine hD.comp_hasDerivAt_of_eq t₀ ?_ hv₀.symm
      have h := ((hasDerivAt_id t₀).sub_const 1).const_mul (17 / 20 : ℝ)
      refine ((h.neg.div_const 4).prodMk ((h.div_const 12).const_add (1 / 3 : ℝ))).congr_deriv
        (Prod.ext ?_ ?_) |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      · simp; ring
      · simp; ring
      · simp only [axisPoint, hQ, mul_zero, add_zero, id_eq, Pi.neg_apply]
    have e₂ : (ν.1, ν.2.1) = D (0, outward (regionAbove x)) := by
      refine hν.unique ?_
      refine hD.comp_hasDerivAt_of_eq 0 ?_ (by rw [hQ, mul_zero, add_zero])
      refine ((hasDerivAt_const (0 : ℝ) (-s₀ / 4)).prodMk ((((hasDerivAt_id (0 : ℝ)).const_mul
        (outward (regionAbove x))).const_add (1 / 3)).add_const (s₀ / 12))).congr_deriv
        (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [hQ, hs₀def])
    have t1 : τ.1 = _ := (Prod.ext_iff.1 e₁).1
    have t2 : τ.2.1 = _ := (Prod.ext_iff.1 e₁).2
    have n1 : ν.1 = _ := (Prod.ext_iff.1 e₂).1
    have n2 : ν.2.1 = _ := (Prod.ext_iff.1 e₂).2
    refine .inl ⟨?_, ?_⟩ <;> rw [t2] <;>
      simp only [t1, n1, n2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linarith
    · linarith
  rcases (planeProfile_le_edge (g := g) _ :
      weightProfile g N x right (-s₀ / 4, 1 / 3 + s₀ / 12) ≤ edge).lt_or_eq with h | h
  · refine .inl ?_
    obtain ⟨e, he, hde⟩ := hder s₀ hs' h
    have hpos : 0 < weightProfile g N x right (-s₀ / 4, 1 / 3 + s₀ / 12) := by
      have := hpiece.self_of_nhds.2.1
      rwa [hQ, mul_zero, add_zero] at this
    refine ⟨sign c * (e * (17 / 20) /
      (2 * √(weightProfile g N x right (-s₀ / 4, 1 / 3 + s₀ / 12)))), ?_, ?_⟩
    · rw [← mul_assoc, show outward c * sign c = 1 by cases c <;> simp [outward, sign], one_mul]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    · have hl : HasDerivAt (fun u : ℝ => 17 / 20 * (u - 1)) (17 / 20) t₀ := by
        simpa using ((hasDerivAt_id t₀).sub_const 1).const_mul (17 / 20 : ℝ)
      have hcomp : HasDerivAt (fun u => weightProfile g N x right
          (-(17 / 20 * (u - 1)) / 4, 1 / 3 + 17 / 20 * (u - 1) / 12)) (e * (17 / 20)) t₀ :=
        HasDerivAt.comp (h₂ := fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12))
          t₀ hde hl
      have h := (hcomp.sqrt hpos.ne').const_mul (sign c)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [hs₀def]
      filter_upwards [(haxis.tendsto t₀).eventually hpiece] with r ⟨hr, hr', _⟩
      refine ((congrArg (fun p => incl p 2) hr).trans (incl_screenLift c hr'.le)).trans ?_
      simp only [axisPoint, hQ, mul_zero, add_zero]
      rfl
  · exact .inr (eventually_bandTime_falls hN hd hx hab hanti hder hstart hc₀ ht₀ hs₀ h
      (hw₁ s₀ hs' h) ⟨hh₁.1.trans_le (hbelow t₀ ht₀).1, (hbelow t₀ ht₀).2⟩)

/-- **The segment near a time.** -/
theorem eventually_legRead_segment {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
    (hh₁ : h₁ ∈ Ioo (1 / 2 : ℝ) 1) (hc₀ : IsBandLevel g μ₀ cl₀)
    (hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none)
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b)
    (hr : P.legLength ≤ 17 / 400)
    (hbelow : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
      S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Ico h₁ 1)
    {U : Set (ℝ × ℝ)} {M : ℝ} (hU : IsOpen U)
    (hU₁ : U ⊆ {v | v.2 ∈ Icc (3 / 10 : ℝ) (7 / 20) ∧ v.1 ≤ 1 / 50})
    (hminor : ∀ v ∈ U, 0 < depthMinor g N x right v)
    (hbound : ∀ v ∈ U, 0 ≤ v.1 → weightProfile g N x right v ≤ M * v.1)
    (hsmall : ∀ v : ℝ × ℝ, 0 ≤ v.1 → v.1 ≤ P.legLength / 4 →
      |v.2 - 1 / 3| ≤ √P.legLength → v ∈ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (19 / 20 : ℝ) 1) (hs₀ : -P.legLength < 17 / 20 * (t₀ - 1)) :
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    ∀ᶠ p in 𝓝 ((0 : ℝ), t₀), 0 < p.1 → p.2 ∈ Icc (19 / 20 : ℝ) 1 →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl),
        (∀ h ∈ Icc h₁ 1, cl h = cl₀ (1 - collarProfile (p.1 * collarProfileInv (1 - h)))) →
        outward c * (deriv (S.legView (R 1) hc a) p.2).2.2 < 0 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a p.2).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
            outward (right == x.isLeft) * ((S.legView (R 1) hc a p.2).2.1 - 1 / 2)) ∧
          HasExcess (R 1) g N (S.legView (R 1) hc a p.2) (· = cl (S.legHeight a p.2)) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) p.2) (S.sewFraming (R 1) hc a b p.2) := by
  intro a
  obtain rfl := exists_rimMate hx hab
  obtain ⟨Δ, γ, hγ0, hγ⟩ := P.exists_rimSegment hx hab hr
  set r := P.legLength
  set s₀ := 17 / 20 * (t₀ - 1) with hs₀def
  have hr0 : 0 < r := P.legLength_mem.1
  have hsI : s₀ ∈ Ioc (-r) 0 := ⟨hs₀, by linarith [ht₀.2]⟩
  have hsI' : s₀ ∈ Ioo (-r) r := ⟨hs₀, by linarith [ht₀.2]⟩
  obtain ⟨hb₁, hb₂, hb₃⟩ := P.rimSegment_bounds hN hab hr (Δ := Δ) hγ0 (fun u hu => by
    obtain ⟨h₁, ⟨-, h₂⟩, -, d', v', -, h₄, h₅, h₆, -⟩ := hγ u ⟨hu.1, by linarith [hu.2]⟩
    exact ⟨h₁, h₂.self_of_nhds.imp fun q hq => ⟨hq.1, hq.2.1⟩, d', v', h₄, h₅, h₆⟩) hsI
  obtain ⟨hz, ⟨-, hq⟩, ⟨Γ, L, hΓ, hΓ₀, hL, hL₁, hL₂⟩, dγ, vγ, hhγ, hsd, hdγ, -, hsh, hTd⟩ :=
    hγ s₀ hsI'
  set v₀ : ℝ × ℝ := ((γ s₀).1 ^ 2, 1 / 3 + (γ s₀).2.1) with hv₀def
  have hv₀ : v₀ ∈ U := by
    refine hsmall v₀ (sq_nonneg _) hb₁ ?_
    rw [add_sub_cancel_left]
    refine hb₂.trans ?_
    rw [show √r = 2 * √(r / 4) by
      rw [show r / 4 = r * (1 / 2) ^ 2 by ring, Real.sqrt_mul hr0.le, Real.sqrt_sq (by norm_num)]
      ring, ← Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb₁) zero_le_two
  obtain ⟨hv37, hv50⟩ := hU₁ hv₀
  let Q := fun w : ℝ × ℝ × ℝ => (((Γ w).1 ^ 2, 1 / 3 + (Γ w).2.1) : ℝ × ℝ)
  have hQ₀ : Q (axisPoint t₀) = v₀ := by
    simp only [Q, axisPoint, ← hs₀def, hΓ₀, v₀]
  have hQd : HasFDerivAt Q (((2 • (γ s₀).1 ^ (2 - 1)) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      L).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp L)) (0, 0, s₀) := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ), s₀) hL
      ).pow 2
    have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ), s₀) hL
      ).const_add (1 / 3 : ℝ)
    simp only [comp_apply, hΓ₀, ContinuousLinearMap.coe_fst'] at h1
    exact h1.prodMk h2
  have hroom : weightScreen x right (Q (axisPoint t₀)) ∈ sideRoom x right := by
    rw [hQ₀]
    exact weightScreen_mem_sideRoom ⟨sq_nonneg _, hv50⟩ hv37
  set e' := BordismB.cylinderDiffeomorph (atomSurface g).surface with he'
  let foot : ℝ × ℝ × ℝ → Surface g := fun w =>
    (e' (P.map ((doubleCollar hδ hK).sew a (layerTetrahedron hδ hK x (!c), sideLeg x right) w))).2
  have hmap : ∀ u ∈ Ioo (-r) r, ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), u), P.map ((doubleCollar hδ hK).sew a
      (layerTetrahedron hδ hK x (!c), sideLeg x right) w) = P.straight ((doubleCollar hδ hK).sew a
      (layerTetrahedron hδ hK x (!c), sideLeg x right) w) := fun u hu =>
    P.map_sew_side hab (s := u) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hscreenOf : ∀ {y : ℝ × ℝ × ℝ} {q : stdSimplex ℝ (Fin 3)},
      Δ (y.1 ^ 2, y.2.1) = referenceTriangle g N x q →
      q (sideCorners (regionAbove x) right).1 = y.1 ^ 2 →
      q (sideCorners (regionAbove x) right).2 = 1 / 3 + y.2.1 →
      (y.1 ^ 2, 1 / 3 + y.2.1) ∈ U →
      plane (g := g) (e' (rimPlace Δ y)).2 =
        screenDisc g N x (weightScreen x right (y.1 ^ 2, 1 / 3 + y.2.1)) := by
    intro y q h₁ h₂ h₃ hy
    obtain ⟨hy37, hy50⟩ := hU₁ hy
    rw [he', rimPlace, SurfacePattern.cylinderDiffeomorph_level, h₁,
      plane_sheet (referenceTriangle_profile_nonneg hN x q hδ),
      referenceTriangle_eq_weightScreen x right (by
        linarith [pole_add_sideCorners (regionAbove x) right q, hy37.2]), h₂, h₃]
  have hplane : ∀ᶠ w in 𝓝 (axisPoint t₀),
      plane (g := g) (foot w) = screenDisc g N x (weightScreen x right (Q w)) := by
    filter_upwards [hmap s₀ hsI', hΓ,
      (show Tendsto Γ (𝓝 (axisPoint t₀)) (𝓝 (γ s₀)) from
        hΓ₀ ▸ hL.continuousAt.tendsto).eventually hq,
      hQd.continuousAt.eventually (hU.mem_nhds (by rw [← hQ₀] at hv₀; exact hv₀))]
      with w h₁ h₂ ⟨q, hq₁, hq₂, hq₃⟩ hw
    show plane (g := g) (e' _).2 = _
    rw [h₁]
    exact (congrArg (fun p => plane (g := g) (e' p).2) h₂).trans (hscreenOf hq₁ hq₂ hq₃ hw)
  have hT : ∀ {u : ℝ}, u ∈ Ioo (-r) r → foot (0, 0, u) =
      (e' (P.straight ((doubleCollar hδ hK).sew a
        (layerTetrahedron hδ hK x (!c), sideLeg x right) (0, 0, u)))).2 := fun {u} hu =>
    congrArg (fun p => (e' p).2) (hmap u hu).self_of_nhds
  have hu₀ : ∀ᶠ u in 𝓝 t₀, 17 / 20 * (u - 1) ∈ Ioo (-r) r :=
    (tendsto_axisTime t₀).eventually (Ioo_mem_nhds hsI'.1 hsI'.2)
  have hline : HasDerivAt (fun u : ℝ => 17 / 20 * (u - 1)) (17 / 20) t₀ := by
    simpa using ((hasDerivAt_id t₀).sub_const 1).const_mul (17 / 20 : ℝ)
  have hTaxis : HasDerivAt (fun u => incl (foot (axisPoint u)) 2) (hhγ * (17 / 20)) t₀ := by
    refine (hTd.comp t₀ hline).congr_of_eventuallyEq ?_
    filter_upwards [hu₀] with u hu
    exact congrArg (fun p => incl p 2) (hT hu)
  have hdrop : outward c * (hhγ * (17 / 20)) < 0 := by linarith [hsh]
  refine S.eventually_legRead hR hh₁ hc₀ hx hab hbelow ht₀ hQd.continuousAt hroom hplane ?_
    (.inl ⟨_, hdrop, hTaxis⟩)
  intro τ ν hτ hτ₃ hν hν₃
  obtain ⟨D, hD, hD₁⟩ := exists_fderiv_weightRead (v := v₀) (hQ₀ ▸ hroom)
  -- the weights along the axis
  obtain ⟨-, -, -, hlr, -⟩ := sideCorners_spec (regionAbove x) right
  obtain ⟨G, -, hleft, -, -⟩ := exists_screenInverse (N := N) (hlr.symm ▸ hx) hroom
  have haxis : Continuous axisPoint := by unfold axisPoint; fun_prop
  let qa := fun u : ℝ => (((γ (17 / 20 * (u - 1))).1 ^ 2,
    1 / 3 + (γ (17 / 20 * (u - 1))).2.1) : ℝ × ℝ)
  have hqad : HasDerivAt qa ((17 / 20 : ℝ) • (2 * (γ s₀).1 * dγ, vγ.1)) t₀ := by
    have h := hdγ.scomp t₀ hline
    refine ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t₀ h).pow 2).prodMk
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        ).hasFDerivAt.comp_hasDerivAt t₀ h).const_add (1 / 3 : ℝ))).congr_deriv (Prod.ext ?_ ?_)
    · simp [← hs₀def]; ring
    · simp
  have hsame : (fun u => Q (axisPoint u)) =ᶠ[𝓝 t₀] qa := by
    have hq0 : qa t₀ = v₀ := rfl
    have hws : Continuous (weightScreen x right) := by unfold weightScreen; fun_prop
    have c₁ : ContinuousAt (fun u => Q (axisPoint u)) t₀ :=
      hQd.continuousAt.comp (f := axisPoint) haxis.continuousAt
    filter_upwards [hu₀, (haxis.tendsto t₀).eventually hplane,
      (hws.continuousAt.comp c₁).eventually hleft,
      (hws.continuousAt.comp hqad.continuousAt).eventually
        (show ∀ᶠ p in 𝓝 (weightScreen x right (qa t₀)), G (screenDisc g N x p) = p by
          rw [hq0, ← hQ₀]; exact hleft),
      hqad.continuousAt.eventually (hU.mem_nhds (by rw [hq0]; exact hv₀))]
      with u hu hp h₁ h₂ hmem
    obtain ⟨hzu, ⟨-, hqu⟩, -⟩ := hγ _ hu
    obtain ⟨q, hq₁, hq₂, hq₃⟩ := hqu.self_of_nhds
    have e : screenDisc g N x (weightScreen x right (Q (axisPoint u))) =
        screenDisc g N x (weightScreen x right (qa u)) := by
      rw [← hp, axisPoint, hT hu]
      exact (congrArg (fun p => plane (g := g) (e' p).2) hzu).trans
        (hscreenOf hq₁ hq₂ hq₃ hmem)
    simp only [comp_apply] at h₁ h₂
    have := congrArg (sideWeights x right) ((h₁.symm.trans (congrArg G e)).trans h₂)
    rwa [sideWeights_weightScreen, sideWeights_weightScreen] at this
  have eτ : (τ.1, τ.2.1) = D ((17 / 20 : ℝ) • (2 * (γ s₀).1 * dγ, vγ.1)) :=
    hτ.unique (hD.comp_hasDerivAt_of_eq t₀ (hqad.congr_of_eventuallyEq hsame) hQ₀.symm)
  have hline₁ : HasDerivAt (fun u : ℝ => ((u, 0, s₀) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have hνd : HasDerivAt (fun u => Q (u, 0, s₀)) (0, outward (regionAbove x)) 0 :=
    (hQd.comp_hasDerivAt_of_eq 0 hline₁ rfl).congr_deriv (by simp [hL₁, hL₂])
  have eν : (ν.1, ν.2.1) = D (0, outward (regionAbove x)) :=
    hν.unique (hD.comp_hasDerivAt_of_eq 0 hνd hQ₀.symm)
  have eτ₃ : 2 * √edge * τ.2.2 = hhγ * (17 / 20) := hτ₃.unique hTaxis
  set f := weightProfile g N x right with hfdef
  have hfd : HasFDerivAt f (fderiv ℝ f v₀) v₀ :=
    ((contDiff_weightProfile g N x right).differentiable (by simp) _).hasFDerivAt
  -- the root of the profile
  have hsq : ∀ᶠ w in 𝓝 (axisPoint t₀), incl (foot w) 2 ^ 2 = f (Q w) := by
    filter_upwards [hplane] with w hw
    rw [← planeProfile_plane, hw]
    rfl
  have hn1 : ν.1 = outward (regionAbove x) * (depthSlope x right).2 := by
    refine (Prod.ext_iff.1 eν).1.trans ?_
    rw [hD₁]
    ring
  have hedge0 : 0 < √edge := Real.sqrt_pos.2 edge_pos
  refine .inr ?_
  rcases hsI.2.lt_or_eq with hneg | hzero
  · -- away from the face
    set T := incl (foot (axisPoint t₀)) 2 with hTdef
    have hTsign : 0 < outward c * T := by
      let F := fun u : ℝ => incl (e' (P.straight ((doubleCollar hδ hK).sew a
        (layerTetrahedron hδ hK x (!c), sideLeg x right) (0, 0, u)))).2 2
      have hF0 : F 0 = 0 := by
        obtain ⟨h₁, ⟨-, h₂⟩, -⟩ := hγ 0 ⟨by linarith, hr0⟩
        obtain ⟨q, hq₁, hq₂, hq₃⟩ := h₂.self_of_nhds
        simp only at h₁
        simp only [F, hγ0] at h₁ hq₁ hq₂ hq₃ ⊢
        rw [h₁]
        refine sq_eq_zero_iff.1 ((planeProfile_plane _).symm.trans ((congrArg (planeProfile g)
          (hscreenOf (y := 0) hq₁ hq₂ hq₃ (hsmall _ (by simp) (by simp; positivity)
            (by simp)))).trans ?_))
        exact weightProfile_rim (hlr.symm ▸ hx) (by simp) (by norm_num)
      choose! du vu hu' h1u h2u h3u hh' hd' using fun u (hu : u ∈ Icc s₀ 0) =>
        (hγ u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.2.2
      have hm : StrictMonoOn (fun u => -(outward c * F u)) (Icc s₀ 0) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          (fun u hu => ((hd' u hu).continuousAt.const_mul _).neg.continuousWithinAt)
          (fun u hu => ((hd' u (interior_subset hu)).const_mul _).neg.hasDerivWithinAt)
          fun u hu => hh' u (interior_subset hu)
      have := hm ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
      simp only [hF0, mul_zero, neg_zero, neg_neg_iff_pos] at this
      rw [hTdef, axisPoint, ← hs₀def, hT hsI']
      exact this
    have h₁ : 2 * T * (hhγ * (17 / 20)) =
        fderiv ℝ f v₀ ((17 / 20 : ℝ) • (2 * (γ s₀).1 * dγ, vγ.1)) := by
      refine (((hTaxis.pow 2).congr_deriv (by simp [T])).unique ?_)
      refine (hfd.comp_hasDerivAt_of_eq t₀ (hqad.congr_of_eventuallyEq hsame) hQ₀.symm
        ).congr_of_eventuallyEq ?_
      filter_upwards [(haxis.tendsto t₀).eventually hsq] with u hu
      exact hu
    have h₂ : 2 * T * (2 * √edge * ν.2.2) = fderiv ℝ f v₀ (0, outward (regionAbove x)) := by
      refine (((hν₃.pow 2).congr_deriv ?_).unique ?_)
      · simp [T, axisPoint, ← hs₀def, foot, a, he']
      refine (hfd.comp_hasDerivAt_of_eq 0 hνd hQ₀.symm).congr_of_eventuallyEq ?_
      filter_upwards [(hline₁.continuousAt).eventually hsq] with u hu
      exact hu
    have hsplit : ∀ p q : ℝ, fderiv ℝ f v₀ (p, q) =
        p * fderiv ℝ f v₀ (1, 0) + q * fderiv ℝ f v₀ (0, 1) := fun p q => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
    rw [map_smul, smul_eq_mul, hsplit] at h₁
    rw [hsplit] at h₂
    have ht1 : τ.1 = 17 / 20 * ((depthSlope x right).1 * (2 * (γ s₀).1 * dγ) +
        (depthSlope x right).2 * vγ.1) := by
      refine (Prod.ext_iff.1 eτ).1.trans ?_
      rw [map_smul, Prod.smul_fst, hD₁, smul_eq_mul]
    have hm := hminor v₀ hv₀
    have hprod : 0 < (17 / 20) ^ 2 * ((outward c * hhγ) * (outward c * dγ)) *
        ((outward c * (γ s₀).1) * (outward c * T)) * depthMinor g N x right v₀ :=
      mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
        (mul_pos (hb₃ hneg) hTsign)) hm
    have hc1 : outward c * outward c = 1 := by cases c <;> simp [outward]
    have key : (2 * √edge * T) ^ 2 * (τ.2.2 * (ν.1 * τ.2.2 - ν.2.2 * τ.1)) =
        (17 / 20) ^ 2 * ((outward c * hhγ) * (outward c * dγ)) *
        ((outward c * (γ s₀).1) * (outward c * T)) * depthMinor g N x right v₀ := by
      rw [hn1, ht1, depthMinor, ← hfdef]
      linear_combination (T ^ 2 * (outward (regionAbove x) * (depthSlope x right).2) *
          (2 * √edge * τ.2.2 + hhγ * (17 / 20)) - T ^ 2 * (2 * √edge * ν.2.2) *
          (17 / 20 * ((depthSlope x right).1 * (2 * (γ s₀).1 * dγ) +
            (depthSlope x right).2 * vγ.1))) * eτ₃ +
        (hhγ * (17 / 20) * T * outward (regionAbove x) * (depthSlope x right).2 / 2) * h₁ -
        ((17 / 20) ^ 2 * hhγ * T * ((depthSlope x right).1 * (2 * (γ s₀).1 * dγ) +
            (depthSlope x right).2 * vγ.1) / 2) * h₂ -
        ((17 / 20) ^ 2 * hhγ * dγ * (γ s₀).1 * T * outward (regionAbove x) *
          ((depthSlope x right).2 * fderiv ℝ f v₀ (1, 0) -
            (depthSlope x right).1 * fderiv ℝ f v₀ (0, 1)) * (1 + outward c * outward c)) * hc1
    rw [← key] at hprod
    exact pos_of_mul_pos_right hprod (sq_nonneg _)
  · -- at the face
    have hγs : γ s₀ = 0 := by rw [hzero, hγ0]
    have hT0 : HasDerivAt (fun u => incl (foot (u, 0, s₀)) 2) 0 0 := by
      have hΓd : HasDerivAt (fun u : ℝ => (Γ (u, 0, s₀)).1) 0 0 :=
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hL.comp_hasDerivAt_of_eq 0 hline₁ rfl)).congr_deriv hL₁
      have hΓ0 : (Γ (0, 0, s₀)).1 = 0 := by rw [hΓ₀, hγs]; rfl
      have hev : ∀ᶠ u in 𝓝 (0 : ℝ),
          |incl (foot (u, 0, s₀)) 2| ≤ √|M| * |(Γ (u, 0, s₀)).1| := by
        filter_upwards [hline₁.continuousAt.eventually hsq,
          hνd.continuousAt.eventually (hU.mem_nhds (show Q (0, 0, s₀) ∈ U by
            have e : Q (0, 0, s₀) = v₀ := hQ₀
            rw [e]; exact hv₀))] with u hu hmem
        have h := hbound _ hmem (sq_nonneg _)
        rw [← hu] at h
        have h' := Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right (le_abs_self M)
          (sq_nonneg _)))
        rwa [Real.sqrt_mul (abs_nonneg M), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h'
      have h0 : incl (foot (0, 0, s₀)) 2 = 0 := by
        have := hev.self_of_nhds
        rw [hΓ0, abs_zero, mul_zero] at this
        exact abs_nonpos_iff.1 this
      rw [hasDerivAt_iff_isLittleO]
      simp only [h0, sub_zero, smul_zero]
      have hlo := hasDerivAt_iff_isLittleO.1 hΓd
      simp only [hΓ0, sub_zero, smul_zero] at hlo
      exact (Asymptotics.IsBigO.of_bound (√|M|) (by simpa using hev)).trans_isLittleO hlo
    have hν0 : ν.2.2 = 0 := by
      have h := hν₃.unique hT0
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h
    rw [hν0, zero_mul, sub_zero, show τ.2.2 * (ν.1 * τ.2.2) = ν.1 * τ.2.2 ^ 2 by ring, hn1]
    refine mul_pos (depthSlope_pos x right) (lt_of_le_of_ne (sq_nonneg _) fun h => ?_)
    rw [eq_comm, sq_eq_zero_iff] at h
    rw [h, mul_zero] at eτ₃
    rw [← eτ₃, mul_zero] at hdrop
    exact lt_irrefl _ hdrop

omit hN

/-- **The side legs at the rims**: over a long last part of the band a leg falls to one half across
from the strands, at the depth of its layer, framed to the viewer. -/
theorem eventually_rimLeg (g : ℕ) :
    ∀ᶠ N in atTop, ∀ᶠ w₁ in 𝓝[<] (2 / 3 : ℝ), ∀ w₂ ∈ Ioo w₁ (2 / 3 : ℝ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
        (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks r₀ d σ : ℝ} (P : LayerPosition A N Ks ε η r₀)
        (S : LayerSeparation P d w₁ w₂ σ), 0 < d → d ≤ 1 / 100 →
      ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain R →
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ h₁ ∈ Ioo (1 / 2 : ℝ) 1,
        (∀ x c right, regionAcross x
            (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
          ∀ t ∈ Icc (19 / 20 : ℝ) 1,
            h₁ ≤ S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t) →
      ∀ {μ₀ : ℝ} {cl₀ : ℝ → ℝ}, IsBandLevel g μ₀ cl₀ → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl),
        (∀ h ∈ Icc h₁ 1, cl h = cl₀ (1 - collarProfile (e * collarProfileInv (1 - h)))) →
      ∀ (x : RegionIndex g) (c right : Bool) b,
        regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
          none →
        (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b →
        (S.legView (R 1) hc (layerTetrahedron hδ hK x c, sideLeg x right) 1).2.2 = 1 / 2 ∧
        ∀ t ∈ Icc (19 / 20 : ℝ) 1,
          let a := (layerTetrahedron hδ hK x c, sideLeg x right)
          outward c * (deriv (S.legView (R 1) hc a) t).2.2 < 0 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a t).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
            outward (right == x.isLeft) * ((S.legView (R 1) hc a t).2.1 - 1 / 2)) ∧
          HasExcess (R 1) g N (S.legView (R 1) hc a t) (· = cl (S.legHeight a t)) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) t) (S.sewFraming (R 1) hc a b t) := by
  filter_upwards [eventually_rimProfile g, eventually_rimLeg_height g] with N hprof hheight
  -- below the weights of the flat part
  have hflat : ∀ᶠ w₁ in 𝓝[<] (2 / 3 : ℝ), ∀ x right,
      regionAcross x (sideCorners (regionAbove x) right).1 = none →
      ∀ s ∈ Icc (-(17 / 400) : ℝ) 0,
        weightProfile g N x right (-s / 4, 1 / 3 + s / 12) = edge → 2 / 3 + s / 6 < w₁ :=
    eventually_all.2 fun x => eventually_all.2 fun right => eventually_imp_distrib_left.2
      fun hx => by
      obtain ⟨hanti, hder, -, -⟩ := hprof x right hx
      obtain ⟨ρ, hρ, hlow⟩ := Metric.eventually_nhds_iff.1
        ((((contDiff_weightProfile g N x right).continuous.comp
          ((continuous_neg.div_const 4).prodMk
            (continuous_const.add (continuous_id.div_const 12)))).tendsto (0 : ℝ)).eventually
          (eventually_lt_nhds (show weightProfile g N x right (-0 / 4, 1 / 3 + 0 / 12) < edge by
            rw [weightProfile_rim hx (by simp) (by norm_num)]; exact edge_pos)))
      filter_upwards [Ioo_mem_nhdsLT (show 2 / 3 - ρ / 6 < (2 / 3 : ℝ) by linarith)]
        with w₁ hw s hs he
      by_contra hcon
      have : dist s 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
        linarith [hw.1]
      exact (hlow this).ne he
  filter_upwards [hflat, hheight] with w₁ hw₁ hheight w₂ hw₂
  filter_upwards [hheight w₂ hw₂] with ε hheight
  -- the ends are short
  have hcorner := fun x right (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none) =>
    (hprof x right hx).2.2.2
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 17 / 400 ∧ ∀ x right,
      regionAcross x (sideCorners (regionAbove x) right).1 = none →
      ∃ (U : Set (ℝ × ℝ)) (M : ℝ), IsOpen U ∧
        U ⊆ {v | v.2 ∈ Icc (3 / 10 : ℝ) (7 / 20) ∧ v.1 ≤ 1 / 50} ∧
        (∀ v ∈ U, 0 < depthMinor g N x right v) ∧
        (∀ v ∈ U, 0 ≤ v.1 → weightProfile g N x right v ≤ M * v.1) ∧
        ∀ r ≤ η, ∀ v : ℝ × ℝ, 0 ≤ v.1 → v.1 ≤ r / 4 → |v.2 - 1 / 3| ≤ √r → v ∈ U := by
    refine Filter.Eventually.and
      (nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 17 / 400 by norm_num)))
      (eventually_all.2 fun x => eventually_all.2 fun right =>
        eventually_imp_distrib_left.2 fun hx => ?_)
    obtain ⟨hm, M, hM⟩ := hcorner x right hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hm.and hM)
    filter_upwards [nhdsWithin_le_nhds (((by fun_prop : Continuous fun η : ℝ =>
        max (η / 4) (√η)).tendsto' 0 0 (by simp)).eventually
          (eventually_lt_nhds (show (0 : ℝ) < min ρ (1 / 100) by positivity)))] with η hη
    refine ⟨ball (0, 1 / 3) (min ρ (1 / 100)), M, isOpen_ball, fun v hv => ?_,
      fun v hv => (hball ((mem_ball.1 hv).trans_le (min_le_left _ _))).1.2,
      fun v hv => (hball ((mem_ball.1 hv).trans_le (min_le_left _ _))).2,
      fun r hr v h₀ h₁ h₂ => ?_⟩
    · have h := (mem_ball.1 hv).trans_le (min_le_right _ _)
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, sub_zero] at h
      exact ⟨⟨by linarith [h.2.1], by linarith [h.2.2]⟩, by linarith [h.1.2]⟩
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h₀]
      refine lt_of_le_of_lt (max_le_max ?_ ?_) hη
      · linarith
      · exact h₂.trans (Real.sqrt_le_sqrt hr)
  filter_upwards [hsmall, hheight] with η ⟨hη, hU⟩ hheight
  intro δ hδ hK hN A Ks r₀ d σ P S hd hd' R _ hR h₁ hh₁ hlow μ₀ cl₀ hc₀
  obtain ⟨hr₀, hrη, -⟩ := P.legLength_mem
  have hr : P.legLength ≤ 17 / 400 := by linarith
  have hmain : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ (x : RegionIndex g) (c right : Bool)
      (b : Fin (doubleCollar hδ hK).card × Fin 4),
      regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b →
      ∀ t ∈ Icc (19 / 20 : ℝ) 1, 0 < e → t ∈ Icc (19 / 20 : ℝ) 1 →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl),
        (∀ h ∈ Icc h₁ 1, cl h = cl₀ (1 - collarProfile (e * collarProfileInv (1 - h)))) →
        let a := (layerTetrahedron hδ hK x c, sideLeg x right)
        outward c * (deriv (S.legView (R 1) hc a) t).2.2 < 0 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a t).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          (∀ s : RegionStrand g, |rayPlace s - 1 / 2| + straightScale (g + 2) / 10 <
            outward (right == x.isLeft) * ((S.legView (R 1) hc a t).2.1 - 1 / 2)) ∧
          HasExcess (R 1) g N (S.legView (R 1) hc a t) (· = cl (S.legHeight a t)) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) t) (S.sewFraming (R 1) hc a b t) :=
    eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun c : Bool =>
    eventually_all.2 fun right : Bool =>
      eventually_all.2 fun b : Fin (doubleCollar hδ hK).card × Fin 4 =>
    eventually_imp_distrib_left.2 fun hx : regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none =>
    eventually_imp_distrib_left.2 fun hab :
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b => by
    obtain ⟨-, -, -, hlr, -⟩ := sideCorners_spec (regionAbove x) right
    obtain ⟨hanti, hder, hstart, -⟩ := hprof x right (hlr.symm ▸ hx)
    obtain ⟨U, M, hUo, hUsub, hminor, hbound, hsmall⟩ := hU x right (hlr.symm ▸ hx)
    have hbelow : ∀ t ∈ Icc (19 / 20 : ℝ) 1,
        S.legHeight (layerTetrahedron hδ hK x c, sideLeg x right) t ∈ Ico h₁ 1 :=
      fun t ht => ⟨hlow x c right hx t ht, (hheight hN P S hd hd' x c right hx t ht).2⟩
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) fun t₀ ht₀ => ?_
    rcases le_or_gt (17 / 20 * (t₀ - 1)) (-P.legLength) with h | h
    · exact eventually_legRead_straight (S := S) hN hd hR hh₁ hc₀ hx hab hbelow hanti hder hstart
        (hw₁ x right (hlr.symm ▸ hx)) ht₀ h
    · exact eventually_legRead_segment (S := S) hN hR hh₁ hc₀ hx hab hr hbelow hUo hUsub hminor
        hbound (hsmall _ hrη.le) ht₀ h
  filter_upwards [nhdsWithin_le_nhds hmain, self_mem_nhdsWithin]
    with e he (he0 : 0 < e) μ cl hc hagree x c right b hx hab
  refine ⟨?_, fun t ht => he x c right b hx hab t ht he0 ht hc hagree⟩
  -- at the face the leg is at one half
  obtain ⟨Δ, γ, hγ0, hγ⟩ := P.exists_rimSegment hx hab hr
  obtain ⟨hz, ⟨-, hq⟩, -⟩ := hγ 0 ⟨by linarith, hr₀⟩
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := hq.self_of_nhds
  obtain ⟨-, -, -, hlr, -⟩ := sideCorners_spec (regionAbove x) right
  set e' := BordismB.cylinderDiffeomorph (atomSurface g).surface
  have hb := exists_rimMate hx hab
  have hab' := hab
  rw [hb] at hab'
  have hplace : P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) 1 = rimPlace Δ (γ 0) := by
    rw [P.legPlace_eq_sew hab (by norm_num) (by norm_num), sub_self, mul_zero]
    rw [← hb] at hab'
    refine Eq.trans ?_ hz
    simp only
    rw [hb]
    exact (P.map_sew_side (hb ▸ hab') (s := 0) (by norm_num)).self_of_nhds
  have hfoot : incl (e' (P.legPlace (layerTetrahedron hδ hK x c, sideLeg x right) 1)).2 2 = 0 := by
    rw [hγ0] at hq₁ hq₂ hq₃ hplace
    simp only [Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hq₁ hq₂ hq₃
    rw [hplace, rimPlace, SurfacePattern.cylinderDiffeomorph_level, ← pow_eq_zero_iff two_ne_zero,
      ← planeProfile_plane]
    simp only [Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [hq₁, plane_sheet (referenceTriangle_profile_nonneg hN x q hδ),
      referenceTriangle_eq_weightScreen x right (by
        linarith [pole_add_sideCorners (regionAbove x) right q]), hq₂, hq₃]
    exact weightProfile_rim (hlr.symm ▸ hx) rfl (by norm_num)
  show 1 / 2 + (bandPoint g ((e' (S.move _)).2, cl (e' (S.move _)).1)).2.2 / (2 * √edge) = 1 / 2
  rw [S.move_foot, bandPoint_snd_snd_of_zero hfoot (hc.mem_Ico (Subtype.coe_prop _)), zero_div,
    add_zero]

end FurtherProofs.Orbifold

end
