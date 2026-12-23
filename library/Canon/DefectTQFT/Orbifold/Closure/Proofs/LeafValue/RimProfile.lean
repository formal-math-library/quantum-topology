/-
The profile and the ray frame in the weights at the middle of an outer edge.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.RimPoints
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.FlatProfile

/-!
# The profile at the middle of an outer edge

For a large exponent the profile along the straight end of a side leg falls to zero at the rim,
strictly where it is below the edge.  So at the middle of the outer edge it grows with the weight at
the end and is stationary along the edge; with the depth of the ray frame this gives a positive
minor, which is the sense of turning of a leg there.

## Main definitions

* `FurtherProofs.Orbifold.weightProfile`: the profile at the screen of two weights.
* `FurtherProofs.Orbifold.depthMinor`: its minor with the depth of the ray frame.

## Main results

* `FurtherProofs.Orbifold.eventually_rimProfile`: the profile along the leg and at the middle.
* `FurtherProofs.Orbifold.exists_fderiv_weightRead`: the reading in the weights.
-/

open Set Filter Function Topology Metric DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir peak mid one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open DefectTQFT.TetraSystem (faceDiffeo)
open Canon.HandlebodyProfile (edge edge_pos)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {x : RegionIndex g} {right : Bool}

/-- The profile of the disc at the screen of two weights. -/
def weightProfile (g N : ℕ) (x : RegionIndex g) (right : Bool) (v : ℝ × ℝ) : ℝ :=
  planeProfile g (screenDisc g N x (weightScreen x right v))

/-- The change of the depth of the ray frame by the weights at the end and at the other corner. -/
def depthSlope (x : RegionIndex g) (right : Bool) : ℝ × ℝ :=
  (outward (regionAbove x) / 8 + straightScale (g + 2) * (slitDir.im / 20) * outward right,
    outward (regionAbove x) / 8 - straightScale (g + 2) * (slitDir.im / 20) * outward right)

/-- The minor of the profile and the depth in the weights, outwards. -/
def depthMinor (g N : ℕ) (x : RegionIndex g) (right : Bool) (v : ℝ × ℝ) : ℝ :=
  outward (regionAbove x) *
    ((depthSlope x right).2 * fderiv ℝ (weightProfile g N x right) v (1, 0) -
      (depthSlope x right).1 * fderiv ℝ (weightProfile g N x right) v (0, 1))

/-- The depth rises with the other weight outwards. -/
theorem depthSlope_pos (x : RegionIndex g) (right : Bool) :
    0 < outward (regionAbove x) * (depthSlope x right).2 := by
  have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
  have hs : straightScale (g + 2) ≤ 1 / 24000 := by
    rw [straightScale, ← hp]
    gcongr
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have hb : |straightScale (g + 2) * (slitDir.im / 20) * outward right| ≤ 1 / 10000 := by
    rw [abs_mul, abs_mul, DualModel.abs_outward, mul_one, abs_of_pos (straightScale_pos _),
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
    linarith [straightScale_pos (g + 2)]
  obtain ⟨h₀, h₁⟩ := abs_le.1 hb
  simp only [depthSlope]
  generalize straightScale (g + 2) * (slitDir.im / 20) * outward right = k at h₀ h₁ ⊢
  cases regionAbove x <;> simp [outward] <;> linarith

/-- The screen of the straight end of a side leg. -/
theorem weightScreen_axis (x : RegionIndex g) (right : Bool) (s : ℝ) :
    weightScreen x right (-s / 4, 1 / 3 + s / 12) =
      ((1 + s) * (sideEnd (regionAbove x) right).1,
        (1 + s) * (sideEnd (regionAbove x) right).2.1) := by
  simp only [weightScreen, sideEnd, Prod.mk.injEq]
  constructor <;> ring

/-- The profile of the weights is smooth. -/
theorem contDiff_weightProfile (g N : ℕ) (x : RegionIndex g) (right : Bool) :
    ContDiff ℝ ∞ (weightProfile g N x right) := by
  obtain ⟨L, hL⟩ := exists_footEquiv x
  have e : weightProfile g N x right = (fun z => planeProfile g ((discMap g N z).re,
      (discMap g N z).im)) ∘ fun v => L (weightScreen x right v) + layerFoot x 0 - 1 := by
    funext v
    simp only [weightProfile, screenDisc, comp_apply, hL]
  rw [e]
  refine (contDiff_planeProfile_discMap g N).comp
    (((L.contDiff.comp ?_).add contDiff_const).sub contDiff_const)
  unfold weightScreen
  fun_prop

/-- The straight point of two weights. -/
theorem exists_weightPoint {v : ℝ × ℝ} (h₁ : v.1 ∈ Icc (0 : ℝ) (1 / 50))
    (h₂ : v.2 ∈ Icc (3 / 10 : ℝ) (7 / 20)) (x : RegionIndex g) (right : Bool) :
    ∃ q : stdSimplex ℝ (Fin 3), q (sideCorners (regionAbove x) right).1 = v.1 ∧
      q (sideCorners (regionAbove x) right).2 = v.2 ∧ 63 / 100 ≤ q (poleIdx (regionAbove x)) ∧
      layerFoot x ((weightScreen x right v).1, (weightScreen x right v).2, 0) - 1 =
        referencePoint g x q := by
  obtain ⟨q, he, ho, hp, hfoot⟩ :=
    exists_simplex_of_mem_sideRoom (weightScreen_mem_sideRoom (x := x) (right := right) h₁ h₂)
  rw [sideWeights_weightScreen] at he ho
  exact ⟨q, he, ho, hp, by rw [hfoot, regionPoint_reference, add_sub_cancel_right]⟩

/-- On the outer edge the profile is zero, and above it not negative. -/
theorem weightProfile_rim
    (hx : regionAcross x (sideCorners (regionAbove x) right).1 = none) {v : ℝ × ℝ}
    (h₁ : v.1 = 0) (h₂ : v.2 ∈ Icc (3 / 10 : ℝ) (7 / 20)) :
    weightProfile g N x right v = 0 := by
  obtain ⟨q, he, -, hp, hfoot⟩ :=
    exists_weightPoint (x := x) (right := right) (v := v) (by norm_num [h₁]) h₂
  obtain ⟨hle, hne⟩ := sideCorners_spec (regionAbove x) right
  obtain ⟨hside, -⟩ := side_of_outer hx hle (he.trans h₁)
  obtain ⟨hn, hp'⟩ := planeProfile_discMap (N := N) (referencePoint_mem x q)
  have hy := le_abs_im_referencePoint x q (by linarith)
  simp only [weightProfile, screenDisc, hfoot]
  refine le_antisymm (le_of_not_gt fun h => ?_) (hn.2 fun k => ?_)
  · linarith [(hp'.1 h).1]
  · have := Complex.abs_im_le_norm (referencePoint g x q - k.val)
    simp at this ⊢
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]

/-- **The reading of the frame in the weights**: its depth is affine. -/
theorem exists_fderiv_weightRead {v : ℝ × ℝ}
    (hv : weightScreen x right v ∈ sideRoom x right) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun w => screenRead x (weightScreen x right w)) D v ∧
        ∀ h, (D h).1 = (depthSlope x right).1 * h.1 + (depthSlope x right).2 * h.2 := by
  have hw : ContDiff ℝ ∞ (weightScreen x right) := by unfold weightScreen; fun_prop
  have hd : DifferentiableAt ℝ (fun w => screenRead x (weightScreen x right w)) v :=
    ((contDiffAt_screenRead hv).comp v hw.contDiffAt).differentiableAt (by simp)
  refine ⟨_, hd.hasFDerivAt, fun h => ?_⟩
  have haff : (fun w => (screenRead x (weightScreen x right w)).1) = fun w =>
      (1 / 2 - outward (regionAbove x) / 8) +
        ((depthSlope x right).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (depthSlope x right).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    funext w
    refine (pagePlace_layerFoot_fst x
      ((weightScreen x right w).1, (weightScreen x right w).2, 0)).trans ?_
    simp [weightScreen, depthSlope]
    ring
  have h₁ : HasFDerivAt (fun w => (screenRead x (weightScreen x right w)).1)
      ((depthSlope x right).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (depthSlope x right).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
    rw [haff]
    exact (ContinuousLinearMap.hasFDerivAt _).const_add _
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L h)
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp v hd.hasFDerivAt).unique h₁)

/-- **On the straight end a leg turns with its side**, its first direction to the viewer. -/
theorem weightRead_turn {s : ℝ} (hs : s ∈ Icc (-(17 / 400) : ℝ) 0) {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hD : HasFDerivAt (fun w => screenRead x (weightScreen x right w)) D
      (-s / 4, 1 / 3 + s / 12)) :
    0 < outward (right == x.isLeft) * (D (-(1 / 4), 1 / 12)).2 ∧
      0 < outward (right == x.isLeft) *
        ((D (0, outward (regionAbove x))).1 * (D (-(1 / 4), 1 / 12)).2 -
          (D (0, outward (regionAbove x))).2 * (D (-(1 / 4), 1 / 12)).1) := by
  set b := regionAbove x
  set σ := outward b
  set q := layerBase x + layerFrame x ((1 + s) • sideEnd b right)
  have hp : peak (g + 2) = 1000 * ((g : ℝ) + 3) := by simp [peak]; ring
  have him : σ * q.2.1 = peak (g + 2) * ((1 + (1 + s) / 3) / 2) +
      σ * outward right * ((1 + s) / 3) * (slitDir.im / 20) := by
    rw [show q.2.1 = _ from (layerFoot_apply x ((1 + s) • sideEnd b right)).2]
    simp only [σ, b]
    cases regionAbove x <;> cases right <;> simp [sideEnd, outward] <;> ring
  have htiny : |σ * outward right * ((1 + s) / 3) * (slitDir.im / 20)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, DualModel.abs_outward, DualModel.abs_outward, one_mul, one_mul,
      abs_of_nonneg (show 0 ≤ (1 + s) / 3 by linarith [hs.1]),
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
    linarith [hs.2]
  obtain ⟨t₀, t₁⟩ := abs_le.1 htiny
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hhigh : 300 * (((g + 2 : ℕ) : ℝ) + 1) < σ * q.2.1 := by
    rw [him, hp]
    push_cast
    nlinarith [hs.1, mul_nonneg hg (show 0 ≤ 1 + s by linarith [hs.1])]
  have hpeak : σ * q.2.1 < peak (g + 2) := by
    rw [him, hp]
    nlinarith [hs.2, mul_nonneg hg (show 0 ≤ -s by linarith [hs.2])]
  obtain ⟨L, κ, hκ, hL, hLv⟩ := exists_fderiv_planeRead b hhigh hpeak
  -- the same derivative on the screen
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((2 * σ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((outward right • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod 0)
  set p : ℝ × ℝ := (-s / 4, 1 / 3 + s / 12)
  have hws : HasFDerivAt (fun w => layerBase x + layerFrame x
      ((weightScreen x right w).1, (weightScreen x right w).2, (1 + s) / 12))
      ((layerFrame x : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp M) p := by
    have e : (fun w : ℝ × ℝ => ((weightScreen x right w).1, (weightScreen x right w).2,
        (1 + s) / 12)) = fun w => ((-σ, (0 : ℝ), (1 + s) / 12) : ℝ × ℝ × ℝ) + M w := by
      funext w
      simp [weightScreen, M, σ, b]
      ring
    have hi : HasFDerivAt (fun w : ℝ × ℝ => ((weightScreen x right w).1,
        (weightScreen x right w).2, (1 + s) / 12)) M p := e ▸ M.hasFDerivAt.const_add _
    exact ((layerFrame x : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).hasFDerivAt.comp p hi).const_add _
  have hq : layerBase x + layerFrame x
      ((weightScreen x right p).1, (weightScreen x right p).2, (1 + s) / 12) = q := by
    simp only [p, q, weightScreen_axis]
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sideEnd, b]
    ring
  have hDM : D = L.comp ((layerFrame x : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp M) := by
    refine hD.unique (((hq.symm ▸ hL).comp p hws).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_))
    simp [screenRead, planeRead, layerFrame_apply]
  have hv : layerFrame x (M (-(1 / 4), 1 / 12)) =
      layerFrame x (sideEnd b right - (0, 0, 1 / 12)) := by
    congr 1
    simp [M, sideEnd, σ]
    refine ⟨?_, ?_⟩ <;> ring
  have hn : layerFrame x (M (0, σ)) = layerFrame x (sideEdge b right) := by
    congr 1
    simp only [M, sideEdge, σ]
    cases b <;> cases right <;> simp [outward]
  obtain ⟨s₁, s₂⟩ := sideArea_pos x right (1 + s)
  set v := layerFrame x (sideEnd b right)
  set n := layerFrame x (sideEdge b right)
  obtain ⟨e₁, e₂⟩ := hLv (layerFrame x (M (-(1 / 4), 1 / 12)))
  obtain ⟨f₁, f₂⟩ := hLv (layerFrame x (M (0, σ)))
  have hplane : ∀ u : ℝ × ℝ × ℝ, planeCross u (layerFrame x (sideEnd b right - (0, 0, 1 / 12))) =
      planeCross u v ∧ (layerFrame x (sideEnd b right - (0, 0, 1 / 12))).2.1 = v.2.1 := fun u => by
    simp [v, planeCross, layerFrame_apply]
  rw [hv, (hplane 0).2] at e₁
  rw [hv, (hplane _).1] at e₂
  rw [hn] at f₁ f₂
  simp only [hDM, ContinuousLinearMap.comp_apply]
  change 0 < _ * (L (layerFrame x (M _))).2 ∧ 0 < _ * ((L (layerFrame x (M _))).1 *
    (L (layerFrame x (M _))).2 - (L (layerFrame x (M _))).2 * (L (layerFrame x (M _))).1)
  rw [hv, hn, e₁, e₂, f₁, f₂]
  refine ⟨by rw [mul_left_comm]; exact mul_pos hκ s₁, ?_⟩
  have hσ : σ * σ = 1 := by simp only [σ]; cases b <;> simp [outward]
  refine lt_of_lt_of_eq (mul_pos (mul_pos (mul_pos (straightScale_pos (g + 2)) hκ)
    (sub_pos.2 hpeak)) s₂) ?_
  simp only [planeCross, planePole, Prod.fst_sub, Prod.snd_sub]
  linear_combination (-straightScale (g + 2) * κ * outward (right == x.isLeft) * peak (g + 2) *
    (n.1 * v.2.1 - n.2.1 * v.1)) * hσ

/-- **For a large exponent the profile at a rim**: along the straight end of a side leg it rises
from zero away from the rim, strictly below the edge, and is the edge about its start; near the
middle it is below the edge, at most a multiple of the weight at the end, with positive minor. -/
theorem eventually_rimProfile (g : ℕ) :
    ∀ᶠ N in atTop, ∀ (x : RegionIndex g) (right : Bool),
      regionAcross x (sideCorners (regionAbove x) right).1 = none →
      let φ := fun s : ℝ => weightProfile g N x right (-s / 4, 1 / 3 + s / 12)
      AntitoneOn φ (Icc (-(17 / 400)) 0) ∧
        (∀ s ∈ Icc (-(17 / 400)) 0, φ s < edge → ∃ d < 0, HasDerivAt φ d s) ∧
        (∀ᶠ s in 𝓝 (-(17 / 400) : ℝ), φ s = edge) ∧
        (∀ᶠ v in 𝓝 ((0 : ℝ), (1 / 3 : ℝ)),
          weightProfile g N x right v < edge ∧ 0 < depthMinor g N x right v) ∧
        ∃ M : ℝ, ∀ᶠ v in 𝓝 ((0 : ℝ), (1 / 3 : ℝ)), 0 ≤ v.1 →
          weightProfile g N x right v ≤ M * v.1 := by
  choose L hL using fun x : RegionIndex g => exists_footEquiv x
  have hline : ∀ (x : RegionIndex g) (right : Bool), ∀ s ∈ Icc (-(17 / 400) : ℝ) 0,
      ∃ q : stdSimplex ℝ (Fin 3), q (sideCorners (regionAbove x) right).1 = -s / 4 ∧
        q (sideCorners (regionAbove x) right).2 = 1 / 3 + s / 12 ∧
        63 / 100 ≤ q (poleIdx (regionAbove x)) ∧ (s < 0 → ∀ l, 0 < q l) ∧
        layerFoot x ((weightScreen x right (-s / 4, 1 / 3 + s / 12)).1,
          (weightScreen x right (-s / 4, 1 / 3 + s / 12)).2, 0) - 1 = referencePoint g x q := by
    intro x right s hs
    obtain ⟨q, he, ho, hp, hfoot⟩ := exists_weightPoint (x := x) (right := right)
      (v := (-s / 4, 1 / 3 + s / 12)) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨-, -, -, -, huniq⟩ := sideCorners_spec (regionAbove x) right
    refine ⟨q, he, ho, hp, fun h l => ?_, hfoot⟩
    by_cases h₁ : l = (sideCorners (regionAbove x) right).1
    · rw [h₁, he]; linarith
    by_cases h₂ : l = poleIdx (regionAbove x)
    · rw [h₂]; linarith
    · rw [huniq l h₁ h₂, ho]; linarith [hs.1]
  have hleg := eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun right : Bool =>
    eventually_imp_distrib_left.2 fun
      hx : regionAcross x (sideCorners (regionAbove x) right).1 = none =>
    eventually_planeProfile_leg (g := g)
      (γ := fun s => layerFoot x ((weightScreen x right (-s / 4, 1 / 3 + s / 12)).1,
        (weightScreen x right (-s / 4, 1 / 3 + s / 12)).2, 0) - 1)
      (γ' := fun _ => L x ((sideEnd (regionAbove x) right).1, (sideEnd (regionAbove x) right).2.1))
      (a := -(17 / 400)) (b := 0)
      (fun s _ => by
        have h := ((hasDerivAt_id s).const_add 1).smul_const
          (L x ((sideEnd (regionAbove x) right).1, (sideEnd (regionAbove x) right).2.1))
        rw [one_smul] at h
        refine (h.add_const (layerFoot x 0 - 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun u => ?_)
        simp only [weightScreen_axis, id_eq, ← map_smul, Prod.smul_mk, smul_eq_mul]
        exact (congrArg (· - 1) (hL x ((1 + u) * (sideEnd (regionAbove x) right).1,
          (1 + u) * (sideEnd (regionAbove x) right).2.1))).trans (by abel))
      continuousOn_const
      (fun s hs => by
        obtain ⟨q, -, -, hp, -, e⟩ := hline x right s hs
        rw [e]
        exact ⟨referencePoint_mem x q, le_abs_im_referencePoint x q (by linarith)⟩)
      (fun s hs hb => by
        obtain ⟨q, he, ho, hp, hpos, e⟩ := hline x right s hs
        obtain ⟨q', -, -, -, hpos', e'⟩ := hline x right (-(17 / 400)) ⟨le_rfl, by norm_num⟩
        obtain ⟨hle, -⟩ := sideCorners_spec (regionAbove x) right
        obtain rfl : s = 0 := by
          refine hs.2.eq_of_not_lt fun h => ?_
          rw [e] at hb
          exact (quadBump_pos (referencePoint_mem_domain x (hpos h)).1).ne' hb
        obtain ⟨hside, hoff⟩ := side_of_outer hx hle (he.trans (by norm_num))
        obtain ⟨hA, hU⟩ := hoff fun i hi => by
          obtain ⟨-, -, -, -, huniq⟩ := sideCorners_spec (regionAbove x) right
          by_cases h₂ : i = poleIdx (regionAbove x)
          · rw [h₂]; linarith
          · rw [huniq i hi h₂, ho]; norm_num
        have hneg := fderiv_quadBump_neg hside hA hU (referencePoint_mem_domain x
          (hpos' (by norm_num))).1
        rw [e]
        rw [show referencePoint g x q - referencePoint g x q' = (17 / 400 : ℝ) •
          L x ((sideEnd (regionAbove x) right).1, (sideEnd (regionAbove x) right).2.1) by
            rw [← e, ← e', hL, hL, weightScreen_axis, weightScreen_axis, ← map_smul,
              Prod.smul_mk, smul_eq_mul, smul_eq_mul,
              show ∀ a b c : ℂ, a + c - 1 - (b + c - 1) = a - b from fun a b c => by ring,
              ← map_sub, Prod.mk_sub_mk]
            (congr 1; ext <;> ring), map_smul, smul_eq_mul] at hneg
        linarith)
  filter_upwards [hleg, eventually_flat_foot g (show (0 : ℝ) < 1 / 100 by norm_num)]
    with N hN hflat x right hx φ
  obtain ⟨hanti, -, hder⟩ := hN x right hx
  change AntitoneOn φ _ at hanti
  refine ⟨hanti, fun s hs h => hder s hs h, ?_, ?_⟩
  · -- the start is in the flat part
    set w : ℝ × ℝ × ℝ := (0, 0, 17 / 400) with hwdef
    have hp := (TetraSystem.faceDiffeo_mem_openStar (sideLeg x right) (w := w)
      (by simp [w, Prod.norm_def]; norm_num) (show (0 : ℝ) ≤ 17 / 400 by norm_num)).1
    set q := stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ with hq
    obtain ⟨hce, hco, -, hlr, huniq⟩ := sideCorners_spec (regionAbove x) right
    have hwt : ((q (sideCorners (regionAbove x) right).1 : ℝ),
        q (sideCorners (regionAbove x) right).2) = (17 / 1600, 1 / 3 - 17 / 4800) := by
      have h := rimWeights_apply x right 0 (-(17 / 400))
      simp only [rimWeights, neg_neg, Prod.mk.injEq] at h
      refine Prod.ext ?_ ?_
      · show q _ = _
        rw [hq, collapse_apply_other _ _ hce, hlr]
        exact (TetraSystem.bary_faceDiffeo_self (sideLeg x right) w).trans (by norm_num [w])
      · show q _ = _
        rw [hq, collapse_apply_other _ _ hco]
        exact h.2.trans (by norm_num)
    obtain ⟨hqe, hqo⟩ := Prod.mk.injEq .. ▸ hwt
    have hsum := pole_add_sideCorners (regionAbove x) right q
    have hscr : (layerScreen (regionAbove x) (faceDiffeo (sideLeg x right) w)).1 =
        (1 - 17 / 400) * (sideEnd (regionAbove x) right).1 := by
      rw [hwdef, layerScreen_sideFace]
      simp
    have hσ : outward (regionAbove x) * (layerScreen (regionAbove x)
        (faceDiffeo (sideLeg x right) w)).1 = -(383 / 1200) := by
      rw [hscr]
      cases regionAbove x <;> simp [sideEnd, outward] <;> norm_num
    have hu := hflat x _ hp (by rw [hσ]; norm_num) (by rw [hσ]; norm_num) fun e he => .inl (by
      rw [← hq]
      by_cases h₁ : e = (sideCorners (regionAbove x) right).1
      · rw [h₁, hqe]; norm_num
      · rw [huniq e h₁ he, hqo]; norm_num)
    rw [← hq, referenceTriangle_eq_weightScreen x right (by linarith), hwt] at hu
    have hc : Continuous fun s : ℝ =>
        screenDisc g N x (weightScreen x right (-s / 4, 1 / 3 + s / 12)) := by
      simp only [screenDisc, hL]
      have hz : Continuous fun s : ℝ => discMap g N
          (L x (weightScreen x right (-s / 4, 1 / 3 + s / 12)) + layerFoot x 0 - 1) :=
        (contDiff_discMap g N).1.continuous.comp (by unfold weightScreen; fun_prop)
      exact (Complex.continuous_re.comp hz).prodMk (Complex.continuous_im.comp hz)
    exact (hc.tendsto' _ _ (by norm_num)).eventually (hu.mono fun u hu => hu)
  set f := weightProfile g N x right with hf
  have hsm := contDiff_weightProfile g N x right
  have hcont : Continuous (fderiv ℝ f) := hsm.continuous_fderiv (by simp)
  have hd : HasFDerivAt f (fderiv ℝ f (0, 1 / 3)) (0, 1 / 3) :=
    (hsm.differentiable (by simp) _).hasFDerivAt
  have hφ0 : φ 0 = 0 := weightProfile_rim hx (by norm_num) (by norm_num)
  have hfb : fderiv ℝ f (0, 1 / 3) (0, 1) = 0 := by
    have h1 := hd.comp_hasDerivAt_of_eq (1 / 3 : ℝ)
      ((hasDerivAt_const _ (0 : ℝ)).prodMk (hasDerivAt_id _)) rfl
    refine h1.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (3 / 10 : ℝ) < 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) < 7 / 20 by norm_num)] with u hu
    exact weightProfile_rim hx rfl (Ioo_subset_Icc_self hu)
  have hfa : 0 < fderiv ℝ f (0, 1 / 3) (1, 0) := by
    obtain ⟨d, hd0, hdd⟩ := hder 0 ⟨by norm_num, le_rfl⟩ (show φ 0 < edge by
      rw [hφ0]; exact edge_pos)
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).neg.div_const 4).prodMk
        (((hasDerivAt_id (0 : ℝ)).div_const 12).const_add (1 / 3 : ℝ))) (by norm_num)
    have e := hdd.unique h1
    have e' : ((-1 / 4 : ℝ), (1 / 12 : ℝ)) = (-1 / 4 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        (1 / 12 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e', map_add, map_smul, map_smul, hfb, smul_zero, add_zero, smul_eq_mul] at e
    linarith
  refine ⟨?_, ?_⟩
  · refine ((hsm.continuous.tendsto _).eventually (eventually_lt_nhds ?_)).and
      ((show Continuous (depthMinor g N x right) by
        unfold depthMinor
        exact continuous_const.mul ((continuous_const.mul (hcont.clm_apply continuous_const)).sub
          (continuous_const.mul (hcont.clm_apply continuous_const)))).tendsto _ |>.eventually
            (eventually_gt_nhds ?_))
    · rw [weightProfile_rim hx rfl (by norm_num)]
      exact edge_pos
    · simp only [depthMinor, ← hf, hfb, mul_zero, sub_zero]
      rw [← mul_assoc]
      exact mul_pos (depthSlope_pos x right) hfa
  obtain ⟨K, t, ht, hlip⟩ := ((hsm.of_le (by simp)).contDiffAt
    (x := ((0 : ℝ), (1 / 3 : ℝ)))).exists_lipschitzOnWith
  refine ⟨K, ?_⟩
  have hproj : Tendsto (fun v : ℝ × ℝ => ((0 : ℝ), v.2)) (𝓝 (0, 1 / 3)) (𝓝 (0, 1 / 3)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  filter_upwards [ht, hproj.eventually ht, continuous_snd.continuousAt.eventually
    (Icc_mem_nhds (show (3 / 10 : ℝ) < 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) < 7 / 20 by norm_num))] with v hv hv' hb h0
  have h := hlip.dist_le_mul v hv _ hv'
  simp only [hf] at h ⊢
  rw [weightProfile_rim hx (v := ((0 : ℝ), v.2)) rfl hb, Real.dist_eq, sub_zero,
    show dist v ((0 : ℝ), v.2) = v.1 by simp [Prod.dist_eq, abs_of_nonneg h0, h0]] at h
  exact (le_abs_self _).trans h

end FurtherProofs.Orbifold

end
