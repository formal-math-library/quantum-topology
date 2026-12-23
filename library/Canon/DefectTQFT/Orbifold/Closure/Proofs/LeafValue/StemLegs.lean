/-
The stems under the old legs of an upright separated position.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.ViewedTwist
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CoreContraction

/-!
# The stems

The old leg of a tetrahedron of a layer continues under the roof along a leg of the core.  Since
the position is regular, the differential at the centre of the common face is that of the straight
side: there the third coordinate of the screen rises and the weight at the pole falls four times
as fast as the height.  So for a short stretch and a small distance of the threshold from five
sixths the threshold is constant until the leg is under one half, and up to there the leg is read
on the screen as it is above the face.

## Main definitions

* `FurtherProofs.Orbifold.screenCoord`: the screen of a point of the cylinder near a layer.
* `FurtherProofs.Orbifold.IsFlatRead`: a point read on the screen, over the flat part.

## Main results

* `FurtherProofs.Orbifold.eventually_stemLeg`: the stems.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir mid peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open DefectTQFT.TetraSystem (faceDiffeo)
open DefectTQFT.DualModel (openTetrahedron)
open Canon.HandlebodyProfile (edge edge_pos bump)
open Canon.StandardSurface (sign lift plane)
open TangleB (spaceEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-! ### The screen near a layer -/

/-- The picture of a screen is injective. -/
theorem injective_layerFrame (x : RegionIndex g) : Injective (layerFrame x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := layerFrame_orientation x
  simp only [det3, layerFrame_apply] at h
  simp only [layerFrame_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  set a := outward (regionAbove x) * (layerMiddle x - mid (g + 2)) / 2
  set b := layerAcross x
  set p := peak (g + 2) / 2
  set s := slitDir.im / 20
  have hdet : a * s + p * b ≠ 0 := fun e => by
    have h₀ : outward x.isLeft * (a * s + p * b) = 0 := by rw [e, mul_zero]
    ring_nf at h h₀
    linarith
  have hv₁ : v.1 * (a * s + p * b) = 0 := by linear_combination s * h₁ - b * h₂
  have hv₂ : v.2.1 * (a * s + p * b) = 0 := by linear_combination p * h₁ + a * h₂
  exact Prod.ext ((mul_eq_zero.1 hv₁).resolve_right hdet)
    (Prod.ext ((mul_eq_zero.1 hv₂).resolve_right hdet) (by simpa using h₃))

/-- The picture of a screen, as an equivalence. -/
def frameEquiv (x : RegionIndex g) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (LinearEquiv.ofInjectiveEndo (layerFrame x).toLinearMap
    (injective_layerFrame x)).toContinuousLinearEquiv

/-- **The screen of a point of the cylinder**, from the straight coordinates. -/
def screenCoord (N : ℕ) (x : RegionIndex g)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) : ℝ × ℝ × ℝ :=
  (frameEquiv x).symm (layerCoord g N z - layerBase x)

theorem layerCoord_eq (x : RegionIndex g)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    layerCoord g N z = layerBase x + layerFrame x (screenCoord N x z) := by
  rw [← show frameEquiv x (screenCoord N x z) = layerFrame x (screenCoord N x z) from rfl,
    screenCoord, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- The third coordinate gives the height. -/
theorem height_screenCoord (x : RegionIndex g)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) =
      7 / 8 - (screenCoord N x z).2.2 / 2 := by
  have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (layerCoord_eq (N := N) x z)
  simp only [layerCoord, Cell.toSpace, layerBase, layerFrame_apply, Prod.snd_add] at h
  linarith

/-- On a tetrahedron of the layer it is the screen. -/
theorem screenCoord_chart (hN : ∀ x q, δ x q = referenceTriangle g N x q) (x : RegionIndex g)
    (c : Bool) {p : ℝ × ℝ × ℝ} (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    screenCoord N x ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) =
      layerScreen (regionAbove x) p := by
  refine injective_layerFrame x (add_left_cancel (a := layerBase x) ?_)
  rw [← layerCoord_eq]
  exact layerCoord_chart_screen hδ hK hN (cell_layerTetrahedron hδ hK x c) hp

/-- The collapsed weights depend on the depth and the difference of the ends only. -/
theorem collapse_eq_of_screen (b : Bool) {p p' : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4))
    (hp' : DualModel.bary p' ∈ stdSimplex ℝ (Fin 4))
    (h₁ : (layerScreen b p).1 = (layerScreen b p').1)
    (h₂ : (layerScreen b p).2.1 = (layerScreen b p').2.1) :
    stdSimplex.map (poleIdx b).predAbove ⟨_, hp⟩ =
      stdSimplex.map (poleIdx b).predAbove ⟨_, hp'⟩ := by
  obtain ⟨a₀, a₁, a₂⟩ := collapse_layerScreen b hp
  obtain ⟨b₀, b₁, b₂⟩ := collapse_layerScreen b hp'
  refine stdSimplex.ext (funext fun e => ?_)
  rcases idx_cases b e with rfl | rfl | rfl
  · exact a₀.trans ((by rw [h₁] : _ = _).trans b₀.symm)
  · exact a₁.trans ((by rw [h₁, h₂] : _ = _).trans b₁.symm)
  · exact a₂.trans ((by rw [h₁, h₂] : _ = _).trans b₂.symm)

variable (hδ hK) in
/-- **A point over the flat part read on the screen of a layer**, near the centre of the face to
the roof. -/
structure IsFlatRead (x : RegionIndex g) (c : Bool)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) : Prop where
  depth : |(screenCoord N x z).1 - outward (regionAbove x) / 3| < 1 / 25
  across : |(screenCoord N x z).2.1| < 1 / 25
  time : |(screenCoord N x z).2.2 - 1 / 12| < 1 / 25
  foot : ∃ (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
    (layerScreen (regionAbove x) p).1 = (screenCoord N x z).1 ∧
    (layerScreen (regionAbove x) p).2.1 = (screenCoord N x z).2.1 ∧
    (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
      (BordismB.cylinderDiffeomorph (atomSurface g).surface
        ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)).2 ∧
    31 / 100 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩
      (poleIdx (regionAbove x)) ∧
    ∀ᶠ u in 𝓝 (referenceTriangle g N x
      (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge

/-- The centre of the face to the roof. -/
theorem oldLeg_one (x : RegionIndex g) :
    DualModel.bary (DualModel.leg (oldLeg x) 1) ∈ stdSimplex ℝ (Fin 4) ∧
      layerScreen (regionAbove x) (DualModel.leg (oldLeg x) 1) =
        (outward (regionAbove x) / 3, 0, 1 / 12) ∧
      faceDiffeo (oldLeg x) 0 = DualModel.leg (oldLeg x) 1 := by
  have e : faceDiffeo (oldLeg x) 0 = DualModel.leg (oldLeg x) 1 :=
    (TetraSystem.leg_one_eq (oldLeg x)).symm
  exact ⟨e ▸ (TetraSystem.faceDiffeo_mem_openStar _ (Metric.mem_ball_self (by norm_num)) le_rfl).1,
    (layerScreen_leg_end (regionAbove x)).2.1, e⟩

/-- **Near the centre of the face to the roof points are read on the screen.** -/
theorem eventually_isFlatRead (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (x : RegionIndex g) (c : Bool) :
    let z₁ := (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) (DualModel.leg (oldLeg x) 1)
    (∀ᶠ z in 𝓝 z₁, IsFlatRead hδ hK x c z) ∧
      ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (screenCoord N x) z₁ ∧
      screenCoord N x z₁ = (outward (regionAbove x) / 3, 0, 1 / 12) := by
  intro z₁
  set T := doubleCollar hδ hK
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  set b := regionAbove x with hb
  set t := layerTetrahedron hδ hK x c
  obtain ⟨hp₁, hs₁, -⟩ := oldLeg_one x
  have hQ₁ : screenCoord N x z₁ = (outward b / 3, 0, 1 / 12) :=
    (screenCoord_chart hN x c hp₁).trans hs₁
  have hh₁ : ((e z₁).1 : ℝ) = 5 / 6 := by
    rw [height_screenCoord (N := N) x, hQ₁]
    norm_num
  obtain ⟨-, hf₁⟩ := cylinderDiffeomorph_layerChart (T := T) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp₁
  have hσ : outward b * (outward b / 3) = 1 / 3 := by cases b <;> norm_num [outward]
  have hfl₁ := hflat x _ hp₁ (by rw [hs₁, hσ]; norm_num) (by rw [hs₁, hσ]; norm_num) fun i hi =>
    Or.inl (by
      obtain ⟨-, e₁, e₂⟩ := collapse_layerScreen b hp₁
      rcases (idx_cases b i).resolve_left hi with rfl | rfl
      · rw [e₁, hs₁, hσ]; norm_num
      · rw [e₂, hs₁, hσ]; norm_num)
  have hpos : 0 < planeProfile g (plane (g := g) (e z₁).2) := by
    rw [hf₁, plane_sheet (hfl₁.self_of_nhds ▸ edge_pos.le), hfl₁.self_of_nhds]
    exact edge_pos
  have hloc : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (layerCoord g N) z₁ :=
    isLocalDiffeomorphAt_layerCoord ⟨by rw [hh₁]; norm_num, by rw [hh₁]; norm_num⟩ hpos
  have hQs : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (screenCoord N x) z₁ :=
    ((frameEquiv x).symm.contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp z₁ hloc.contMDiffAt
  refine ⟨?_, hQs, hQ₁⟩
  have hQc : ContinuousAt (screenCoord N x) z₁ := hQs.continuousAt
  -- the point of the tetrahedron over the same foot
  let φ : (BordismB.cylinder (atomSurface g).surface).carrier → ℝ × ℝ × ℝ := fun z =>
    (layerScreen b).symm ((screenCoord N x z).1, (screenCoord N x z).2.1, 0)
  have hφc : ContinuousAt φ z₁ := (layerScreen b).symm.continuous.continuousAt.comp
    (hQc.fst.prodMk (hQc.snd.fst.prodMk continuousAt_const))
  have hφ₁ : φ z₁ ∈ openTetrahedron := by
    simp only [φ, hQ₁]
    intro i
    show 0 < DualModel.bary ((layerScreen b).symm.toLinearEquiv _) i
    cases b <;> fin_cases i <;> simp [layerScreen, DualModel.bary, outward] <;> norm_num
  have hopen : IsOpen openTetrahedron := by
    simp only [openTetrahedron, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp DualModel.continuous_bary)
  have hchart : ContinuousAt (fun z => (e ((T.chart t) (φ z))).2) z₁ :=
    e.continuous.continuousAt.snd.comp <| (((T.continuousOn_chart t).mono fun p hp =>
      TetraSystem.openTetrahedron_mem_stdSimplex hp).continuousAt
        (hopen.mem_nhds hφ₁)).comp hφc
  let z' : (BordismB.cylinder (atomSurface g).surface).carrier →
      (BordismB.cylinder (atomSurface g).surface).carrier := fun z =>
    cylinderLevel (atomSurface g).surface ((e z).1, (e (T.chart t (φ z))).2)
  have hφs : ∀ z, layerScreen b (φ z) = ((screenCoord N x z).1, (screenCoord N x z).2.1, 0) :=
    fun z => (layerScreen b).apply_symm_apply _
  have hz' : z' z₁ = z₁ := by
    have hps := TetraSystem.openTetrahedron_mem_stdSimplex hφ₁
    obtain ⟨-, hf⟩ := cylinderDiffeomorph_layerChart (T := T) hδ hK hN
      (cell_layerTetrahedron hδ hK x c) hps
    refine e.injective ((SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface)
      _).trans ?_)
    refine Prod.ext rfl (hf.trans (Eq.trans ?_ hf₁.symm))
    rw [collapse_eq_of_screen b hps hp₁ (by rw [hφs, hQ₁, hs₁]) (by rw [hφs, hQ₁, hs₁])]
  have hz'c : Tendsto z' (𝓝 z₁) (𝓝 z₁) := by
    have : ContinuousAt z' z₁ :=
      (cylinderLevel (atomSurface g).surface).continuous.continuousAt.comp
      (e.continuous.continuousAt.fst.prodMk hchart)
    simpa [hz'] using this.tendsto
  obtain ⟨U, hU, hinj⟩ := hloc.exists_injOn
  filter_upwards [hU, hz'c hU, hφc.preimage_mem_nhds (hopen.mem_nhds hφ₁),
    (hQc.fst.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (show |(screenCoord N x z₁).1 - outward b / 3| < 1 / 25 by rw [hQ₁]; norm_num),
    hQc.snd.fst.abs.eventually_lt continuousAt_const
      (show |(screenCoord N x z₁).2.1| < 1 / 25 by rw [hQ₁]; norm_num),
    (hQc.snd.snd.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (show |(screenCoord N x z₁).2.2 - 1 / 12| < 1 / 25 by rw [hQ₁]; norm_num)]
    with z hzU hz'U hp hD hP hW
  simp only [Pi.sub_apply] at hD hW
  have hps := TetraSystem.openTetrahedron_mem_stdSimplex (hp : φ z ∈ openTetrahedron)
  have heq : z' z = z := by
    refine hinj hz'U hzU ?_
    have h₁ := congrArg (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      ((layerCoord_eq (N := N) x (T.chart t (φ z))).trans
        (by rw [screenCoord_chart hN x c hps, hφs]))
    have h₂ := congrArg (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (layerCoord_eq (N := N) x z)
    simp only [layerCoord, Cell.toSpace, layerFrame_apply, Prod.fst_add, Prod.snd_add,
      Prod.mk.injEq] at h₁ h₂ ⊢
    simp only [z', SurfacePattern.cylinderDiffeomorph_level]
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm, rfl⟩
  have hσD : outward b * (screenCoord N x z).1 ∈ Icc (73 / 250 : ℝ) (187 / 500) := by
    obtain ⟨l, r⟩ := abs_lt.1 hD
    have ho : outward b = 1 ∨ outward b = -1 := by cases b <;> simp [outward]
    rcases ho with ho | ho <;> rw [ho] at l r ⊢ <;> constructor <;> linarith
  obtain ⟨e₀, e₁, e₂⟩ := collapse_layerScreen b hps
  obtain ⟨P₀, P₁⟩ := abs_lt.1 hP
  obtain ⟨D₀, D₁⟩ := hσD
  refine ⟨hD, hP, hW, φ z, hps, by rw [hφs], by rw [hφs],
    (congrArg (fun w => (e w).2) heq.symm).trans ?_, ?_, ?_⟩
  · show (e (z' z)).2 = _
    simp only [z']
    erw [SurfacePattern.cylinderDiffeomorph_level]
  · rw [e₀, hφs]
    linarith
  · refine hflat x _ hps (by rw [hφs]; linarith) (by rw [hφs]; linarith) fun i hi => Or.inl ?_
    rcases (idx_cases b i).resolve_left hi with rfl | rfl
    · rw [e₁, hφs]; linarith
    · rw [e₂, hφs]; linarith

/-! ### What is read there -/

theorem rimProfile_of_flat {z : ℂ}
    (h : planeProfile g ((discMap g N z).re, (discMap g N z).im) = edge) :
    rimProfile g N z = edge := by
  simp only [planeProfile, Canon.HandlebodyProfile.profile, sub_eq_self] at h
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Canon.HandlebodyProfile.bump_nonneg _).1 h none (Finset.mem_univ _)
  simp only [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply] at h₀
  rw [rimProfile, Complex.sq_norm, Complex.normSq_apply]
  simp [discRadius, sq] at h₀ ⊢
  exact h₀

variable {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ μ : ℝ} {cl : ℝ → ℝ}
  {P : LayerPosition A N Ks ε η r₀} {x : RegionIndex g} {c : Bool}
  {z : (BordismB.cylinder (atomSurface g).surface).carrier}

namespace IsFlatRead

variable (hN : ∀ x q, δ x q = referenceTriangle g N x q) (h : IsFlatRead hδ hK x c z)
  (S : LayerSeparation P d w₁ w₂ σ)
include h

/-- The depth outwards is between a quarter and three eighths. -/
theorem depth_mem : outward (regionAbove x) * (screenCoord N x z).1 ∈
    Ioo (7 / 25 : ℝ) (3 / 8) := by
  obtain ⟨l, r⟩ := abs_lt.1 h.depth
  revert l r
  cases regionAbove x <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
    intro l r <;> constructor <;> linarith

include hN

/-- The weights at the poles. -/
theorem cornerWeight_eq (b : Bool) :
    (doublePattern hδ hK).cornerWeight (doublePole g δ b)
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
      if b = regionAbove x then (1 - outward (regionAbove x) * (screenCoord N x z).1) / 2
      else 0 := by
  obtain ⟨p, hp, hD, -, hfoot, -, -⟩ := h.foot
  rw [hfoot, (cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp).2, ← hN, ← doublePattern_tri hδ hK,
    doublePattern_cornerWeight]
  split_ifs with hb
  · rw [hb, (collapse_layerScreen _ hp).1, hD]
  · rfl

/-- **The threshold is constant** where the weight at the pole is near a third. -/
theorem threshold_eq (hw : 1 / 2 ≤ w₁)
    (hd : outward (regionAbove x) * (screenCoord N x z).1 ≤ 1 / 3 + 10 * d) :
    S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = 5 / 6 - d := by
  refine S.threshold_eq _ (regionAbove x) ?_
  rw [h.cornerWeight_eq hN, if_pos rfl]
  constructor <;> linarith [h.depth_mem.1]

/-- It is never lower. -/
theorem le_threshold (hw : 1 / 2 ≤ w₁) :
    5 / 6 - d ≤ S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 := by
  refine S.threshold_ge _ fun b => ?_
  rw [h.cornerWeight_eq hN]
  split_ifs <;> linarith [h.depth_mem.1]

/-- Below the threshold the moved height is under one half. -/
theorem moved_lt_half (hw : 1 / 2 ≤ w₁) (hh : 1 / 12 + 2 * d < (screenCoord N x z).2.2) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) < 1 / 2 := by
  obtain ⟨-, hd, hθ, -⟩ := S.height_smooth
    (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  rw [S.move_height]
  exact lt_of_lt_of_eq (strictMono_of_deriv_pos hd (by
    linarith [h.le_threshold hN S hw, height_screenCoord (N := N) x z])) hθ

/-- Over the threshold it is over one half. -/
theorem half_lt_moved (hw : 1 / 2 ≤ w₁)
    (hd : outward (regionAbove x) * (screenCoord N x z).1 ≤ 1 / 3 + 10 * d)
    (hh : (screenCoord N x z).2.2 < 1 / 12 + 2 * d) :
    1 / 2 < ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) := by
  obtain ⟨-, hm, hθ, -⟩ := S.height_smooth
    (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  rw [S.move_height]
  exact lt_of_eq_of_lt hθ.symm (strictMono_of_deriv_pos hm (by
    linarith [h.threshold_eq hN S hw hd, height_screenCoord (N := N) x z]))

omit hN in
/-- The moved height is under one. -/
theorem moved_lt_one :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) < 1 := by
  obtain ⟨-, hm, -, -, h1⟩ := S.height_smooth
    (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  rw [S.move_height]
  exact lt_of_lt_of_eq (strictMono_of_deriv_pos hm (by
    linarith [(abs_lt.1 h.time).1, height_screenCoord (N := N) x z])) h1

variable {R : ℝ → ℝ × ℝ → ℝ × ℝ}
  (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
    ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
  (hc : IsBandLevel g μ cl)

include hR in
/-- **In the ray frame it is on the screen**, at the time of its moved height. -/
theorem frameRead_move :
    frameRead N (R 1) hc (S.move z) = screenPoint x (fun _ => 1 / 2 + sign c *
      √(edge - cl (BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1) /
        (2 * √edge)) (screenCoord N x z) := by
  obtain ⟨p, hp, hD, hP, hfoot, -, hflat⟩ := h.foot
  rw [← fanBox_bandMap hc R zero_lt_one, fanBox_rayPath_chart hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hc hp ((S.move_foot z).trans hfoot)
    (f := fun _ => ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ)) rfl
    hflat zero_lt_one hR (by rw [hD]; linarith [h.depth_mem.1])
    (by rw [hD]; linarith [h.depth_mem.2])]
  simp [screenPoint, layerTime, hD, hP]

include hR in
/-- Over the constant threshold the time is that of the third coordinate. -/
theorem frameRead_layerTime (hw : 1 / 2 ≤ w₁)
    (hd : outward (regionAbove x) * (screenCoord N x z).1 ≤ 1 / 3 + 10 * d) :
    frameRead N (R 1) hc (S.move z) =
      screenPoint x (layerTime (S.height (5 / 6 - d)) cl c) (screenCoord N x z) := by
  rw [h.frameRead_move hN S hR hc, S.move_height, h.threshold_eq hN S hw hd,
    height_screenCoord (N := N) x z]
  rfl

include hR in
/-- It lies over the straight point with the level of its height for its excess. -/
theorem hasExcess_frameRead :
    HasExcess (R 1) g N (frameRead N (R 1) hc (S.move z))
      (· = cl (BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1) := by
  have hT := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (h.frameRead_move hN S hR hc)
  obtain ⟨p, hp, -, -, hfoot, hpole, hflat⟩ := h.foot
  set q := stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩
  obtain ⟨-, e₂⟩ := cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp
  set H : ℝ := ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ)
  have hmem : H ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
  have hz : (bandMap hc (S.move z)).1 = ((referenceTriangle g N x q).1,
      (referenceTriangle g N x q).2, sign c * √(edge - cl H)) := by
    show bandPoint g (_, cl _) = _
    rw [S.move_foot, hfoot, e₂]
    exact bandPoint_lift c hflat (hc.mem_Ico hmem)
  have hrim : rimProfile g N (referencePoint g x q) = edge := by
    refine rimProfile_of_flat ?_
    have e := hflat.self_of_nhds
    rwa [referenceTriangle, unfold_eq_of_high (regionUpper x) (referencePoint_mem x q)
      (le_abs_im_referencePoint x q hpole)] at e
  refine ⟨referencePoint g x q, inside_of_rimProfile_pos (referencePoint_mem x q)
    (hrim ▸ edge_pos), ?_, ?_⟩
  · show ((R 1 (pagePlace (g + 2) (referenceChart g N (bandMap hc (S.move z)).1))).1,
      (R 1 (pagePlace (g + 2) (referenceChart g N (bandMap hc (S.move z)).1))).2) = _
    rw [hz, referenceChart_triangle, regionPoint_reference]
  · simp only [screenPoint] at hT
    rw [hrim, hT, add_sub_cancel_left, ← mul_div_assoc, mul_comm (2 * √edge),
      mul_div_assoc, div_self (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 edge_pos).ne'), mul_one,
      mul_pow, Real.sq_sqrt (sub_nonneg.2 (hc.lt_edge hmem).le)]
    cases c <;> simp [sign]

end IsFlatRead

/-! ### Across the face -/

/-- **The straight side of the sewn chart at the face to the roof, on the screen.** -/
theorem layerScreen_faceDiffeo_old (x : RegionIndex g) (a s : ℝ) :
    layerScreen (regionAbove x) (faceDiffeo (oldLeg x) (a, 0, -s)) =
      (outward (regionAbove x) / 3, 0, 1 / 12) + a • (2, -1, -outward (regionAbove x)) +
        s • (outward (regionAbove x) / 3, 0, 1 / 12) := by
  rw [TetraSystem.faceDiffeo_apply, oldLeg, TetraSystem.inward, DualModel.leg_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
  cases regionAbove x <;>
    simp [oldPosition, poleIdx, Fin.succAbove, DualModel.vertex, layerScreen_apply, outward] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The screen of the sewn chart along the face to the roof. -/
def sewScreen (P : LayerPosition A N Ks ε η r₀) (x : RegionIndex g) (c : Bool)
    (b : Fin (doubleCollar hδ hK).card × Fin 4) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  screenCoord N x (P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, oldLeg x) b w))

/-- **The differential at the face is that of the straight side.** -/
theorem sewScreen_spec (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hm : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b) :
    ContDiffAt ℝ ∞ (sewScreen P x c b) 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), IsFlatRead hδ hK x c
        (P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, oldLeg x) b w))) ∧
      sewScreen P x c b 0 = (outward (regionAbove x) / 3, 0, 1 / 12) ∧
      fderiv ℝ (sewScreen P x c b) 0 (0, 0, 1) = (outward (regionAbove x) / 3, 0, 1 / 12) ∧
      fderiv ℝ (sewScreen P x c b) 0 (1, 0, 0) = (2, -1, -outward (regionAbove x)) := by
  let T := doubleCollar hδ hK
  let t := layerTetrahedron hδ hK x c
  let j := oldLeg x
  let a : Fin T.card × Fin 4 := (t, j)
  obtain ⟨hp₁, hs₁, hj₁⟩ := oldLeg_one x
  obtain ⟨hread, hQs, hQ₁⟩ := eventually_isFlatRead (hδ := hδ) (hK := hK) hN hflat x c
  let z₁ := T.chart t (DualModel.leg j 1)
  let ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1, w.2.1, -w.2.2)
  have hρ : ContDiff ℝ ∞ ρ := by fun_prop
  set H : Set (ℝ × ℝ × ℝ) := {w | w.2.2 < 0}
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have : (𝓝[H] (0 : ℝ × ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [show H = univ ×ˢ (univ ×ˢ Iio 0) by ext w; simp [H]]
    simp [closure_prod_eq]
  have hball : Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∈ 𝓝[H] 0 :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  have hzc : Tendsto (fun w => T.chart t (faceDiffeo j (ρ w))) (𝓝[H] 0) (𝓝 z₁) := by
    have h0 : (0 : ℝ × ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ {w | 0 ≤ w.2.2} :=
      ⟨Metric.mem_ball_self (by norm_num), show (0 : ℝ) ≤ (0 : ℝ) from le_rfl⟩
    have hto : Tendsto ρ (𝓝[H] 0) (𝓝[Metric.ball 0 (1 / 12) ∩ {w | 0 ≤ w.2.2}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [ρ, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using
          (hρ.continuous.tendsto (0 : ℝ × ℝ × ℝ)).mono_left (nhdsWithin_le_nhds (s := H))
      · filter_upwards [hball, self_mem_nhdsWithin] with w hw hwH
        exact ⟨TetraSystem.reflect_mem_ball hw,
          show 0 ≤ -w.2.2 from neg_nonneg.2 (show w.2.2 ≤ 0 from le_of_lt hwH)⟩
    have := ((T.continuousOn_faceMap a) 0 h0).tendsto.comp hto
    rwa [show T.faceMap a 0 = z₁ from congrArg (T.chart t) hj₁] at this
  have hnorm : (89 / 200 : ℝ) < ‖spaceEquiv (DualModel.leg j 1)‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    generalize j = i
    rw [norm_spaceEquiv_sq, DualModel.leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.sum_univ_four]
    fin_cases i <;> simp [DualModel.vertex] <;> norm_num
  have hfar : ∀ᶠ w in 𝓝[H] (0 : ℝ × ℝ × ℝ), 89 / 200 < ‖spaceEquiv (faceDiffeo j (ρ w))‖ :=
    mem_nhdsWithin_of_mem_nhds <| ((spaceEquiv.continuous.comp ((faceDiffeo j).continuous.comp
      hρ.continuous)).norm.tendsto 0).eventually (eventually_gt_nhds (by
      simpa [ρ, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, j, hj₁] using hnorm))
  have hstraight : ∀ᶠ w in 𝓝[H] (0 : ℝ × ℝ × ℝ),
      P.straight (T.chart t (faceDiffeo j (ρ w))) = T.chart t (faceDiffeo j (ρ w)) :=
    hzc.eventually ((P.straight_coreLeg a
      (Or.inr (mate_oldLeg_freshLeg (hδ := hδ) (hK := hK) x c).1)
      1 (right_mem_Icc.2 zero_le_one)).mono fun _ h => h)
  -- on the straight side the map is the chart
  have heq : ∀ᶠ w in 𝓝[H] (0 : ℝ × ℝ × ℝ), P.map (T.sew a b w) = T.chart t (faceDiffeo j (ρ w)) ∧
      sewScreen P x c b w = layerScreen (regionAbove x) (faceDiffeo j (ρ w)) := by
    filter_upwards [hball, self_mem_nhdsWithin, hfar, hstraight] with w hw hwH hf hs
    have hp : faceDiffeo j (ρ w) ∈ openTetrahedron :=
      TetraSystem.faceDiffeo_mem_openTetrahedron j (TetraSystem.reflect_mem_ball hw)
        (neg_pos.2 hwH)
    have hout : T.chart t (faceDiffeo j (ρ w)) ∉ roofPart hδ hK := by
      intro h
      rw [roofPart, ← cellPart_isCollarCore hδ hK] at h
      exact layerTetrahedron_notCore hδ hK x c (mem_of_chart_mem_cellPart _ hp h)
    have e : P.map (T.sew a b w) = T.chart t (faceDiffeo j (ρ w)) := by
      rw [T.sew_of_le a b (le_of_lt hwH)]
      refine ((P.inner_off _ hout).1).trans ?_
      rw [P.inner_chart x c _ (TetraSystem.openTetrahedron_mem_stdSimplex hp),
        (P.isTwist x).fixed _ hf.le]
      exact hs
    exact ⟨e, (congrArg (screenCoord N x) e).trans
      (screenCoord_chart hN x c (TetraSystem.openTetrahedron_mem_stdSimplex hp))⟩
  have hsew := (P.regular.sew_regular a b hm).contMDiffAt
  rw [show ((T.map P.map P.map_boundary).sew a b) = P.map ∘ T.sew a b from
    funext fun w => TetraSystem.sew_map _ _ _ _ _ w] at hsew
  have hz₁ : (P.map ∘ T.sew a b) 0 = z₁ :=
    tendsto_nhds_unique ((hsew.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (hzc.congr' (heq.mono fun w h => h.1.symm))
  have hF : ContDiffAt ℝ ∞ (sewScreen P x c b) 0 :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (f := P.map ∘ T.sew a b) hQs hsew hz₁)
  refine ⟨hF, (hz₁ ▸ hsew.continuousAt.tendsto).eventually hread,
    (congrArg (screenCoord N x) hz₁).trans hQ₁, ?_⟩
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun w => layerScreen (regionAbove x) (faceDiffeo j (ρ w))
  have hG : ContDiff ℝ ∞ G :=
    (layerScreen _).contDiff.comp ((faceDiffeo j).contMDiff.contDiff.comp hρ)
  have key : fderiv ℝ (sewScreen P x c b) 0 = fderiv ℝ G 0 := by
    refine tendsto_nhds_unique
      ((hF.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := H)))
      (((hG.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [eventually_eventually_nhdsWithin.2 heq, self_mem_nhdsWithin] with w hw hwH
    rw [nhdsWithin_eq_nhds.2 (hHo.mem_nhds hwH)] at hw
    exact (Filter.EventuallyEq.fderiv_eq (hw.mono fun _ h => h.2)).symm
  have line : ∀ v L, (∀ s : ℝ, G (s • v) = (outward (regionAbove x) / 3, 0, 1 / 12) + s • L) →
      fderiv ℝ G 0 v = L := fun v L h => by
    have h₁ := (hG.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    have h₂ : HasDerivAt (fun s : ℝ => G (s • v)) L 0 := by
      simp only [h]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const L).const_add
        ((outward (regionAbove x) / 3, 0, 1 / 12) : ℝ × ℝ × ℝ)
    simpa using h₁.unique h₂
  rw [key]
  constructor <;> refine line _ _ fun s => ?_
  · simpa [G, ρ] using layerScreen_faceDiffeo_old x 0 s
  · simpa [G, ρ] using layerScreen_faceDiffeo_old x s 0

/-! ### The stems -/

/-- The place on the axis of the sewn chart of a time along a leg followed across its face. -/
def axisPoint (u : ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, 17 / 20 * (u - 1))

theorem axisPoint_one : axisPoint 1 = 0 := by
  simp [axisPoint, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]

theorem hasDerivAt_axisPoint (u : ℝ) : HasDerivAt axisPoint (0, 0, 17 / 20) u := by
  have h : HasDerivAt (fun u : ℝ => 17 / 20 * (u - 1)) (17 / 20) u := by
    simpa using ((hasDerivAt_id u).sub_const 1).const_mul (17 / 20 : ℝ)
  exact (hasDerivAt_const u (0 : ℝ)).prodMk ((hasDerivAt_const u (0 : ℝ)).prodMk h)

/-- What holds of a stem at times near that of its face. -/
theorem eventually_stretch (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hm : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ u in 𝓝 (1 : ℝ),
      let F := sewScreen P x c b
      let q := F (axisPoint u)
      let v := fderiv ℝ F (axisPoint u) (0, 0, 17 / 20)
      let w := fderiv ℝ F (axisPoint u) (1, 0, 0)
      let a := outward (regionAbove x) * (q.2.1 / (1 + outward (regionAbove x) * q.1))
      (∀ᶠ z in 𝓝 (axisPoint u), DifferentiableAt ℝ F z ∧ IsFlatRead hδ hK x c
        (P.map ((doubleCollar hδ hK).sew (layerTetrahedron hδ hK x c, oldLeg x) b z))) ∧
      |v.1| < 9 / 2 * v.2.2 ∧ IsSeen (shear a v) (shear a w) ∧
      layerSide (layerOf x) * (1 / 2 - (screenPoint x id q).1) ∈ Ioo (1 / 32 : ℝ) (1 / 10) ∧
      |(screenPoint x id q).2.1 - (screenPoint x id (F 0)).2.1| < ρ := by
  obtain ⟨hF, hread, h₀, hv, hw⟩ := sewScreen_spec (P := P) hN hflat hm
  set F := sewScreen P x c b
  set σ := outward (regionAbove x) with hσ
  have hax : Tendsto axisPoint (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa [axisPoint_one] using (hasDerivAt_axisPoint 1).continuousAt.tendsto
  have hq : ContinuousAt (fun u => F (axisPoint u)) 1 :=
    ContinuousAt.comp_of_eq (g := F) hF.continuousAt (hasDerivAt_axisPoint 1).continuousAt
      axisPoint_one
  have hd : ∀ y, ContinuousAt (fun u => fderiv ℝ F (axisPoint u) y) 1 := fun y =>
    ((ContinuousAt.comp_of_eq (hF.fderiv_right (m := 0) (by simp)).continuousAt
      (hasDerivAt_axisPoint 1).continuousAt axisPoint_one).clm_apply continuousAt_const)
  have hσ2 : σ * σ = 1 := by rw [hσ]; cases regionAbove x <;> simp [outward]
  have hv' : fderiv ℝ F 0 (0, 0, 17 / 20) = (17 / 20 : ℝ) • (σ / 3, (0 : ℝ), (1 / 12 : ℝ)) := by
    rw [← hv, ← map_smul]
    simp
  have hnhds := hax.eventually
    ((((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun z hz => hz.differentiableAt one_ne_zero).and hread).eventually_nhds
  have hden : (1 : ℝ) + σ * (σ / 3) ≠ 0 := by rw [← mul_div_assoc, hσ2]; norm_num
  refine hnhds.and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
  · refine (hd _).fst.abs.eventually_lt (continuousAt_const.mul (hd _).snd.snd) ?_
    simp only [axisPoint_one, hv', Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simp only [abs_mul, abs_div, show |σ| = 1 from DualModel.abs_outward _]
    norm_num
  · have ha : ContinuousAt (fun u => σ * ((F (axisPoint u)).2.1 / (1 + σ * (F (axisPoint u)).1)))
        1 := by
      refine continuousAt_const.mul (hq.snd.fst.div
        (continuousAt_const.add (continuousAt_const.mul hq.fst)) ?_)
      rw [axisPoint_one, h₀]
      exact hden
    have hsh : ∀ y, ContinuousAt (fun u => shear
        (σ * ((F (axisPoint u)).2.1 / (1 + σ * (F (axisPoint u)).1)))
        (fderiv ℝ F (axisPoint u) y)) 1 := fun y => by
      simp only [shear_apply]
      exact (hd y).fst.prodMk (((hd y).snd.fst.sub (ha.mul (hd y).fst)).prodMk (hd y).snd.snd)
    refine ((hsh _).prodMk (hsh _)).eventually (isOpen_setOf_isSeen.eventually_mem ?_)
    simp only [axisPoint_one, h₀, hv', hw, mem_ofPred_eq, shear_apply]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · norm_num [Prod.ext_iff] at e
    · norm_num at e
  · refine (continuousAt_const.mul (continuousAt_const.sub
      (((continuousAt_const.add (hq.fst.div_const 16)).sub
        (continuousAt_const.mul hq.snd.fst))))).eventually (Ioo_mem_nhds ?_ ?_) <;>
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, axisPoint_one, h₀, layerOf, σ] <;>
      cases regionAbove x <;> norm_num [layerSide, outward]
  · have hr : ContinuousAt (fun u => (F (axisPoint u)).2.1 / (1 + σ * (F (axisPoint u)).1)) 1 :=
      hq.snd.fst.div (continuousAt_const.add (continuousAt_const.mul hq.fst))
        (by rw [axisPoint_one, h₀]; exact hden)
    have hT : ContinuousAt (fun u => fanHeight (g + 2)
        (layerTilted x ((F (axisPoint u)).2.1 / (1 + σ * (F (axisPoint u)).1)))) 1 := by
      simp only [fanHeight]
      exact (continuousAt_const.mul (continuousAt_const.mul
        ((ContinuousAt.comp_of_eq (g := layerTilted x) (contDiffAt_layerTilted x
          (r := 0) (by simp)).continuousAt hr (by simp [axisPoint_one, h₀])).sub
          continuousAt_const))).add continuousAt_const
    refine (hT.sub continuousAt_const).abs.eventually_lt continuousAt_const ?_
    simpa [screenPoint, axisPoint_one, ← hσ] using hρ

/-- **The stems**: beyond the old leg of a layer the leg of the core is under one half from a time
within `σ` of that of the face on; up to then it falls, at the level of its height, beside the
place of the face, at the depth of its layer and framed to the viewer. -/
theorem eventually_stemLeg (g : ℕ) :
    ∀ᶠ N in atTop, ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
      {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
      (∀ x q, δ x q = referenceTriangle g N x q) →
    ∀ {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀),
    ∀ {ρ : ℝ}, 0 < ρ →
    ∀ w₁ w₂ : ℝ, 1 / 2 ≤ w₁ → w₁ < w₂ → w₂ ≤ 2 / 3 →
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (S : LayerSeparation P d w₁ w₂ σ)
        {R : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain R →
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool) b,
        (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b →
        let a := (layerTetrahedron hδ hK x c, oldLeg x)
        σ < 1 / 10 ∧ 1 / 2 < S.legHeight a 1 ∧
        ∃ u₁ ∈ Ioc (1 : ℝ) (1 + σ),
          (∀ u ∈ Icc u₁ 2, S.legHeight a u < 1 / 2) ∧
          ∀ u ∈ Icc 1 u₁,
            S.legHeight a u < 1 ∧
            (S.legView (R 1) hc a u).2.2 =
              1 / 2 + sign c * √(edge - cl (S.legHeight a u)) / (2 * √edge) ∧
            outward c * (deriv (S.legView (R 1) hc a) u).2.2 < 0 ∧
            HasExcess (R 1) g N (S.legView (R 1) hc a u) (· = cl (S.legHeight a u)) ∧
            |(S.legView (R 1) hc a u).2.1 - (S.legView (R 1) hc a 1).2.1| < ρ ∧
            layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a u).1) ∈
              Icc (1 / 32 : ℝ) (1 / 10) ∧
            IsToViewer (deriv (S.legView (R 1) hc a) u) (S.sewFraming (R 1) hc a b u) := by
  filter_upwards [eventually_flat_foot g (show (0 : ℝ) < 1 / 5 by norm_num)] with N hflat
  intro δ hδ hK hN A Ks ε η r₀ P ρ hρ w₁ w₂ hw₁ hw hw₂
  set T := doubleCollar hδ hK
  -- the stretch about the faces
  have hall := eventually_all.2 fun x : RegionIndex g => eventually_all.2 fun c : Bool =>
    eventually_all.2 fun b : Fin T.card × Fin 4 => eventually_imp_distrib_left.2 fun hm :
      T.mate (layerTetrahedron hδ hK x c, oldLeg x) = some b =>
    eventually_stretch (P := P) hN hflat hm hρ
  obtain ⟨r, hr, hstretch⟩ := Metric.eventually_nhds_iff.1 hall
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)]
    with σ hσr hσ
  have hgood : ∀ u ∈ Icc (1 : ℝ) (1 + σ), dist u 1 < r := fun u hu => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2, hσr.2]
  -- along the axis
  have hscreen : ∀ x c b, T.mate (layerTetrahedron hδ hK x c, oldLeg x) = some b →
      let W := fun u => (sewScreen P x c b (axisPoint u)).2.2
      W 1 = 1 / 12 ∧ (sewScreen P x c b (axisPoint 1)).1 = outward (regionAbove x) / 3 ∧
      (∀ u ∈ Icc (1 : ℝ) (1 + σ), HasDerivAt (fun u => sewScreen P x c b (axisPoint u))
        (fderiv ℝ (sewScreen P x c b) (axisPoint u) (0, 0, 17 / 20)) u) ∧
      StrictMonoOn W (Icc 1 (1 + σ)) := fun x c b hm => by
    obtain ⟨-, -, h₀, -⟩ := sewScreen_spec (P := P) hN hflat hm
    have hder : ∀ u ∈ Icc (1 : ℝ) (1 + σ), HasDerivAt (fun u => sewScreen P x c b (axisPoint u))
        (fderiv ℝ (sewScreen P x c b) (axisPoint u) (0, 0, 17 / 20)) u := fun u hu =>
      (((hstretch (hgood u hu)) x c b hm).1.self_of_nhds.1.hasFDerivAt).comp_hasDerivAt u
        (hasDerivAt_axisPoint u)
    refine ⟨by simp only [axisPoint_one, h₀], by rw [axisPoint_one, h₀], hder,
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u hu => (hder u hu).continuousAt.snd.snd.continuousWithinAt) fun u hu => ?_⟩
    have hu' := interior_subset hu
    rw [(GaussLinking.hasDerivAt_c3 (hder u hu')).deriv]
    linarith [((hstretch (hgood u hu')) x c b hm).2.1, abs_nonneg
      (fderiv ℝ (sewScreen P x c b) (axisPoint u) (0, 0, 17 / 20)).1]
  -- the threshold
  have hend : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x c b,
      T.mate (layerTetrahedron hδ hK x c, oldLeg x) = some b →
      1 / 12 + 11 / 5 * d < (sewScreen P x c b (axisPoint (1 + σ))).2.2 :=
    eventually_all.2 fun x => eventually_all.2 fun c => eventually_all.2 fun b =>
      eventually_imp_distrib_left.2 fun hm => by
    obtain ⟨h₁, -, -, hmono⟩ := hscreen x c b hm
    have h := hmono ⟨le_rfl, by linarith [hσ.1]⟩ ⟨by linarith [hσ.1], le_rfl⟩
      (show (1 : ℝ) < 1 + σ by linarith [hσ.1])
    rw [h₁] at h
    exact nhdsWithin_le_nhds ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      |>.tendsto).eventually (eventually_lt_nhds (by simpa using h)))
  filter_upwards [hend, self_mem_nhdsWithin] with d hend hd
  intro S R hR hRray μ cl hc x c b hm a
  replace hd : 0 < d := hd
  obtain ⟨h₁, hD₁, hder, hmono⟩ := hscreen x c b hm
  obtain ⟨-, hread₀, h₀, -⟩ := sewScreen_spec (P := P) hN hflat hm
  set F := sewScreen P x c b with hF
  set W := fun u => (F (axisPoint u)).2.2 with hW
  set D := fun u => (F (axisPoint u)).1 with hD
  obtain ⟨u₁, hu₁, hWu₁⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 1 + σ by linarith [hσ.1])
    (fun u hu => (hder u hu).continuousAt.snd.snd.continuousWithinAt)
    (show 1 / 12 + 11 / 5 * d ∈ Icc (W 1) (W (1 + σ)) from
      ⟨by rw [h₁]; linarith, (hend x c b hm).le⟩)
  have hplace : ∀ u ∈ Icc (1 : ℝ) (1 + σ), P.legPlace a u = P.map (T.sew a b (axisPoint u)) :=
    fun u hu => P.legPlace_eq_sew hm (by linarith [hu.1]) (by linarith [hu.2, hσ.2])
  have hflatRead : ∀ u ∈ Icc (1 : ℝ) (1 + σ), IsFlatRead hδ hK x c (P.legPlace a u) ∧
      screenCoord N x (P.legPlace a u) = F (axisPoint u) := fun u hu => by
    rw [hplace u hu]
    exact ⟨((hstretch (hgood u hu)) x c b hm).1.self_of_nhds.2, rfl⟩
  -- the weight follows the height
  have hbound : ∀ u ∈ Icc (1 : ℝ) u₁,
      outward (regionAbove x) * D u < 1 / 3 + 10 * d := fun u hu => by
    have hsub : Icc (1 : ℝ) u ⊆ Icc 1 (1 + σ) := Icc_subset_Icc_right (hu.2.trans hu₁.2)
    have key : ∀ s : ℝ, |s| = 1 → D u * s - D 1 * s ≤ 9 / 2 * W u - 9 / 2 * W 1 := fun s hs => by
      have hm' : MonotoneOn (fun u => 9 / 2 * W u - D u * s) (Icc 1 u) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun v hv => ((continuousAt_const.mul (hder v (hsub hv)).continuousAt.snd.snd).sub
            ((hder v (hsub hv)).continuousAt.fst.mul continuousAt_const)).continuousWithinAt)
          (fun v hv => (((GaussLinking.hasDerivAt_c3 (hder v (hsub (interior_subset hv)))).const_mul
            (9 / 2)).sub ((hasFDerivAt_fst.comp_hasDerivAt v
              (hder v (hsub (interior_subset hv)))).mul_const s)).hasDerivWithinAt) fun v hv => ?_
        have h := ((hstretch (hgood v (hsub (interior_subset hv)))) x c b hm).2.1
        have := (le_abs_self _).trans_eq (abs_mul
          (fderiv ℝ F (axisPoint v) (0, 0, 17 / 20)).1 s)
        rw [hs, mul_one] at this
        change 0 ≤ 9 / 2 * (fderiv ℝ F (axisPoint v) (0, 0, 17 / 20)).2.2 -
          (fderiv ℝ F (axisPoint v) (0, 0, 17 / 20)).1 * s
        linarith
      linarith [hm' ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1]
    have h := key (outward (regionAbove x)) (DualModel.abs_outward _)
    have hW₁ : W u ≤ W u₁ := hmono.monotoneOn ⟨hu.1, hu.2.trans hu₁.2⟩ hu₁ hu.2
    rw [show D 1 * outward (regionAbove x) = 1 / 3 by
      show (F (axisPoint 1)).1 * _ = _
      rw [hD₁]; cases regionAbove x <;> norm_num [outward]] at h
    rw [h₁] at h
    linarith
  have hheight : ∀ u ∈ Icc (1 : ℝ) u₁, S.legHeight a u =
      S.height (5 / 6 - d) (7 / 8 - W u / 2) := fun u hu => by
    obtain ⟨hfr, e⟩ := hflatRead u ⟨hu.1, hu.2.trans hu₁.2⟩
    rw [LayerSeparation.legHeight, S.move_height, hfr.threshold_eq hN S hw₁
      (by rw [e]; exact (hbound u hu).le), height_screenCoord (N := N) x, e]
  have hu₁' : 1 < u₁ := hu₁.1.lt_of_ne fun e => by
    rw [← e] at hWu₁
    linarith
  refine ⟨hσ.2, ?_, u₁, ⟨hu₁', hu₁.2⟩, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨hfr, e⟩ := hflatRead 1 ⟨le_rfl, by linarith [hσ.1]⟩
    exact hfr.half_lt_moved hN S hw₁ (by rw [e]; exact (hbound 1 ⟨le_rfl, hu₁.1⟩).le)
      (by rw [e]; change W 1 < _; linarith)
  · rcases le_or_gt u (1 + σ) with hu' | hu'
    · obtain ⟨hfr, e⟩ := hflatRead u ⟨hu₁.1.trans hu.1, hu'⟩
      refine hfr.moved_lt_half hN S hw₁ ?_
      rw [e]
      have := hmono.monotoneOn hu₁ ⟨hu₁.1.trans hu.1, hu'⟩ hu.1
      change _ < W u
      linarith
    · obtain ⟨b', hb', hcore⟩ := (mate_oldLeg_freshLeg (hδ := hδ) (hK := hK) x c).1
      obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hm)
      have := S.core_leg_below b' hcore (2 - u) ⟨by linarith [hu.2], by linarith [hσ.1]⟩
        fun _ _ _ => by linarith
      show ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        (S.move (P.legPlace a u))).1 : ℝ) < 1 / 2
      rwa [LayerPosition.legPlace, if_neg (by linarith [hσ.1]), hm, Option.elim]
  -- a time of the stretch
  have hu' : u ∈ Icc (1 : ℝ) (1 + σ) := ⟨hu.1, hu.2.trans hu₁.2⟩
  obtain ⟨hnhds, hspeed, hseen, hdepth, hacross⟩ := (hstretch (hgood u hu')) x c b hm
  obtain ⟨hfr, eq⟩ := hflatRead u hu'
  set q := F (axisPoint u) with hq
  set f := S.height (5 / 6 - d) with hf
  set τ := layerTime f cl c with hτ
  have hsd : outward (regionAbove x) * q.1 ≤ 1 / 3 + 10 * d := (hbound u hu).le
  have hview : S.legView (R 1) hc a u = screenPoint x τ q := by
    rw [LayerSeparation.legView, hfr.frameRead_layerTime hN S hRray hc hw₁ (by rwa [eq]), eq]
  obtain ⟨hfs, hfd⟩ : ContDiff ℝ ∞ f ∧ ∀ h, 0 < deriv f h := by
    have h := S.height_smooth
      (BordismB.cylinderDiffeomorph (atomSurface g).surface (P.legPlace a u)).2
    rw [hfr.threshold_eq hN S hw₁ (by rwa [eq])] at h
    exact ⟨h.1, h.2.1⟩
  have hH : S.legHeight a u = f (7 / 8 - q.2.2 / 2) := hheight u hu
  have hHm : f (7 / 8 - q.2.2 / 2) ∈ Icc (0 : ℝ) 1 := hH ▸ Subtype.coe_prop _
  obtain ⟨dτ, hdτ, hdneg⟩ := exists_hasDerivAt_layerTime hc c
    (hfs.differentiable (by simp) _).hasDerivAt (hfd _) hHm
  have hdτ0 : dτ ≠ 0 := fun e => by simp [e] at hdneg
  set v := fderiv ℝ F (axisPoint u) (0, 0, 17 / 20)
  set w := fderiv ℝ F (axisPoint u) (1, 0, 0)
  have hden : 0 < 1 + outward (regionAbove x) * q.1 := by
    have h := hfr.depth_mem.1
    rw [eq] at h
    linarith
  obtain ⟨hdiff, hseen'⟩ := isSeen_fderiv_screenPoint (x := x) (τ := τ) hden
    (by
      have h := hfr.depth_mem.1
      have h' := hfr.across
      rw [eq] at h h'
      linarith)
    hdτ.differentiableAt (by rwa [hdτ.deriv]) hseen
  -- near the time the frame is the screen
  set M := fun z => frameRead N (R 1) hc (S.move (P.map (T.sew a b z))) with hM
  have hMeq : M =ᶠ[𝓝 (axisPoint u)] screenPoint x τ ∘ F := by
    filter_upwards [hnhds, (continuousAt_const.mul
      hnhds.self_of_nhds.1.continuousAt.fst).eventually_lt continuousAt_const (hbound u hu)]
      with z hz hz'
    exact hz.2.frameRead_layerTime hN S hRray hc hw₁ hz'.le
  have hMd : HasFDerivAt M ((fderiv ℝ (screenPoint x τ) q).comp (fderiv ℝ F (axisPoint u)))
      (axisPoint u) :=
    (hdiff.hasFDerivAt.comp (axisPoint u) hnhds.self_of_nhds.1.hasFDerivAt).congr_of_eventuallyEq
      hMeq
  have hlv : HasDerivAt (S.legView (R 1) hc a) (fderiv ℝ (screenPoint x τ) q v) u := by
    refine (hMd.comp_hasDerivAt u (hasDerivAt_axisPoint u)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (4 / 5 : ℝ) < u by linarith [hu.1])
      (show u < 6 / 5 by linarith [hu'.2, hσ.2])] with s hs
    exact congrArg (fun z => frameRead N (R 1) hc (S.move z))
      (P.legPlace_eq_sew hm hs.1.le hs.2.le)
  have htime : (fderiv ℝ (screenPoint x τ) q v).2.2 = dτ * v.2.2 := by
    have hs : HasDerivAt (fun s => screenPoint x τ (F (axisPoint s)))
        (fderiv ℝ (screenPoint x τ) q v) u :=
      HasFDerivAt.comp_hasDerivAt (l := screenPoint x τ) (l' := fderiv ℝ (screenPoint x τ) q) u
        hdiff.hasFDerivAt (hder u hu')
    have ht : HasDerivAt (τ ∘ fun s => (F (axisPoint s)).2.2) (dτ * v.2.2) u :=
      hdτ.comp u (GaussLinking.hasDerivAt_c3 (hder u hu'))
    exact (GaussLinking.hasDerivAt_c3 hs).unique ht
  refine ⟨hfr.moved_lt_one S, ?_, ?_, hfr.hasExcess_frameRead hN S hRray hc, ?_, ?_, ?_⟩
  · rw [hview, hH]
    rfl
  · rw [hlv.deriv, htime, show outward c = sign c from rfl, ← mul_assoc]
    exact mul_neg_of_neg_of_pos hdneg
      (by linarith [hspeed, abs_nonneg v.1])
  · have h1 : S.legView (R 1) hc a 1 = frameRead N (R 1) hc (S.move (P.legPlace a 1)) := rfl
    obtain ⟨hfr₁, e₁⟩ := hflatRead 1 ⟨le_rfl, by linarith [hσ.1]⟩
    rw [hview, h1, hfr₁.frameRead_move hN S hRray hc, e₁, axisPoint_one]
    exact hacross
  · rw [hview]
    exact Ioo_subset_Icc_self hdepth
  · rw [hlv.deriv, show S.sewFraming (R 1) hc a b u = fderiv ℝ (screenPoint x τ) q w from ?_]
    · exact hseen'.2
    show fderiv ℝ M (axisPoint u) (1, 0, 0) = _
    rw [hMd.fderiv]
    rfl

end FurtherProofs.Orbifold

end
