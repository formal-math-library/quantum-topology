/-
The fresh legs near their ends in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.StemLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideSegment
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingGerm

/-!
# The fresh legs

Beyond the turning the leg to the end of the cylinder is a point of the screen at no difference of
the ends.  The move at the top lowers its depth outwards by less than a sixth of its short length
and keeps the difference of the ends of a vector along the face.  So in the ray frame the leg
stands at the place of its triangle, its time moves away from the middle, and its framing leaves
that place.  Near its end it is the collar, so there the framing shows the slope of the strand of
the triangle on the page.

## Main definitions

* `FurtherProofs.Orbifold.collarDir`: depth and difference of the ends along a fresh face.
* `FurtherProofs.Orbifold.collarScreen`: the screen of the collar at a fresh face.

## Main results

* `FurtherProofs.Orbifold.LayerPosition.exists_freshScreen`: a fresh leg on the screen.
* `FurtherProofs.Orbifold.eventually_freshLeg`: the fresh legs in the ray frame.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position mid peak slitDir one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots restPath rowTable)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (laneFraming)
open DefectTQFT.TetraSystem (faceDiffeo faceWeights)
open DefectTQFT.DualModel (openTetrahedron leg legFraming bary)
open BordismB (collarProfile)
open TangleB (spaceEquiv)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (lift sign)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-! ### The fresh face on the screen -/

/-- The depth and the difference of the ends of a vector along a fresh face. -/
def collarDir (b : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let v := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  ((2 : ℝ) • u + (bif b then 2 else 0 : ℝ) • v).prod (-u + (bif b then 1 else -2 : ℝ) • v)

theorem collarDir_apply (b : Bool) (w : ℝ × ℝ × ℝ) :
    collarDir b w =
      (2 * w.1 + (bif b then 2 else 0) * w.2.1, -w.1 + (bif b then 1 else -2) * w.2.1) := by
  simp [collarDir]

/-- **The screen of the collar** at a fresh face. -/
def collarScreen (x : RegionIndex g) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (outward (regionAbove x) / 3 + (collarDir (regionAbove x) w).1,
    (collarDir (regionAbove x) w).2, 2 * collarProfile w.2.2 - 1 / 4)

/-- **A fresh face on the screen**: the depth also falls and the new vertex gains weight along the
inward normal. -/
theorem layerScreen_faceDiffeo_fresh (x : RegionIndex g) (w : ℝ × ℝ × ℝ) :
    layerScreen (regionAbove x) (faceDiffeo (freshLeg x) w) =
      (outward (regionAbove x) / 3 + (collarDir (regionAbove x) w).1 -
          outward (regionAbove x) * w.2.2 / 3,
        (collarDir (regionAbove x) w).2, w.2.2 / 4 - 1 / 4) := by
  rw [TetraSystem.faceDiffeo_apply, freshLeg, TetraSystem.inward, DualModel.leg_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
  cases regionAbove x <;>
    simp [freshPosition, poleIdx, Fin.succAbove, DualModel.vertex, layerScreen_apply, outward,
      collarDir_apply] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The framing near the end points along the face. -/
theorem leg_add_legFraming (x : RegionIndex g) {t : ℝ} (ht : 9 / 10 ≤ t) (e : ℝ) :
    leg (freshLeg x) t + e • legFraming (freshLeg x) t =
      faceDiffeo (freshLeg x) (e / 2, 0, 17 / 20 * (1 - t)) := by
  have hν : layerScreen (regionAbove x) (legFraming (freshLeg x) t) = (1, -(1 / 2 : ℝ), 0) := by
    rw [DualModel.legFraming_eq ht]
    cases hb : regionAbove x <;>
      simp [freshLeg, hb, freshPosition, poleIdx, DualModel.firstVertex, DualModel.lastVertex,
        DualModel.vertex, layerScreen_apply, outward] <;> norm_num
  refine (layerScreen (regionAbove x)).injective ?_
  rw [map_add, map_smul, hν, show leg (freshLeg x) t = faceDiffeo (freshLeg x)
    (0, 0, 17 / 20 * (1 - t)) from TetraSystem.leg_eq_inward (by linarith),
    layerScreen_faceDiffeo_fresh, layerScreen_faceDiffeo_fresh, collarDir_apply, collarDir_apply]
  ext <;> simp <;> ring

/-- The fresh leg near its end is off the ball of the turnings. -/
theorem norm_freshLeg (x : RegionIndex g) {t : ℝ} (ht : 19 / 20 ≤ t) :
    89 / 200 < ‖spaceEquiv (leg (freshLeg x) t)‖ := by
  rw [DualModel.leg_eq_smul (show 4 / 5 ≤ t by linarith), map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_spaceEquiv_leg_one (freshLeg x)
  have h1 : (47 / 100 : ℝ) ≤ ‖spaceEquiv (leg (freshLeg x) 1)‖ := by
    nlinarith [norm_nonneg (spaceEquiv (leg (freshLeg x) 1))]
  nlinarith [norm_nonneg (spaceEquiv (leg (freshLeg x) 1))]

/-- The height of a point of the collar at the upper end. -/
theorem height_collarChart (G : ℝ × ℝ → (atomSurface g).surface.carrier) {w : ℝ × ℝ × ℝ}
    (h : 0 ≤ w.2.2) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface
      (collarChart (BordismB.cylinder (atomSurface g).surface).outCollar G w)).1 : ℝ) =
      1 - collarProfile w.2.2 := by
  rw [collarChart, BordismB.cylinderDiffeomorph_outCollar]
  simp only [BordismB.cylinderOutCollar, Manifold.halfLineCoord_mk_of_nonneg h]
  have h₀ := BordismB.collarProfile_nonneg h
  have h₁ : collarProfile w.2.2 ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

/-- **The collar near the centre of a triangle is the chart of its layer on the screen.** -/
theorem collarChart_eq_chart (hN : ∀ x q, δ x q = referenceTriangle g N x q) (x : RegionIndex g)
    (c : Bool) {w : ℝ × ℝ × ℝ} (hu : |w.1| ≤ 1 / 20) (hv : |w.2.1| ≤ 1 / 20)
    (h₀ : 0 ≤ w.2.2) (h₁ : w.2.2 ≤ 1 / 20) :
    DualModel.bary ((layerScreen (regionAbove x)).symm (collarScreen x w)) ∈
        stdSimplex ℝ (Fin 4) ∧
      collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
          ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) w =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
          ((layerScreen (regionAbove x)).symm (collarScreen x w)) := by
  set p := (layerScreen (regionAbove x)).symm (collarScreen x w)
  have hscreen : layerScreen (regionAbove x) p = collarScreen x w :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hπ : collarProfile w.2.2 ∈ Icc (0 : ℝ) (1 / 20) := by
    refine ⟨BordismB.collarProfile_nonneg h₀, (div_le_self h₀ (by linarith)).trans h₁⟩
  obtain ⟨u₁, u₂⟩ := abs_le.1 hu
  obtain ⟨v₁, v₂⟩ := abs_le.1 hv
  have hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, DualModel.sum_bary _⟩
    obtain ⟨π₁, π₂⟩ := hπ
    cases hb : regionAbove x <;> fin_cases i <;>
      simp [p, hb, layerScreen, collarScreen, collarDir_apply, DualModel.bary, outward] <;>
      linarith
  refine ⟨hp, (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective ?_⟩
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart hδ hK hN (cell_layerTetrahedron hδ hK x c) hp
  refine Prod.ext (Subtype.ext ((height_collarChart _ h₀).trans ?_))
    ((congrArg Prod.snd (BordismB.cylinderDiffeomorph_outCollar _ _)).trans (Eq.trans ?_ e₂.symm))
  · refine Eq.trans ?_ e₁.symm
    rw [hscreen]
    simp only [collarScreen]
    ring
  · simp only [BordismB.cylinderOutCollar, SurfacePattern.centreGerm]
    have hw : (![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1] : Fin 3 → ℝ) ∈
        stdSimplex ℝ (Fin 3) :=
      TetraSystem.faceWeights_mem (by linarith) (by linarith)
    rw [dif_pos hw, doublePattern_tri, hN]
    congr 2
    obtain ⟨k₁, k₂, k₃⟩ := collapse_layerScreen (regionAbove x) hp
    rw [hscreen] at k₁ k₂ k₃
    refine Subtype.ext (funext fun l => ?_)
    simp only [collarScreen, collarDir_apply] at k₁ k₂ k₃
    show faceWeights w.1 w.2.1 l = stdSimplex.map _ ⟨_, hp⟩ l
    rcases idx_cases (regionAbove x) l with rfl | rfl | rfl
    · rw [k₁]
      cases regionAbove x <;> simp [faceWeights, poleIdx, outward] <;> ring
    · rw [k₂]
      cases regionAbove x <;> simp [faceWeights, leftIdx, outward] <;> ring
    · rw [k₃]
      cases regionAbove x <;> simp [faceWeights, rightIdx, outward] <;> ring

/-- The differential of the screen of the collar. -/
theorem hasFDerivAt_collarScreen (x : RegionIndex g) {w : ℝ × ℝ × ℝ} (h : 0 ≤ w.2.2) :
    ∃ (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (k : ℝ), 0 < k ∧ HasFDerivAt (collarScreen x) L w ∧
      ∀ v, L v =
        ((collarDir (regionAbove x) v).1, (collarDir (regionAbove x) v).2, k * v.2.2) := by
  set k := 2 / (1 + 2 * w.2.2) ^ 2 with hk
  have hp : HasDerivAt (fun s => 2 * collarProfile s - 1 / 4) k w.2.2 := by
    have := ((hasDerivAt_id w.2.2).div (((hasDerivAt_id w.2.2).const_mul 2).const_add 1)
      (show 1 + 2 * w.2.2 ≠ 0 by linarith)).const_mul 2 |>.sub_const (1 / 4 : ℝ)
    refine this.congr_deriv ?_
    rw [hk]
    simp only [id_eq]
    ring
  set thd := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h₁ := (collarDir (regionAbove x)).hasFDerivAt (x := w)
  have hfd := ((h₁.fst.const_add (outward (regionAbove x) / 3)).prodMk
    (h₁.snd.prodMk (hp.comp_hasFDerivAt (h₂ := fun s => 2 * collarProfile s - 1 / 4) w
      (thd.hasFDerivAt (x := w)))))
  refine ⟨_, k, div_pos two_pos (pow_pos (by linarith) 2), hfd, fun v => ?_⟩
  simp [thd]

/-! ### The position near the end of a fresh leg -/

/-- A point inside on the inward normal at a face. -/
theorem normal_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 12)) :
    ((0, 0, s) : ℝ × ℝ × ℝ) ∈
      Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ {w : ℝ × ℝ × ℝ | 0 < w.2.2} := by
  refine ⟨?_, hs.1⟩
  simp [Prod.norm_def, abs_of_pos hs.1, hs.1.le]
  linarith [hs.2]

/-- The charts at a face are continuous at the points inside. -/
theorem continuousAt_faceMap (a : Fin (doubleCollar hδ hK).card × Fin 4) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 12)) :
    ContinuousAt ((doubleCollar hδ hK).faceMap a) ((0, 0, s) : ℝ × ℝ × ℝ) := by
  refine (TetraSystem.continuousOn_faceMap _ a).continuousAt (mem_of_superset
    ((Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).mem_nhds
      (normal_mem hs)) fun w hw => ⟨hw.1, show (0 : ℝ) ≤ w.2.2 from le_of_lt hw.2⟩)

namespace LayerPosition

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀)

/-- Off the turning the position at a fresh face is the move at the faces alone. -/
theorem eventually_map_fresh (x : RegionIndex g) (c : Bool) {t : ℝ}
    (ht : t ∈ Ico (19 / 20 : ℝ) 1) :
    ∀ᶠ w in 𝓝 ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ),
      P.map ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) =
        P.straight ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) := by
  have hmem := normal_mem (s := 17 / 20 * (1 - t))
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn : 89 / 200 < ‖spaceEquiv (faceDiffeo (freshLeg x) (0, 0, 17 / 20 * (1 - t)))‖ := by
    rw [show faceDiffeo (freshLeg x) (0, 0, 17 / 20 * (1 - t)) = leg (freshLeg x) t from
      (TetraSystem.leg_eq_inward (by linarith [ht.1])).symm]
    exact norm_freshLeg x ht.1
  filter_upwards [(Metric.isOpen_ball.inter (isOpen_lt continuous_const
    (show Continuous fun w : ℝ × ℝ × ℝ => w.2.2 by fun_prop))).mem_nhds hmem,
    (continuous_norm.comp (spaceEquiv.continuous.comp
      (faceDiffeo (freshLeg x)).continuous)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hn)] with w hw hfar
  exact P.map_faceMap_side x c _ hw.1 hw.2 (le_of_lt hfar)

/-- **A move read in the collar near the centre is on the screen.** -/
theorem eventually_map_collar (hN : ∀ x q, δ x q = referenceTriangle g N x q) (x : RegionIndex g)
    (c : Bool) {t : ℝ} (ht : t ∈ Ico (19 / 20 : ℝ) 1) {Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΓ : P.straight ∘ (doubleCollar hδ hK).faceMap
        (layerTetrahedron hδ hK x c, freshLeg x) =ᶠ[𝓝 (0, 0, 17 / 20 * (1 - t))]
      collarChart (BordismB.cylinder (atomSurface g).surface).outCollar
        ((doublePattern hδ hK).centreGerm (doubleIndex g (x, c))) ∘ Γ)
    (hΓc : ContinuousAt Γ (0, 0, 17 / 20 * (1 - t)))
    (h₁ : |(Γ (0, 0, 17 / 20 * (1 - t))).1| < 1 / 20)
    (h₂ : |(Γ (0, 0, 17 / 20 * (1 - t))).2.1| < 1 / 20)
    (h₃ : (Γ (0, 0, 17 / 20 * (1 - t))).2.2 ∈ Ioo (0 : ℝ) (1 / 20)) :
    ∀ᶠ w in 𝓝 ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ),
      bary ((layerScreen (regionAbove x)).symm (collarScreen x (Γ w))) ∈ stdSimplex ℝ (Fin 4) ∧
      P.map ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
          ((layerScreen (regionAbove x)).symm (collarScreen x (Γ w))) := by
  filter_upwards [P.eventually_map_fresh x c ht, hΓ,
    hΓc.fst.abs.eventually_lt continuousAt_const h₁,
    hΓc.snd.fst.abs.eventually_lt continuousAt_const h₂,
    hΓc.snd.snd.preimage_mem_nhds (Ioo_mem_nhds h₃.1 h₃.2)] with w hw hw' hu hv hd
  obtain ⟨hp, e⟩ := collarChart_eq_chart (hδ := hδ) (hK := hK) hN x c hu.le hv.le hd.1.le hd.2.le
  exact ⟨hp, hw.trans (hw'.trans e)⟩

/-- **The position at a fresh leg on the screen**: the difference of the ends vanishes, the depth
outwards is a little under a third, the third coordinate falls towards the end, and a vector along
the face keeps its difference of the ends. -/
theorem exists_freshScreen (hN : ∀ x q, δ x q = referenceTriangle g N x q) (hη : η ≤ 1 / 25)
    (hε : ε ≤ 1 / 25) (x : RegionIndex g) (c : Bool) {t : ℝ} (ht : t ∈ Ico (19 / 20 : ℝ) 1) :
    ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
      (∀ᶠ w in 𝓝 ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ),
        bary ((layerScreen (regionAbove x)).symm (Φ w)) ∈ stdSimplex ℝ (Fin 4) ∧
        P.map ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) =
          (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
            ((layerScreen (regionAbove x)).symm (Φ w))) ∧
      HasFDerivAt Φ L (0, 0, 17 / 20 * (1 - t)) ∧
      (Φ (0, 0, 17 / 20 * (1 - t))).2.1 = 0 ∧
      outward (regionAbove x) * (Φ (0, 0, 17 / 20 * (1 - t))).1 ∈ Icc (31 / 100 : ℝ) (1 / 3) ∧
      (Φ (0, 0, 17 / 20 * (1 - t))).2.2 ∈ Ioc (-(1 / 4) : ℝ) (-(1 / 5)) ∧
      (L (0, 0, 1)).2.1 = 0 ∧ 0 < (L (0, 0, 1)).2.2 ∧ (L (1, 0, 0)).2.1 = -1 := by
  set s := 17 / 20 * (1 - t) with hs_def
  set r := P.legLength with hr_def
  set b := regionAbove x with hb
  set σ := outward b with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; cases b <;> simp [outward]
  have hs : s ∈ Ioc (0 : ℝ) (17 / 400) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs' : s ∈ Ioo (0 : ℝ) (1 / 12) := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨hr, hrη, -⟩ := P.legLength_mem
  rcases le_or_gt r s with hrs | hsr
  · -- before the move
    set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (σ / 3 + (collarDir b w).1 - σ * w.2.2 / 3,
      (collarDir b w).2, w.2.2 / 4 - 1 / 4) with hΦ_def
    have hΦ : Φ = fun w => layerScreen b (faceDiffeo (freshLeg x) w) :=
      funext fun w => (layerScreen_faceDiffeo_fresh x w).symm
    have hgerm : ∀ᶠ w in 𝓝 ((0, 0, s) : ℝ × ℝ × ℝ),
        P.straight ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) =
          (doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w := by
      have hg := P.straight_legPoint (layerTetrahedron hδ hK x c, freshLeg x) t
        ⟨by linarith [ht.1], by linarith⟩
      rw [TetraSystem.legPoint_eq_faceMap (layerTetrahedron hδ hK x c, freshLeg x)
        (by linarith [ht.1])] at hg
      exact (continuousAt_faceMap (layerTetrahedron hδ hK x c, freshLeg x) hs').eventually hg
    set thd := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h₁ := (collarDir b).hasFDerivAt (x := ((0, 0, s) : ℝ × ℝ × ℝ))
    have hfd : HasFDerivAt Φ _ (0, 0, s) :=
      ((h₁.fst.const_add (σ / 3)).sub ((thd.hasFDerivAt.const_mul σ).mul_const (3 : ℝ)⁻¹)).prodMk
        (h₁.snd.prodMk ((thd.hasFDerivAt.mul_const (4 : ℝ)⁻¹).sub_const (1 / 4)))
    refine ⟨Φ, _, ?_, hfd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [P.eventually_map_fresh x c ht, hgerm,
        (Metric.isOpen_ball.inter (isOpen_lt continuous_const
          (show Continuous fun w : ℝ × ℝ × ℝ => w.2.2 by fun_prop))).mem_nhds (normal_mem hs')]
        with w hw hw' hball
      rw [hΦ, ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨(TetraSystem.faceDiffeo_mem_openStar (freshLeg x) hball.1 (le_of_lt hball.2)).1,
        hw.trans hw'⟩
    · simp [Φ, collarDir_apply]
    · simp only [Φ, collarDir_apply, mul_zero, add_zero, mem_Icc]
      constructor <;> nlinarith [hs.1, hs.2, hσ2]
    · simp only [Φ, mem_Ioc]
      constructor <;> linarith [hs.1, hs.2]
    · simp [thd, collarDir_apply]
    · simp [thd]
    · simp [thd, collarDir_apply]
  -- on the segment
  obtain ⟨y, c', γ, hcell, -, -, hγc, hγ0, hγline, hγd, htrans⟩ :=
    P.straight_top (layerTetrahedron hδ hK x c, freshLeg x) (mate_oldLeg_freshLeg x c).2
      (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (y, c')) (eq_layerTetrahedron hcell)
  choose! q hq d hd hder using hγd
  set A₁ : ℝ := (if poleIdx b = 0 then 1 / 4 else 0) - 1 / 12 with hA₁
  set A₂ : ℝ := (if poleIdx b = 1 then 1 / 4 else 0) - 1 / 12 with hA₂
  have hA : |A₁| ≤ 1 / 6 ∧ |A₂| ≤ 1 / 6 ∧ σ * (collarDir b (A₁, A₂, 0)).1 = -(1 / 3) ∧
      (collarDir b (A₁, A₂, 0)).2 = 0 := by
    rw [hA₁, hA₂, hσ]
    cases b <;> norm_num [poleIdx, outward, collarDir_apply, abs_le, Fin.ext_iff]
  -- the segment out of the boundary
  have hsub : ∀ {s₀ s₁ : ℝ}, 0 ≤ s₀ → s₁ < r → Icc s₀ s₁ ⊆ Ico 0 r :=
    fun h h' u hu => ⟨h.trans hu.1, hu.2.trans_lt h'⟩
  have hdepth : ∀ s₀ s₁, 0 ≤ s₀ → s₀ < s₁ → s₁ < r → (γ s₀).2.2 < (γ s₁).2.2 := by
    intro s₀ s₁ h₀ h₀₁ h₁
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun u => (γ u).2.2) d h₀₁
      ((hγc.mono (hsub h₀ h₁)).snd.snd)
      fun u hu => GaussLinking.hasDerivAt_c3 (hder u ⟨h₀.trans_lt hu.1, hu.2.trans h₁⟩)
    have := hd ξ ⟨h₀.trans_lt hξ.1, hξ.2.trans h₁⟩
    rw [e, gt_iff_lt, lt_div_iff₀ (sub_pos.2 h₀₁)] at this
    linarith
  have hlin : ∀ l : ℝ × ℝ × ℝ →L[ℝ] ℝ, l (0, 0, 1) = 0 →
      ∃ Q ∈ Icc (0 : ℝ) (1 + ε), l (γ s) = Q * s * l (A₁, A₂, 0) := fun l hl => by
    have hl' : ∀ Q D : ℝ, l (Q * A₁, Q * A₂, D) = Q * l (A₁, A₂, 0) := fun Q D => by
      rw [show ((Q * A₁, Q * A₂, D) : ℝ × ℝ × ℝ) = Q • (A₁, A₂, (0 : ℝ)) + D • (0, 0, 1) by
        simp, map_add, map_smul, map_smul, hl, smul_zero, add_zero, smul_eq_mul]
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun u => l (γ u))
      (fun u => q u * l (A₁, A₂, 0)) hs.1
      (l.continuous.comp_continuousOn (hγc.mono (hsub le_rfl hsr))) fun u hu =>
        (l.hasFDerivAt.comp_hasDerivAt u (hder u ⟨hu.1, hu.2.trans hsr⟩)).congr_deriv (hl' _ _)
    refine ⟨q ξ, hq ξ ⟨hξ.1, hξ.2.trans hsr⟩, ?_⟩
    simp only [hγ0, map_zero, sub_zero] at e
    rw [eq_div_iff hs.1.ne'] at e
    linarith
  have hpos : 0 < (γ s).2.2 := by
    simpa [hγ0] using hdepth 0 s le_rfl hs.1 hsr
  -- the height at the far end bounds the depth
  have hsmall : (γ s).2.2 < 1 / 40 := by
    set H := fun u : ℝ => ((BordismB.cylinderDiffeomorph (atomSurface g).surface
      (P.straight ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x)
        (0, 0, u)))).1 : ℝ)
    have hH : ∀ u ∈ Ico (0 : ℝ) r, H u = 1 - collarProfile (γ u).2.2 := fun u hu => by
      show ((BordismB.cylinderDiffeomorph _ (P.straight _)).1 : ℝ) = _
      rw [hγline u hu, height_collarChart]
      rcases hu.1.eq_or_lt with rfl | h
      · simp [hγ0]
      · simpa [hγ0] using (hdepth 0 u le_rfl h hu.2).le
    have hr' : r ∈ Ioo (0 : ℝ) (1 / 12) := ⟨hr, by linarith⟩
    have hHr : H r = 1 - r / 8 := by
      have hg := (P.straight_legPoint (layerTetrahedron hδ hK x c, freshLeg x) (1 - 20 / 17 * r)
        ⟨by linarith, le_rfl⟩).self_of_nhds
      rw [TetraSystem.legPoint_eq_faceMap (layerTetrahedron hδ hK x c, freshLeg x) (by linarith),
        id_eq,
        show 17 / 20 * (1 - (1 - 20 / 17 * r)) = r by ring] at hg
      show ((BordismB.cylinderDiffeomorph _ (P.straight _)).1 : ℝ) = _
      rw [hg, TetraSystem.faceMap, (cylinderDiffeomorph_layerChart hδ hK hN
        (cell_layerTetrahedron hδ hK x c) (TetraSystem.faceDiffeo_mem_openStar (freshLeg x)
          (normal_mem hr').1 (le_of_lt hr)).1).1, layerScreen_faceDiffeo_fresh]
      ring
    have hHc : Tendsto H (𝓝[<] r) (𝓝 (H r)) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact (continuous_subtype_val.comp
        ((BordismB.cylinderDiffeomorph (atomSurface g).surface).continuous.fst.comp
          P.straight.continuous)).continuousAt.comp
        (ContinuousAt.comp (f := fun u : ℝ => ((0, 0, u) : ℝ × ℝ × ℝ))
          (continuousAt_faceMap (layerTetrahedron hδ hK x c, freshLeg x) hr') (by fun_prop))
    have hle : H r ≤ H s := le_of_tendsto hHc <| by
      filter_upwards [Ioo_mem_nhdsLT hsr] with u hu
      rw [hH u ⟨by linarith [hu.1, hs.1], hu.2⟩, hH s ⟨hs.1.le, hsr⟩]
      have h := hdepth s u hs.1.le hu.1 hu.2
      simp only [collarProfile, sub_le_sub_iff_left]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rw [hHr, hH s ⟨hs.1.le, hsr⟩, sub_le_sub_iff_left, collarProfile,
      div_le_iff₀ (by linarith)] at hle
    nlinarith
  obtain ⟨Q₁, hQ₁, hu⟩ := hlin (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (by simp)
  obtain ⟨Q₂, hQ₂, hv⟩ := hlin ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (by simp)
  obtain ⟨Q₃, hQ₃, hD⟩ := hlin ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (collarDir b))
    (by simp [collarDir_apply])
  obtain ⟨Q₄, -, hP⟩ := hlin ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (collarDir b))
    (by simp [collarDir_apply])
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hu hv hD hP
  rw [hA.2.2.2, mul_zero] at hP
  have hbox : |(γ s).1| < 1 / 20 ∧ |(γ s).2.1| < 1 / 20 := by
    have key : ∀ Q ∈ Icc (0 : ℝ) (1 + ε), ∀ A : ℝ, |A| ≤ 1 / 6 → |Q * s * A| < 1 / 20 :=
      fun Q hQ A hA => by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hQ.1 hs.1.le)]
        have h₁ : Q * s ≤ 26 / 25 * (17 / 400) :=
          mul_le_mul (by linarith [hQ.2]) hs.2 hs.1.le (by norm_num)
        have h₂ := mul_le_mul h₁ hA (abs_nonneg A) (by norm_num)
        linarith
    exact ⟨hu ▸ key Q₁ hQ₁ _ hA.1, hv ▸ key Q₂ hQ₂ _ hA.2.1⟩
  obtain ⟨Γ, L, hΓ, hΓ₀, hL, hLdir⟩ := htrans s ⟨hs.1, hsr⟩
  obtain ⟨C, k, hk, hC, hCv⟩ := hasFDerivAt_collarScreen x (w := γ s) hpos.le
  have hcomp : HasFDerivAt (collarScreen x ∘ Γ) (C.comp L) (0, 0, s) :=
    (hΓ₀.symm ▸ hC).comp _ hL
  have hmap := P.eventually_map_collar hN x c ht hΓ hL.continuousAt (by rw [hΓ₀]; exact hbox.1)
    (by rw [hΓ₀]; exact hbox.2) (by rw [hΓ₀]; exact ⟨hpos, hsmall.trans (by norm_num)⟩)
  -- along the normal it is the segment
  have hz : HasDerivAt (fun u : ℝ => ((0, 0, u) : ℝ × ℝ × ℝ)) (0, 0, 1) s :=
    (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
  have hnormal : C.comp L (0, 0, 1) = C (q s * A₁, q s * A₂, d s) := by
    refine (hcomp.comp_hasDerivAt s hz).unique
      ((hC.comp_hasDerivAt s (hder s ⟨hs.1, hsr⟩)).congr_of_eventuallyEq ?_)
    have hnear : ∀ᶠ u in 𝓝 s, |(γ u).1| < 1 / 20 ∧ |(γ u).2.1| < 1 / 20 ∧
        (γ u).2.2 ∈ Ioo (0 : ℝ) (1 / 20) := by
      have hc := (hder s ⟨hs.1, hsr⟩).continuousAt
      exact (hc.fst.abs.eventually_lt continuousAt_const hbox.1).and
        ((hc.snd.fst.abs.eventually_lt continuousAt_const hbox.2).and
          (hc.snd.snd.preimage_mem_nhds (Ioo_mem_nhds hpos (hsmall.trans (by norm_num)))))
    filter_upwards [hnear, hz.continuousAt.eventually (hmap.and (P.eventually_map_fresh x c ht)),
      Ioo_mem_nhds hs.1 hsr] with u ⟨hu₁, hu₂, hu₃⟩ ⟨⟨hp, hpe⟩, hpm⟩ hur
    obtain ⟨hp', hpe'⟩ :=
      collarChart_eq_chart (hδ := hδ) (hK := hK) hN x c hu₁.le hu₂.le hu₃.1.le hu₃.2.le
    have e := congrArg (screenCoord N x)
      (hpe.symm.trans (hpm.trans ((hγline u ⟨hur.1.le, hur.2⟩).trans hpe')))
    rw [screenCoord_chart hN x c hp, screenCoord_chart hN x c hp',
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at e
    exact e
  refine ⟨collarScreen x ∘ Γ, C.comp L, hmap, hcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [collarScreen, hΓ₀] using hP
  · simp only [comp_apply, hΓ₀, collarScreen, hD, mem_Icc, ← hb]
    have e : σ * (σ / 3 + Q₃ * s * (collarDir b (A₁, A₂, 0)).1) = 1 / 3 - Q₃ * s / 3 := by
      linear_combination (1 / 3 : ℝ) * hσ2 + Q₃ * s * hA.2.2.1
    rw [e]
    constructor <;> nlinarith [mul_nonneg hQ₃.1 hs.1.le, hQ₃.2, hs.2, hs.1]
  · simp only [comp_apply, hΓ₀, collarScreen, mem_Ioc, collarProfile]
    have h2 : 0 < 1 + 2 * (γ s).2.2 := by linarith
    exact ⟨by linarith [div_pos hpos h2], by
      linarith [div_le_self hpos.le (show (1 : ℝ) ≤ 1 + 2 * (γ s).2.2 by linarith)]⟩
  · rw [hnormal, hCv]
    have h := congrArg (fun z : ℝ => q s * z) hA.2.2.2
    simp only [collarDir_apply, mul_zero] at h ⊢
    linarith
  · rw [hnormal, hCv]
    exact mul_pos hk (hd s ⟨hs.1, hsr⟩)
  · obtain ⟨m, e₁, e₂⟩ := hLdir (1, 0, 0) rfl
    have h := congrArg (fun z : ℝ => m * z) hA.2.2.2
    rw [ContinuousLinearMap.comp_apply, hCv]
    simp only [collarDir_apply, e₁, e₂, mul_zero] at h ⊢
    linarith

end LayerPosition

namespace LayerPosition

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀)

/-- **Near the end of a fresh leg the position is the collar.** -/
theorem eventually_map_top (hN : ∀ x q, δ x q = referenceTriangle g N x q) (x : RegionIndex g)
    (c : Bool) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (19 / 20 : ℝ) 1 ∧
      ∀ᶠ w in 𝓝 ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ),
        bary ((layerScreen (regionAbove x)).symm (collarScreen x w)) ∈ stdSimplex ℝ (Fin 4) ∧
        P.map ((doubleCollar hδ hK).faceMap (layerTetrahedron hδ hK x c, freshLeg x) w) =
          (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
            ((layerScreen (regionAbove x)).symm (collarScreen x w)) := by
  obtain ⟨y, c', γ, hcell, -, hgerm, -⟩ :=
    P.straight_top (layerTetrahedron hδ hK x c, freshLeg x) (mate_oldLeg_freshLeg x c).2
      (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK
    (a₁ := (x, c)) (a₂ := (y, c')) (eq_layerTetrahedron hcell)
  have hz : Tendsto (fun t : ℝ => ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ)) (𝓝[<] 1) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ => ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ)).tendsto' 1 0
      (by norm_num [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl])).mono_left nhdsWithin_le_nhds
  filter_upwards [hz.eventually (eventually_nhdsWithin_iff.1 hgerm).eventually_nhds,
    Ico_mem_nhdsLT (show (19 / 20 : ℝ) < 1 by norm_num)] with t hev ht
  have hpos : 0 < 17 / 20 * (1 - t) := by linarith [ht.2]
  refine ⟨ht, P.eventually_map_collar hN x c ht (Γ := id) ?_ continuousAt_id ?_ ?_ ?_⟩
  · filter_upwards [hev, (isOpen_lt continuous_const
      (show Continuous fun w : ℝ × ℝ × ℝ => w.2.2 by fun_prop)).mem_nhds
        (show ((0, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | 0 < w.2.2} from hpos)]
      with w hw hw'
    exact hw (le_of_lt hw')
  · simp
  · simp
  · exact ⟨hpos, show 17 / 20 * (1 - t) < 1 / 20 by linarith [ht.1]⟩

end LayerPosition

/-! ### The reading -/

/-- **Along a path through no difference of the ends the place across moves with that
difference.** -/
theorem hasDerivAt_screenPoint_across (x : RegionIndex g) (τ : ℝ → ℝ) {h : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t : ℝ} (hh : HasDerivAt h v t) (h₀ : (h t).2.1 = 0)
    (hden : 0 < 1 + outward (regionAbove x) * (h t).1) :
    HasDerivAt (fun u => (screenPoint x τ (h u)).2.1)
      (raySlope x * (v.2.1 / (1 + outward (regionAbove x) * (h t).1))) t := by
  have hd : HasDerivAt (fun u => 1 + outward (regionAbove x) * (h u).1)
      (outward (regionAbove x) * v.1) t :=
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hh).const_mul
      (outward (regionAbove x))).const_add 1
  have hn : HasDerivAt (fun u => (h u).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hh)
  refine (((raySlope_pos x).2.comp_of_eq t (hn.div hd hden.ne') (by simp [h₀])).congr_deriv ?_)
  rw [h₀]
  field_simp
  ring

/-- **The framing of the strand of a triangle is seen as the vector along the fresh face.** -/
theorem frameSlope_regionEmb (x : RegionIndex g) :
    frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)) =
      -(4 / 3) * (layerFrame x (1, -(1 / 2), 0)).1 / (layerFrame x (1, -(1 / 2), 0)).2.1 := by
  have e : (laneFraming (slots (g + 2))
      (rowTable (g + 2) (regionTri (reference_le g) x))).re =
        2 * (layerFrame x (1, -(1 / 2), 0)).1 ∧
      (laneFraming (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x))).im =
        2 * (layerFrame x (1, -(1 / 2), 0)).2.1 := by
    simp only [laneFraming, rowTable_regionCorner, regionCorner, layerFrame_apply, layerMiddle,
      layerAcross]
    cases regionAbove x <;>
      simp [endCorners, position, slots, outward] <;>
      constructor <;> ring
  simp only [frameSlope, restFraming, regionEmb, Sum.map_inl, Sum.elim_inl]
  rw [e.1, e.2]
  ring

/-- **Along the fresh face the straight point leaves the centre of the triangle** along the framing
of its strand on the page. -/
theorem pagePlace_layerFoot_fresh (x : RegionIndex g) (e W : ℝ) :
    ∃ k : ℝ, k = 1 / 16 + straightScale (g + 2) * (slitDir.im / 40) ∧
      pagePlace (g + 2) (layerFoot x (outward (regionAbove x) / 3 + e, -(e / 2), W)) =
        ((pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))).1 + e * k,
          (pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))).2 +
            e * (k * frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)))) := by
  refine ⟨_, rfl, ?_⟩
  have hp : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
  set z := restPath (g + 2) (regionEmb (reference_le g) (.inl x))
  have hz : z.re - mid (g + 2) = 2 / 3 * (layerMiddle x - mid (g + 2)) ∧
      z.im = outward (regionAbove x) * peak (g + 2) / 3 := by
    simp only [z, restPath, regionEmb, Sum.map_inl, Sum.elim_inl, Cell.centroid,
      rowTable_regionCorner, Fin.sum_univ_three, regionCorner, layerMiddle]
    cases regionAbove x <;>
      simp [endCorners, position, slots, outward, Complex.real_smul] <;>
      constructor <;> ring
  have hS : straightScale (g + 2) = 1 / (8 * peak (g + 2)) := rfl
  have hpos : 0 < peak (g + 2) / 2 + slitDir.im / 40 := by
    norm_num [slitDir]
    linarith
  obtain ⟨hre, him⟩ := layerFoot_apply x (outward (regionAbove x) / 3 + e, -(e / 2), W)
  have hdim : (layerFrame x (1, -(1 / 2), 0)).2.1 = -(peak (g + 2) / 2) - slitDir.im / 40 := by
    simp [layerFrame_apply]
    ring
  have hk : 1 / 16 + straightScale (g + 2) * (slitDir.im / 40) =
      -(straightScale (g + 2) * (layerFrame x (1, -(1 / 2), 0)).2.1) := by
    rw [hdim, hS]
    field_simp
    ring
  have hks : (1 / 16 + straightScale (g + 2) * (slitDir.im / 40)) *
      frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)) =
        4 / 3 * (straightScale (g + 2) * (layerFrame x (1, -(1 / 2), 0)).1) := by
    have hne : (layerFrame x (1, -(1 / 2), 0)).2.1 ≠ 0 := by rw [hdim]; linarith
    rw [hk, frameSlope_regionEmb]
    field_simp
  rw [hks, layerFrame_apply]
  simp only [pagePlace, hre, him, hz.1, hz.2, hS]
  refine Prod.ext ?_ ?_ <;> cases regionAbove x <;> simp [outward] <;> field_simp <;> ring

namespace LayerSeparation

variable {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ μ : ℝ} {cl : ℝ → ℝ}
  {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)

/-- **A point of a layer near the centre of its fresh face**: the threshold is that of the
coupons, the moved height that of the third coordinate, and any map of the plane reads it at the
straight point of the screen, the map to the ray frame on the screen. -/
theorem read_nearFresh (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (hc : IsBandLevel g μ cl) (hw₁ : 1 / 2 ≤ w₁) (x : RegionIndex g) (c : Bool) {q : ℝ × ℝ × ℝ}
    (hq : bary ((layerScreen (regionAbove x)).symm q) ∈ stdSimplex ℝ (Fin 4))
    (hD : outward (regionAbove x) * q.1 ∈ Icc (3 / 10) (19 / 50))
    (hd : outward (regionAbove x) * q.1 ≤ 1 / 3 + 10 * d) (hP : |q.2.1| ≤ 1 / 25) :
    let z := (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
      ((layerScreen (regionAbove x)).symm q)
    S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = 5 / 6 - d ∧
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) =
        S.height (5 / 6 - d) (7 / 8 - q.2.2 / 2) ∧
      (∀ f : ℝ × ℝ → ℝ × ℝ, frameRead N f hc (S.move z) =
        ((f (pagePlace (g + 2) (layerFoot x q))).1, (f (pagePlace (g + 2) (layerFoot x q))).2,
          layerTime (S.height (5 / 6 - d)) cl c q.2.2)) ∧
      ∀ R : ℝ → ℝ × ℝ → ℝ × ℝ, (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
        frameRead N (R 1) hc (S.move z) =
          screenPoint x (layerTime (S.height (5 / 6 - d)) cl c) q := by
  intro z
  set b := regionAbove x with hb
  have hscreen : layerScreen b ((layerScreen b).symm q) = q :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hcell := cell_layerTetrahedron hδ hK x c
  obtain ⟨k₁, k₂, k₃⟩ := collapse_layerScreen b hq
  rw [hscreen] at k₁ k₂ k₃
  obtain ⟨e₁, e₂⟩ := cylinderDiffeomorph_layerChart (T := doubleCollar hδ hK) hδ hK hN hcell hq
  have hθ : S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 =
      5 / 6 - d := by
    refine S.threshold_eq _ b ?_
    rw [e₂, ← hN, ← doublePattern_tri hδ hK, doublePattern_cornerWeight, if_pos rfl, k₁]
    constructor <;> linarith [hD.1]
  obtain ⟨P₁, P₂⟩ := abs_le.1 hP
  have hfl := hflat x _ hq (by rw [hscreen]; linarith [hD.1]) (by rw [hscreen]; exact hD.2)
    fun i hi => Or.inl (by
      rcases (idx_cases b i).resolve_left hi with rfl | rfl
      · rw [k₂]; linarith [hD.1]
      · rw [k₃]; linarith [hD.1])
  refine ⟨hθ, ?_, fun f => ?_, fun R hR => ?_⟩
  · rw [S.move_height, hθ, e₁, hscreen]
  · rw [← fanBox_bandMap hc (fun _ => f) zero_lt_one, fanBox_bandMap_chart hδ hK hN hcell hc hq
      (S.move_foot _) (f := S.height (5 / 6 - d)) (by rw [S.move_height, hθ]) hfl zero_lt_one
      (fun _ => f), hscreen]
  · rw [S.frameRead_chart hN hR hc x c hq hfl (by rw [hscreen]; linarith [hD.1])
      (by rw [hscreen]; exact hD.2) hθ, hscreen]

/-- **The frame near a fresh leg is smooth** for a map of the plane that is so on the diamond. -/
theorem contDiffAt_fresh {f : ℝ × ℝ → ℝ × ℝ} (hf : ∀ q ∈ fanDomain, ContDiffAt ℝ ∞ f q)
    (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hlt : S.legHeight (layerTetrahedron hδ hK x c, freshLeg x) t < 1) :
    ContDiffAt ℝ ∞ (fun p => frameRead N f hc
        (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p))))
        (leg (freshLeg x) t) ∧
      ContDiffAt ℝ ∞ (S.legView f hc (layerTetrahedron hδ hK x c, freshLeg x)) t := by
  have hlt' : ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move
      (P.legPlace (layerTetrahedron hδ hK x c, freshLeg x) t))).1 : ℝ) < 1 := hlt
  have hframe := contMDiffAt_frameRead_of_contDiffAt hK hf hc hlt'
  refine ⟨?_, contMDiffAt_iff_contDiffAt.1 (hframe.comp t
    (S.move.contMDiff.contMDiffAt.comp t (P.contMDiffAt_legPlace_of_lt _ ht)))⟩
  have hchart := (P.regular.chart_regular (layerTetrahedron hδ hK x c) _
    (.inr (mem_iUnion.2 ⟨freshLeg x, mem_image_of_mem _ ht⟩))).1.contMDiffAt
  rw [show ((doubleCollar hδ hK).map P.map P.map_boundary).chart (layerTetrahedron hδ hK x c) =
    fun p => P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) from
      funext fun p => TetraSystem.chart_map _ _ _ _ p] at hchart
  refine contMDiffAt_iff_contDiffAt.1 ((hframe.comp_of_eq
    (f := fun p => S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
    (S.move.contMDiff.contMDiffAt.comp _ hchart) ?_))
  rw [P.legPlace_of_le _ ht.2.le]
  rfl

end LayerSeparation

/-- **The fresh legs near their ends**: in the ray frame such a leg is over one half, at the place
and depth of its triangle, its time moves away from the middle and is framed to the viewer; at its
end the time is at an end, and near it the page shows the strand and its slope. -/
theorem eventually_freshLeg (g : ℕ) :
    ∀ᶠ N in atTop, ∀ w₁ w₂ : ℝ, 33 / 50 ≤ w₁ → w₁ < w₂ → w₂ < 2 / 3 →
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
        (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks ε η r₀ d σ : ℝ} (P : LayerPosition A N Ks ε η r₀),
        η ≤ 1 / 25 → ε ≤ 1 / 25 →
      ∀ (S : LayerSeparation P d w₁ w₂ σ), 0 < d → d ≤ 1 / 100 →
      ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain R →
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool),
        let a := (layerTetrahedron hδ hK x c, freshLeg x)
        let F := fun (R : ℝ × ℝ → ℝ × ℝ) p => frameRead N R hc
          (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)))
        (∀ t ∈ Ico (19 / 20 : ℝ) 1,
          1 / 2 < S.legHeight a t ∧ S.legHeight a t < 1 ∧
          ContDiffAt ℝ ∞ (S.legView (R 1) hc a) t ∧
          (S.legView (R 1) hc a t).2.1 = rayPlace (.inl x) ∧
          (S.legView (R 1) hc a t).2.2 =
            1 / 2 + sign c * √(edge - cl (S.legHeight a t)) / (2 * √edge) ∧
          0 < outward c * (deriv (S.legView (R 1) hc a) t).2.2 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a t).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) t)
            (fderiv ℝ (F (R 1)) (DualModel.leg (freshLeg x) t)
              (DualModel.legFraming (freshLeg x) t))) ∧
        Tendsto (fun t => (S.legView (R 1) hc a t).2.2) (𝓝[<] 1)
          (𝓝 (1 / 2 + outward c * (1 / 2))) ∧
        ∃ t₁ ∈ Ico (19 / 20 : ℝ) 1, ∀ t ∈ Ioo t₁ 1,
          let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
          ((S.legView id hc a t).1, (S.legView id hc a t).2.1) = q ∧
          ∃ k > (0 : ℝ), ∃ m : ℝ,
            fderiv ℝ (F id) (DualModel.leg (freshLeg x) t) (DualModel.legFraming (freshLeg x) t) -
              m • deriv (S.legView id hc a) t =
            k • (1, frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)), 0) := by
  filter_upwards [eventually_flat_foot g (show (0 : ℝ) < 1 / 5 by norm_num)] with N hflat
  intro w₁ w₂ hw₁ _ _ δ hδ hK hN A Ks ε η r₀ d σ' P hη hε S hd hd' R hRp hR μ cl hc x c a F
  set σ := outward (regionAbove x) with hσ
  set θ := 5 / 6 - d with hθdef
  set τ := layerTime (S.height θ) cl c with hτ
  let wp : ℝ → ℝ × ℝ × ℝ := fun u => (0, 0, 17 / 20 * (1 - u))
  have hwp : ∀ u, HasDerivAt wp ((-(17 / 20) : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ)) u := fun u => by
    have h : HasDerivAt (fun u : ℝ => 17 / 20 * (1 - u)) (17 / 20 * -1) u :=
      ((hasDerivAt_id u).const_sub 1).const_mul (17 / 20 : ℝ)
    exact ((hasDerivAt_const u (0 : ℝ)).prodMk
      ((hasDerivAt_const u (0 : ℝ)).prodMk h)).congr_deriv (by simp)
  -- a reading of the position near a time on the screen
  have hreading : ∀ {t : ℝ} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, ContinuousAt Φ (wp t) →
      (∀ᶠ w in 𝓝 (wp t), bary ((layerScreen (regionAbove x)).symm (Φ w)) ∈ stdSimplex ℝ (Fin 4) ∧
        P.map ((doubleCollar hδ hK).faceMap a w) =
          (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
            ((layerScreen (regionAbove x)).symm (Φ w))) →
      (Φ (wp t)).2.1 = 0 → σ * (Φ (wp t)).1 ∈ Icc (31 / 100 : ℝ) (1 / 3) →
      ∀ᶠ w in 𝓝 (wp t),
        (∃ p, S.threshold p = θ) ∧
        ((BordismB.cylinderDiffeomorph (atomSurface g).surface
          (S.move (P.map ((doubleCollar hδ hK).faceMap a w)))).1 : ℝ) =
          S.height θ (7 / 8 - (Φ w).2.2 / 2) ∧
        (∀ f : ℝ × ℝ → ℝ × ℝ,
          frameRead N f hc (S.move (P.map ((doubleCollar hδ hK).faceMap a w))) =
          ((f (pagePlace (g + 2) (layerFoot x (Φ w)))).1,
            (f (pagePlace (g + 2) (layerFoot x (Φ w)))).2, τ (Φ w).2.2)) ∧
        frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).faceMap a w))) =
          screenPoint x τ (Φ w) := by
    intro t Φ hΦ hmap hP hD
    have hσc : ContinuousAt (fun w => σ * (Φ w).1) (wp t) := continuousAt_const.mul hΦ.fst
    filter_upwards [hmap, hσc.preimage_mem_nhds (Ioo_mem_nhds
        (show (3 / 10 : ℝ) < σ * (Φ (wp t)).1 by linarith [hD.1])
        (show σ * (Φ (wp t)).1 < min (19 / 50) (1 / 3 + 10 * d) from
          lt_min (by linarith [hD.2]) (by linarith [hD.2]))),
      hΦ.snd.fst.abs.eventually_lt continuousAt_const
        (show |(Φ (wp t)).2.1| < 1 / 25 by rw [hP]; norm_num)] with w ⟨hq, e⟩ hDw hPw
    obtain ⟨hθ, hH, hf, hray⟩ := S.read_nearFresh hN hflat hc (by linarith) x c hq
      ⟨hDw.1.le, hDw.2.le.trans (min_le_left _ _)⟩ (hDw.2.le.trans (min_le_right _ _)) hPw.le
    simp only [e]
    exact ⟨⟨_, hθ⟩, hH, hf, hray R hR⟩
  -- the leg before its end
  have hplace : ∀ {t : ℝ}, t ∈ Ioo (4 / 5 : ℝ) 1 → ∀ᶠ u in 𝓝 t,
      P.legPlace a u = P.map ((doubleCollar hδ hK).faceMap a (wp u)) := fun {t} ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [P.legPlace_of_le a hu.2.le, TetraSystem.legPoint_eq_faceMap a hu.1.le]
  -- the height of the threshold
  obtain ⟨hfs, hfd, hhalf, -, hone⟩ : ContDiff ℝ ∞ (S.height θ) ∧
      (∀ h, 0 < deriv (S.height θ) h) ∧ S.height θ θ = 1 / 2 ∧ S.height θ 0 = 0 ∧
        S.height θ 1 = 1 := by
    obtain ⟨Φ, L, hmap, hΦ, hP, hD, -⟩ :=
      P.exists_freshScreen hN hη hε x c (left_mem_Ico.2 (show (19 / 20 : ℝ) < 1 by norm_num))
    obtain ⟨⟨p, hp⟩, -⟩ := (hreading hΦ.continuousAt hmap hP hD).self_of_nhds
    exact hp ▸ S.height_smooth p
  have hmono := strictMono_of_deriv_pos hfd
  have hline : ∀ t : ℝ, HasDerivAt
      (fun e : ℝ => leg (freshLeg x) t + e • legFraming (freshLeg x) t)
      (legFraming (freshLeg x) t) 0 := fun t =>
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  have hhalfLine : ∀ s : ℝ, HasDerivAt (fun e : ℝ => ((e / 2, 0, s) : ℝ × ℝ × ℝ))
      ((1 / 2 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ)) 0 := fun s =>
    (((hasDerivAt_id (0 : ℝ)).div_const 2).prodMk ((hasDerivAt_const _ (0 : ℝ)).prodMk
      (hasDerivAt_const _ s))).congr_deriv (by simp)
  -- the framing read along the face
  have hframing : ∀ {t : ℝ}, t ∈ Ico (19 / 20 : ℝ) 1 → ∀ {f : ℝ × ℝ → ℝ × ℝ}
      {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, DifferentiableAt ℝ (F f) (leg (freshLeg x) t) →
      (fun w => frameRead N f hc (S.move (P.map ((doubleCollar hδ hK).faceMap a w))))
        =ᶠ[𝓝 (wp t)] G →
      HasDerivAt (fun e : ℝ => G (e / 2, 0, 17 / 20 * (1 - t)))
        (fderiv ℝ (F f) (leg (freshLeg x) t) (legFraming (freshLeg x) t)) 0 := by
    intro t ht f G hF hG
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline t) (by simp)
    refine h.congr_of_eventuallyEq ?_
    have h0 : Tendsto (fun e : ℝ => ((e / 2, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ)) (𝓝 0)
        (𝓝 (wp t)) :=
      (by fun_prop : Continuous fun e : ℝ =>
        ((e / 2, 0, 17 / 20 * (1 - t)) : ℝ × ℝ × ℝ)).tendsto' 0 _ (by simp [wp])
    filter_upwards [h0.eventually hG] with e he
    rw [← he]
    show _ = F f (leg (freshLeg x) t + e • legFraming (freshLeg x) t)
    rw [leg_add_legFraming x (by linarith [ht.1]) e]
    rfl
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨Φ, L, hmap, hΦ, hP, hD, hW, hL₁, hL₂, hL₃⟩ := P.exists_freshScreen hN hη hε x c ht
    replace hP : (Φ (wp t)).2.1 = 0 := hP
    replace hD : σ * (Φ (wp t)).1 ∈ Icc (31 / 100 : ℝ) (1 / 3) := hD
    have hread := hreading hΦ.continuousAt hmap hP hD
    have htI : t ∈ Ioo (4 / 5 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    set W := (Φ (wp t)).2.2 with hWdef
    obtain ⟨-, hH, -, hray⟩ := hread.self_of_nhds
    have hat : P.legPlace a t = P.map ((doubleCollar hδ hK).faceMap a (wp t)) :=
      (hplace htI).self_of_nhds
    have hH' : S.legHeight a t = S.height θ (7 / 8 - W / 2) := by
      rw [LayerSeparation.legHeight, hat]
      exact hH
    have hlt : S.legHeight a t < 1 := by
      rw [hH']
      exact lt_of_lt_of_eq (hmono (by linarith [hW.1])) hone
    have hgt : 1 / 2 < S.legHeight a t := by
      rw [hH']
      exact lt_of_eq_of_lt hhalf.symm (hmono (by linarith [hW.2]))
    obtain ⟨hF, hview⟩ := S.contDiffAt_fresh (f := R 1) (fun _ hq => hRp.contDiffAt 1 hq) hc x c
      ⟨by linarith [ht.1], ht.2⟩ hlt
    obtain ⟨dτ, hdτ, hdneg⟩ := exists_hasDerivAt_layerTime hc c
      (hfs.differentiable (by simp) (7 / 8 - W / 2)).hasDerivAt (hfd _)
      (hH' ▸ Subtype.coe_prop _)
    have heq : S.legView (R 1) hc a =ᶠ[𝓝 t] fun u => screenPoint x τ (Φ (wp u)) := by
      filter_upwards [hplace htI, (hwp t).continuousAt.eventually hread] with u hu hu'
      rw [LayerSeparation.legView, hu]
      exact hu'.2.2.2
    have hh : HasDerivAt (fun u => Φ (wp u)) ((-(17 / 20) : ℝ) • L (0, 0, 1)) t :=
      (hΦ.comp_hasDerivAt t (hwp t)).congr_deriv (map_smul ..)
    have hden : 0 < 1 + σ * (Φ (wp t)).1 := by linarith [hD.1]
    have hv := (hview.differentiableAt (by simp)).hasDerivAt
    have hacross : (deriv (S.legView (R 1) hc a) t).2.1 = 0 := by
      have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hv)
      have h₂ := hasDerivAt_screenPoint_across x τ hh hP hden
      simpa [hL₁] using h₁.unique (h₂.congr_of_eventuallyEq
        (heq.mono fun u hu => congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hu))
    have htime : (deriv (S.legView (R 1) hc a) t).2.2 = dτ * (-(17 / 20) * (L (0, 0, 1)).2.2) := by
      refine (GaussLinking.hasDerivAt_c3 hv).unique ?_
      refine ((hdτ.comp_of_eq t (GaussLinking.hasDerivAt_c3 hh) hWdef).congr_of_eventuallyEq
        (heq.mono fun u hu => congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hu)).congr_deriv (by simp)
    have hdτ0 : dτ ≠ 0 := fun e => by simp [e] at hdneg
    have hval : S.legView (R 1) hc a t = screenPoint x τ (Φ (wp t)) := heq.self_of_nhds
    refine ⟨hgt, hlt, hview, ?_, ?_, ?_, ?_, fun hcross => absurd hcross ?_⟩
    · rw [hval, rayPlace_eq_tilted]
      simp [screenPoint, hP]
    · rw [hval, hH']
      rfl
    · rw [htime, show outward c = sign c from rfl, ← mul_assoc]
      exact mul_pos_of_neg_of_neg hdneg (by linarith)
    · rw [hval]
      have hval₁ : layerSide (layerOf x) * (1 / 2 - (screenPoint x τ (Φ (wp t))).1) =
          (1 - σ * (Φ (wp t)).1) / 16 := by
        simp only [screenPoint, hP, hσ, layerOf]
        cases regionAbove x <;> simp [layerSide, outward] <;> ring
      rw [hval₁]
      constructor <;> linarith [hD.1, hD.2]
    · have hG := hframing ht (hF.differentiableAt (by simp))
        (hread.mono fun w hw => hw.2.2.2)
      have hh' : HasDerivAt (fun e : ℝ => Φ (e / 2, 0, 17 / 20 * (1 - t)))
          ((1 / 2 : ℝ) • L (1, 0, 0)) 0 :=
        (hΦ.comp_hasDerivAt_of_eq (0 : ℝ) (hhalfLine _) (by simp)).congr_deriv (map_smul ..)
      have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG)
      have h₂ := hasDerivAt_screenPoint_across x τ hh' (by simpa [wp] using hP)
        (by simpa [wp] using hden)
      have hνacross := h₁.unique h₂
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hνacross
      rw [hacross, mul_zero]
      refine mul_ne_zero ?_ ?_
      · rw [hνacross]
        refine mul_ne_zero (fun e => by simpa [e] using (raySlope_pos x).1) (div_ne_zero ?_ ?_)
        · simp [hL₃]
        · simpa [wp] using hden.ne'
      · rw [htime]
        exact mul_ne_zero hdτ0 (by linarith)
  all_goals
    have htop := P.eventually_map_top hN x c
    have hscreen0 : ∀ t : ℝ, (collarScreen x (wp t)).2.1 = 0 ∧
        σ * (collarScreen x (wp t)).1 ∈ Icc (31 / 100 : ℝ) (1 / 3) := fun t => by
      simp only [collarScreen, wp, collarDir_apply, hσ]
      cases regionAbove x <;> norm_num [outward]
    have hfine : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (19 / 20 : ℝ) 1 ∧
        ∀ᶠ w in 𝓝 (wp t),
          ((BordismB.cylinderDiffeomorph (atomSurface g).surface
            (S.move (P.map ((doubleCollar hδ hK).faceMap a w)))).1 : ℝ) =
            S.height θ (7 / 8 - (collarScreen x w).2.2 / 2) ∧
          ∀ f : ℝ × ℝ → ℝ × ℝ,
            frameRead N f hc (S.move (P.map ((doubleCollar hδ hK).faceMap a w))) =
            ((f (pagePlace (g + 2) (layerFoot x (collarScreen x w)))).1,
              (f (pagePlace (g + 2) (layerFoot x (collarScreen x w)))).2,
              τ (collarScreen x w).2.2) := by
      filter_upwards [htop] with t ⟨ht, hmap⟩
      obtain ⟨_, _, -, hC, -⟩ := hasFDerivAt_collarScreen x (w := wp t)
        (show (0 : ℝ) ≤ 17 / 20 * (1 - t) by linarith [ht.2])
      exact ⟨ht, (hreading hC.continuousAt hmap (hscreen0 t).1 (hscreen0 t).2).mono
        fun w hw => ⟨hw.2.1, hw.2.2.1⟩⟩
  · have hτc : ContinuousAt τ (-(1 / 4)) := by
      refine (contDiffAt_layerTime hc c hfs.contDiffAt ?_).continuousAt
      norm_num [hone]
    have hlim : Tendsto (fun t : ℝ => τ (collarScreen x (wp t)).2.2) (𝓝[<] 1)
        (𝓝 (τ (-(1 / 4)))) := by
      refine hτc.tendsto.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      have : ContinuousAt (fun t : ℝ => 2 * collarProfile (17 / 20 * (1 - t)) - 1 / 4) 1 := by
        simp only [collarProfile]
        fun_prop (disch := norm_num)
      simpa [ContinuousAt, collarScreen, wp, collarProfile] using this
    have hτ1 : τ (-(1 / 4)) = 1 / 2 + outward c * (1 / 2) := by
      have := (Real.sqrt_pos.2 edge_pos).ne'
      simp only [hτ, layerTime]
      norm_num [hone, hc.one, show sign c = outward c from rfl]
      field_simp
    rw [← hτ1]
    refine hlim.congr' ?_
    filter_upwards [hfine] with t ⟨ht, hread⟩
    rw [LayerSeparation.legView, P.legPlace_of_le a ht.2.le,
      TetraSystem.legPoint_eq_faceMap a (by linarith [ht.1])]
    exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hread.self_of_nhds.2 (R 1))).symm
  · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hfine
    refine ⟨max l (19 / 20), ⟨le_max_right _ _, max_lt hl (by norm_num)⟩, fun t ht => ?_⟩
    obtain ⟨htI, hread⟩ := hsub ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
    obtain ⟨hH, hf⟩ := hread.self_of_nhds
    intro q
    obtain ⟨k, hk, hfoot⟩ :=
      pagePlace_layerFoot_fresh x 0 (2 * collarProfile (17 / 20 * (1 - t)) - 1 / 4)
    have hkpos : 0 < k := by
      rw [hk]
      have := mul_pos (straightScale_pos (g + 2)) (show 0 < slitDir.im / 40 by norm_num [slitDir])
      linarith
    have hat : P.legPlace a t = P.map ((doubleCollar hδ hK).faceMap a (wp t)) :=
      (hplace ⟨by linarith [htI.1], ht.2⟩).self_of_nhds
    refine ⟨?_, k, hkpos, 0, ?_⟩
    · rw [LayerSeparation.legView, hat, hf id]
      simpa [collarScreen, wp, collarDir_apply] using hfoot
    rw [zero_smul, sub_zero]
    have hlt : S.legHeight a t < 1 := by
      rw [LayerSeparation.legHeight, hat, hH]
      refine lt_of_lt_of_eq (hmono ?_) hone
      have : 0 < collarProfile (17 / 20 * (1 - t)) :=
        div_pos (by linarith [ht.2]) (by linarith [ht.2])
      simp only [collarScreen, wp]
      linarith
    obtain ⟨hF, -⟩ := S.contDiffAt_fresh (f := id) (fun _ _ => contDiffAt_id) hc x c
      ⟨by linarith [htI.1], ht.2⟩ hlt
    have hG := hframing htI (hF.differentiableAt (by simp)) (hread.mono fun w hw => hw.2 id)
    refine hG.unique ?_
    set W := 2 * collarProfile (17 / 20 * (1 - t)) - 1 / 4 with hW
    have hconst : ∀ e : ℝ, collarScreen x (e / 2, 0, 17 / 20 * (1 - t)) =
        (σ / 3 + e, -(e / 2), W) := fun e => by
      simp only [collarScreen, collarDir_apply, hσ, hW]
      cases regionAbove x <;> ext <;> simp <;> ring
    have he : ∀ e : ℝ, pagePlace (g + 2) (layerFoot x (σ / 3 + e, -(e / 2), W)) =
        (q.1 + e * k, q.2 + e * (k * frameSlope (g + 2) (regionEmb (reference_le g) (.inl x)))) :=
      fun e => by
        obtain ⟨k', hk', h⟩ := pagePlace_layerFoot_fresh x e W
        rwa [hk', ← hk] at h
    simp only [hconst, id_eq, he]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const k).const_add q.1).prodMk
      ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add q.2).prodMk
        (hasDerivAt_const (0 : ℝ) (τ W)))).congr_deriv (by simp)

end FurtherProofs.Orbifold

end
