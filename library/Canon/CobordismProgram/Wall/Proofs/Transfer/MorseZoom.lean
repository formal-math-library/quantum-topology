import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomLast
import Canon.CobordismProgram.Wall.Proofs.Models.Morse
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseMove

/-!
# The zoom at a Morse centre inside a collar

At a Morse centre on the wall of a collar the zoom keeps its times, frames and labels and gets for
positions the marks of the coordinates on the wall, with the collar coordinate in the first slot.
All stages have a standard collar, the first follows the move and the last is the family across
the wall of the data at zoom factor zero, which are split along the wall.

## Main definitions

* `CobordismProgram.Transfer.wallZoom`: the zoomed patches in the collar.

## Main results

* `isWallPositions_wallZoom`, `isCollarPatches_wallZoom`.
* `labelled_wallMove_zero`, `labelled_wallMove_one`: where the move starts and ends.
* `IsWallCentre.isWallData_zoomData`, `labelled_wallZoom_one`: the end of the zoom.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Patches (padCoords markPoint)
open CobordismGeneral (labelType)
open CobordismGeneral.Sites (evenCoords inclLinear_fst coordinateFrame coordinateTag labelled)
open CobordismGeneral.Generation (Coord IsZoomWindow IsZoomCut zoomPatches zoomDomain zoomPosition
  zoomTag zoomTimes isPlaced_zoomPatches squeezedPatches squeezedMove squeezedTag
  injective_zoomPosition pointBound pointMap coordDomain coordPoint QuadraticData)
open CobordismProgram.Collar (wallCoords IsCollarPatches)
open CobordismProgram.Models (IsWallData wallFactor wallCoeff wallDataPatches)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1)) (k)
  (ρ : Canon.TopologicalSimplex a.len → ℝ)
  (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) (β : Fin m)

/-- The positions of the zoom other than the first. -/
def zoomPositions (_ : Fin 1)
    (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin (2 * (n + 1) + 1 + 1) → ℝ :=
  zoomPosition (n + 1) (q.2.2 : ℝ) (wallMark q.1)

/-- **The zoomed patches in the collar.** -/
abbrev wallZoom : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1) m :=
  wallPatches (zoomPatches σ c k ρ D β) (fun p ↦ collarScale σ c p.1) (zoomPositions (a := a))

variable {σ c k ρ D β}

/-- The first slot of the positions is free. -/
theorem zoomPositions_zero (i : Fin 1)
    (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    zoomPositions i q 0 = 0 := by
  simp [zoomPositions, zoomPosition, evenCoords, padCoords, wallMark_zero]

variable (h : IsWallCentre σ c k) {S : Canon.TopologicalSimplex a.len → ℝ}
  (hw : IsZoomWindow σ c k ρ S D)
include h hw

omit hw in
/-- **The positions of the zoom are positions across the wall.** -/
theorem isWallPositions_wallZoom (hρ : Continuous ρ) :
    IsWallPositions (zoomPatches σ c k ρ D β) (fun p ↦ collarScale σ c p.1)
      (zoomPositions (a := a)) := by
  have hsm : ∀ i, IsSmoothAlongFibres (zoomPositions (n := n) (a := a) i) univ := fun i ↦
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (n + 1) × ℝ ↦ zoomPosition (n + 1) z.2 (wallMark z.1))
      (by
        have := contDiff_wallMark (n := n)
        simp only [zoomPosition, add_apply, smul_apply]
        fun_prop)
      (φ := fun p : Canon.TopologicalSimplex a.len × unitInterval ↦ (p.2 : ℝ)) (by fun_prop) _
  refine
    { pos := fun p ↦ h.collarScale_pos p.1
      continuous := h.continuous_collarScale.comp continuous_fst
      apply_zero := fun i q _ ↦ zoomPositions_zero i q
      smooth := fun i ↦ (hsm i).mono (subset_univ _)
      bounded := fun i ↦ ?_
      bounded_last := fun i ↦ ?_
      inj := fun {p i i' u u'} _ _ e hN _ ↦ ⟨Subsingleton.elim (α := Fin 1) i i',
        eq_of_wallMark_eq (injective_zoomPosition (n + 1) (p.2 : ℝ) e) hN⟩
      immersive := fun i q hq v hv hN _ ↦ ?_ }
  · refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) ((0 : ℕ) + Real.pi))).image
        (f := fun z : ℝ × (Fin (n + 1 + 1) → ℝ) ↦ zoomPosition (n + 1) z.1 z.2)
          (by simp only [zoomPosition, add_apply, smul_apply]; fun_prop)).isBounded.subset ?_
    rintro _ ⟨q, -, rfl⟩
    exact ⟨((q.2.2 : ℝ), wallMark q.1),
      ⟨q.2.2.2, mem_closedBall_zero_iff.2 (Patches.norm_markPoint_le 0 _)⟩, rfl⟩
  · obtain ⟨C, hC⟩ := (isCompact_range h.continuous_collarScale).isBounded.exists_norm_le
    obtain ⟨R, hR⟩ := (isCompact_range hρ).isBounded.exists_norm_le
    refine ⟨C * R, fun q hq ↦ ?_⟩
    rw [abs_mul]
    refine mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hC _ (mem_range_self _))) ?_
      (abs_nonneg _) ((norm_nonneg _).trans (hC _ (mem_range_self q.2.1)))
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm q.1 _)).trans (hq.1.le.trans
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hR _ (mem_range_self _)))))
  · refine eq_zero_of_fderiv_wallMark (u := q.1) (injective_zoomPosition (n + 1) (q.2.2 : ℝ) ?_) hN
    have hd : HasFDerivAt (fun x ↦ zoomPositions i (x, q.2))
        ((zoomPosition (n + 1) (q.2.2 : ℝ)).comp (fderiv ℝ wallMark q.1)) q.1 :=
      (zoomPosition (n + 1) (q.2.2 : ℝ)).hasFDerivAt.comp q.1
        ((contDiff_wallMark (n := n)).differentiable (by simp) q.1).hasFDerivAt
    rw [map_zero]
    refine Eq.trans ?_ hv
    exact (DFunLike.congr_fun hd.fderiv v).symm

/-- **All stages of the zoom have a standard collar.** -/
theorem isCollarPatches_wallZoom (hρ : Continuous ρ) :
    IsCollarPatches (wallZoom σ c k ρ D β) fun p ↦ collarScale σ c p.1 := by
  have hr : ∀ t : unitInterval, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have h0' : ∀ {q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)},
      q.1 (Fin.last n) = 0 → ((1 - (q.2.2 : ℝ)) • q.1) (Fin.last n) = 0 := fun e ↦ by simp [e]
  refine (isWallPositions_wallZoom h hρ).isCollarPatches
    (isPlaced_zoomPatches h.hasMorseCentre hw hρ) (fun i q hq h0 ↦ ?_)
    (fun i q hq h0 j ↦ h.coordinateFrame_tangent (q := ((1 - (q.2.2 : ℝ)) • q.1, q.2.1))
      (hw.smul_mem hq.1.le (hr q.2.2)) (h0' h0) j)
    fun i q hq h0 ↦ h.coordinateFrame_normal (q := ((1 - (q.2.2 : ℝ)) • q.1, q.2.1))
      (hw.smul_mem hq.1.le (hr q.2.2)) (h0' h0)
  have hπ : Continuous fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      ((q.1, q.2.1, 1 - (q.2.2 : ℝ)) :
        Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) := by fun_prop
  filter_upwards [(hπ.tendsto q).eventually (h.zoomTimes_product
    (q := (q.1, q.2.1, 1 - (q.2.2 : ℝ))) (hw.smul_mem hq.1.le (hr q.2.2)) h0)] with q' hq'
  exact ⟨by simp only [zoomPositions, wallMark_wallCoords], hq'⟩

omit hw

/-- The data at zoom factor zero read the square of the length of the normal vector. -/
theorem IsWallCentre.wallCoeff_zoomData (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀)
    (s : Canon.TopologicalSimplex a.len) :
    wallCoeff (h.hasMorseCentre.zoomData D) s = collarScale σ c s ^ 2 := by
  change (2⁻¹ : ℝ) * fibreDeriv (fibreDeriv (CobordismGeneral.Generation.heightAt σ c)) (0, s)
    (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) = _
  rw [(h.fibreDeriv_heightAt_last s _).1, Pi.single_eq_same]
  ring

/-- **The data at zoom factor zero are split along the wall.** -/
theorem IsWallCentre.isWallData_zoomData (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) :
    IsWallData (h.hasMorseCentre.zoomData D) where
  rows_single s := by
    funext j
    rw [h.hasMorseCentre.rows_zoomData, h.fibreDeriv_lowerAt_last]
    simp
  form_left s v := by
    rw [h.wallCoeff_zoomData]
    change (2⁻¹ : ℝ) * fibreDeriv (fibreDeriv (CobordismGeneral.Generation.heightAt σ c)) (0, s)
      (Pi.single (Fin.last n) 1) v = _
    rw [(h.fibreDeriv_heightAt_last s v).2]
    ring
  form_right s v := by
    rw [h.wallCoeff_zoomData]
    change (2⁻¹ : ℝ) * fibreDeriv (fibreDeriv (CobordismGeneral.Generation.heightAt σ c)) (0, s)
      v (Pi.single (Fin.last n) 1) = _
    rw [(h.fibreDeriv_heightAt_last s v).1]
    ring
  coeff_pos s := by
    rw [h.wallCoeff_zoomData]
    exact pow_pos (h.collarScale_pos s) 2

/-- So its first position is the multiple by that length. -/
theorem IsWallCentre.wallFactor_zoomData (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀)
    (s : Canon.TopologicalSimplex a.len) :
    wallFactor (h.hasMorseCentre.zoomData D) s = collarScale σ c s := by
  change Real.sqrt (wallCoeff (h.hasMorseCentre.zoomData D) s) = _
  rw [h.wallCoeff_zoomData, Real.sqrt_sq (h.collarScale_pos s).le]

section Ends

variable {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  (hτ : IsZoomCut σ c ρ D β τ) (hρ : Continuous ρ)
include hτ hρ

/-- **The move starts at the squeezed family.** -/
theorem labelled_wallMove_zero
    (hM : (wallMove σ c ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩)) :
    labelled hM h.isPatchedAround.continuousOn_squeezedTag
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ := by
  have hσ := h.isPatchedAround
  refine Eq.trans ?_ (hτ.labelled_squeezedMove_zero hσ hρ)
  refine (CobordismGeneral.Sites.labelled_congr_point (hτ.isPlaced_squeezedMove hσ hρ).1
    hσ.continuousOn_squeezedTag _ hM hσ.continuousOn_squeezedTag _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ _ _ ↦ Iff.rfl) rfl (fun i u s hu ↦ ?_) (fun i u s _ ↦ rfl) fun i u s _ ↦ rfl).symm
  refine (point_wallMove_zero h i hu.1).trans (Eq.trans ?_
    (CobordismGeneral.Sites.point_moved_zero (squeezedPatches σ c ρ D β)
      (fun _ q ↦ coordinateFrame σ (pointMap σ c) (q.1, q.2.1)) i u s).symm)
  exact (CobordismGeneral.Generation.inclLinear_projLinear_pointBound
    (hσ.coordPoint_spec hu.1).1).symm

omit hτ hρ in
/-- **The move ends where the zoom starts.** -/
theorem labelled_wallMove_one {hw : IsZoomWindow σ c k ρ S D}
    (hM : (wallMove σ c ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    (hZ : (wallZoom σ c k ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    {b : SimplexCategory} (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    labelled hM h.isPatchedAround.continuousOn_squeezedTag
        (g.prodMk (ContinuousMap.const _ 1)) =
      labelled hZ (hw.continuousOn_zoomTag (β := β) h.hasMorseCentre)
        (g.prodMk (ContinuousMap.const _ 0)) := by
  have hσ := h.isPatchedAround
  have hcrit := h.hasMorseCentre.isRowCriticalFamily.critical
  have h0 : 1 - ((0 : unitInterval) : ℝ) = 1 := by simp
  refine CobordismGeneral.Sites.labelled_congr_point _ _ _ _ _ _ (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u s ↦ ?_) rfl (fun i u s hu ↦ ?_) (fun i u s hu ↦ ?_) fun i u s hu ↦ ?_
  · change (‖u‖ < ρ (g s) ∧ zoomTimes σ c k (u, g s, 1 - ((0 : unitInterval) : ℝ)) ∈ D.span (g s)) ↔
      ((u, g s) ∈ coordDomain σ c ∧ ‖u‖ < ρ (g s) ∧ (coordPoint σ c (u, g s)).2 ∈ D.span (g s))
    rw [h0]
    refine ⟨fun ⟨hu, hs⟩ ↦ ?_, fun ⟨hd, hu, hs⟩ ↦ ⟨hu, by rwa [hσ.zoomTimes_one hcrit hd]⟩⟩
    have hd : (u, g s) ∈ coordDomain σ c := by
      simpa using hw.smul_mem (r := 1) hu.le ⟨zero_le_one, le_rfl⟩
    exact ⟨hd, hu, by rwa [← hσ.zoomTimes_one hcrit hd]⟩
  · change (wallZoom σ c k ρ D β).point i (u, g s, 0) = (wallMove σ c ρ D β).point i (u, g s, 1)
    rw [point_wallMove_one i u (g s)]
    change inclLinear (n + 1) _ (wallPosition _ _ _, zoomTimes σ c k
      (u, g s, 1 - ((0 : unitInterval) : ℝ))) = _
    rw [h0, hσ.zoomTimes_one hcrit (w := u) (s := g s) hu.1, inclLinear_wallPosition]
    refine congrArg (· + _) (congrArg (inclLinear (n + 1) (2 * (n + 1 + 1))) (Prod.ext ?_ rfl))
    simp [zoomPositions, zoomPosition]
  · change coordinateFrame σ (pointMap σ c) ((1 - ((0 : unitInterval) : ℝ)) • u, g s) = _
    rw [h0, one_smul]
    rfl
  · change coordinateTag σ (pointMap σ c) _ ((1 - ((0 : unitInterval) : ℝ)) • u, g s) = _
    rw [h0, one_smul]
    rfl

omit hτ hρ in
/-- **The zoom ends at the family of the data across the wall.** -/
theorem labelled_wallZoom_one {hw : IsZoomWindow σ c k ρ S D}
    {θ : ∀ r, Fin (k₀ r + 1) →o Fin 2} (hX : (h.hasMorseCentre.zoomData D).IsAdmissible θ)
    (hZ : (wallZoom σ c k ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
    {b : SimplexCategory} (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    labelled hZ (hw.continuousOn_zoomTag (β := β) h.hasMorseCentre)
        (g.prodMk (ContinuousMap.const _ 1)) =
      (h.isWallData_zoomData D).family hX β g := by
  have h1 : 1 - ((1 : unitInterval) : ℝ) = 0 := by simp
  refine CobordismGeneral.Sites.labelled_congr_point _ _ _
    ((h.isWallData_zoomData D).isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u s ↦ ?_) rfl (fun i u s _ ↦ ?_) (fun i u s _ ↦ ?_) fun i u s _ ↦ ?_
  · change (h.hasMorseCentre.zoomData D).times (u, g s) ∈ D.span (g s) ↔
      ‖u‖ < ρ (g s) ∧ zoomTimes σ c k (u, g s, 1 - ((1 : unitInterval) : ℝ)) ∈ D.span (g s)
    rw [h1, h.hasMorseCentre.zoomTimes_zero (D := D)]
    exact ⟨fun hq ↦ ⟨hw.norm_lt_zoomData h.hasMorseCentre (q := (u, g s)) hq, hq⟩, And.right⟩
  · change inclLinear (n + 1) (n + 1 + 1) (wallPosition _ _ (u, g s), _) =
      inclLinear (n + 1) (2 * (n + 1) + 1 + 1) (wallPosition _ _ _,
        zoomTimes σ c k (u, g s, 1 - ((1 : unitInterval) : ℝ)))
    rw [h1, h.hasMorseCentre.zoomTimes_zero (D := D), inclLinear_wallPosition,
      inclLinear_wallPosition]
    congr 1
    · rw [← Patches.inclLinear_padCoords (K := 2 * (n + 1) + 1 + 1)
        (show n + 1 + 1 ≤ 2 * (n + 1) + 1 + 1 by omega)]
      simp [zoomPositions, zoomPosition]
      rfl
    · simp [h.wallFactor_zoomData D]
  · change (fun j ↦ Pi.single j 1) = coordinateFrame σ (pointMap σ c)
      ((1 - ((1 : unitInterval) : ℝ)) • u, g s)
    rw [h1, zero_smul, (h.isPatchedAround.coordinateFrame_zero (g s)).1]
  · change (CobordismGeneral.Generation.pointValue σ c (g s)).2 = coordinateTag σ (pointMap σ c) _
      ((1 - ((1 : unitInterval) : ℝ)) • u, g s)
    rw [h1, zero_smul, (h.isPatchedAround.coordinateFrame_zero (g s)).2]

end Ends

end CobordismProgram.Transfer
