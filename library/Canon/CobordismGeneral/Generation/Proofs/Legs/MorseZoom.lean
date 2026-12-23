import Canon.CobordismGeneral.Generation.Proofs.Forms.PatchCharts
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseBound
import Canon.CobordismGeneral.Generation.Proofs.Legs.ZoomPosition
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# Zooming a squeezed family at its Morse centre

Over intervals which may be zoomed the vectors in the ball of the scale carry, for each factor,
the times rescaled about those of the centre: the rows and the last time by their zooms, the
untimed times read at the rescaled vector.  With positions moving from the even to the first
coordinates and the frames read at the rescaled vectors these are placed patches, for all factors
from one to zero: the cuts of the untimed directions are those of the family, those of the timed
ones miss the critical values of the last time on the rows, and the centre is the only critical
point.

## Main definitions

* `CobordismGeneral.Generation.zoomTimes`, `zoomDomain`, `zoomPatches`: the zoomed patches.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.zoomTimes_one`: at one the times are those of the
  points.
* `CobordismGeneral.Generation.isPlaced_zoomPatches`: they are placed.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo (zoom sq_mul_zoom_of_mem isSmoothAlongFibres_zoom_of_mem)
open CobordismLow.Patches (markPoint padCoords)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame evenCoords)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Ambient (n + 1)) (k : ℕ)

/-- The times rescaled about the centre by a factor. -/
def zoomTimes (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) : Coord (n + 1) :=
  Fin.lastCases ((c q.2.1).2 (Fin.last n) + zoom (heightAt σ c) q) fun j ↦
    if h : morseStart n k ≤ (j : ℕ) then
      (c q.2.1).2 j.castSucc + rowZoom (timedAt σ c k) q ⟨j, h⟩
    else (c q.2.1).2 j.castSucc + lowerAt σ c (q.2.2 • q.1, q.2.1) j

variable (ρ : Canon.TopologicalSimplex a.len → ℝ)
  (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) (β : Fin m)

/-- The vectors in the ball of the scale with zoomed times over the span, at the factor of a
stage. -/
def zoomDomain : Set (Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :=
  {q | ‖q.1‖ < ρ q.2.1 ∧ zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)) ∈ D.span q.2.1}

/-- The zoomed patches. -/
abbrev zoomPatches : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1) m where
  num := 1
  coords := 2 * (n + 1 + 1)
  label _ := β
  dom _ := zoomDomain σ c k ρ D
  param _ q := (zoomPosition (n + 1) (q.2.2 : ℝ) (markPoint 0 q.1),
    zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)))
  frame _ q := coordinateFrame σ (pointMap σ c) ((1 - (q.2.2 : ℝ)) • q.1, q.2.1)

variable {σ c k ρ D β}

/-- The zoomed last time. -/
theorem zoomTimes_last (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) :
    zoomTimes σ c k q (Fin.last n) = (c q.2.1).2 (Fin.last n) + zoom (heightAt σ c) q := by
  simp [zoomTimes]

/-- A zoomed time of a row. -/
theorem zoomTimes_timed (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ))
    (i : TimedDir n k) : zoomTimes σ c k q i.1.castSucc =
      (c q.2.1).2 i.1.castSucc + rowZoom (timedAt σ c k) q i := by
  simp [zoomTimes, dif_pos i.2]

/-- A zoomed untimed time. -/
theorem zoomTimes_untimed (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) {j : Fin n}
    (hj : (j : ℕ) < morseStart n k) : zoomTimes σ c k q j.castSucc =
      (c q.2.1).2 j.castSucc + lowerAt σ c (q.2.2 • q.1, q.2.1) j := by
  simp [zoomTimes, hj.not_ge]

/-- **At one the zoomed times are those of the points.** -/
theorem IsPatchedAround.zoomTimes_one (hσ : IsPatchedAround σ c)
    (hc : ∀ s, fibreDeriv (heightAt σ c) (0, s) = 0) {w : Coord (n + 1)}
    {s : Canon.TopologicalSimplex a.len} (hw : (w, s) ∈ coordDomain σ c) :
    zoomTimes σ c k (w, s, 1) = (coordPoint σ c (w, s)).2 := by
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, ((1 * u) • w, s) ∈ coordDomain σ c := fun u hu ↦ by
    rw [one_mul]
    exact smul_mem_coordDomain hw (by rw [abs_of_nonneg hu.1]; exact hu.2)
  refine funext fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r
  · have h := sq_mul_zoom_of_mem hσ.isOpen_coordDomain hσ.isSmoothAlongFibres_heightAt (hc s) hseg
    rw [one_pow, one_mul, one_smul, hσ.heightAt_zero, sub_zero] at h
    rw [zoomTimes_last, h]
    exact add_sub_cancel _ _
  · rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · rw [zoomTimes_untimed _ hj, one_smul]
      exact add_sub_cancel _ _
    · have h := smul_rowZoom hσ.isOpen_coordDomain (hσ.isSmoothAlongFibres_timedAt k) hseg
      rw [one_smul, one_smul,
        show timedAt σ c k (0, s) = 0 from funext fun i ↦ congrFun (hσ.lowerAt_zero s) i,
        sub_zero] at h
      rw [zoomTimes_timed _ ⟨j, hj⟩, h]
      exact add_sub_cancel _ _

/-- The zoomed times are smooth along fibres where the rescaled vector is in the coordinates. -/
theorem IsPatchedAround.isSmoothAlongFibres_zoomTimes (hσ : IsPatchedAround σ c) :
    IsSmoothAlongFibres (zoomTimes σ c k) {q | (q.2.2 • q.1, q.2.1) ∈ coordDomain σ c} := by
  have hD := hσ.isOpen_coordDomain
  have hstar : ∀ q ∈ coordDomain σ c, ∀ u ∈ Icc (0 : ℝ) 1, (u • q.1, q.2) ∈ coordDomain σ c :=
    fun q hq u hu ↦ smul_mem_coordDomain hq (by rw [abs_of_nonneg hu.1]; exact hu.2)
  set U : Set (Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) :=
    {q | (q.2.2 • q.1, q.2.1) ∈ coordDomain σ c}
  have hc : ∀ r, IsSmoothAlongFibres
      (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ) ↦ (c q.2.1).2 r) U := fun r ↦
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (n + 1) × ℝ ↦ z.2) contDiff_snd
      (φ := fun p : Canon.TopologicalSimplex a.len × ℝ ↦ (c p.1).2 r)
      ((continuous_apply r).comp (continuous_snd.comp (hσ.continuous.comp continuous_fst))) _
  refine IsSmoothAlongFibres.pi fun r ↦ ?_
  have hU : IsOpen U := hD.preimage (by fun_prop)
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · exact ((hc _).add
      (isSmoothAlongFibres_zoom_of_mem hD hσ.isSmoothAlongFibres_heightAt hstar)).congr hU
        fun q _ ↦ zoomTimes_last q
  · rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · have hs : IsSmoothAlongFibres
          (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ) ↦ q.2.2 • q.1) univ :=
        IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (n + 1) × ℝ ↦ z.2 • z.1)
          (contDiff_snd.smul contDiff_fst) continuous_snd univ
      have hl : IsSmoothAlongFibres (fun q : Coord (n + 1) ×
          (Canon.TopologicalSimplex a.len × ℝ) ↦ lowerAt σ c (q.2.2 • q.1, q.2.1) j) U :=
        ((hσ.isSmoothAlongFibres_lowerAt.comp_left (ContinuousLinearMap.proj (R := ℝ) j)).pullback
          (g := Prod.fst) continuous_fst).comp (hs.mono (subset_univ _)) hU
            (hD.preimage (by fun_prop)) fun _ hq ↦ hq
      exact ((hc _).add hl).congr hU fun q _ ↦ zoomTimes_untimed q hj
    · exact ((hc _).add ((isSmoothAlongFibres_rowZoom hD hstar
        (hσ.isSmoothAlongFibres_timedAt k)).comp_left
          (ContinuousLinearMap.proj (R := ℝ) (⟨j, hj⟩ : TimedDir n k)))).congr hU
        fun q _ ↦ zoomTimes_timed q ⟨j, hj⟩

section Derivative

variable (h : HasMorseCentre σ c k) {w : Coord (n + 1)} {s : Canon.TopologicalSimplex a.len}
  {r : ℝ} (hq : (r • w, s) ∈ coordDomain σ c) (v : Coord (n + 1))
include h hq

/-- The derivative of the zoomed last time. -/
theorem HasMorseCentre.fibreDeriv_zoomTimes_last :
    fibreDeriv (zoomTimes σ c k) (w, s, r) v (Fin.last n) =
      fibreDeriv (zoom (heightAt σ c)) (w, s, r) v := by
  have hσ := h.isPatchedAround
  have h₁ := (hasFDerivAt_pi'.1
    ((hσ.isSmoothAlongFibres_zoomTimes (k := k)).hasFDerivAt (q := (w, s, r)) hq)) (Fin.last n)
  have h₂ : HasFDerivAt (fun x ↦ zoom (heightAt σ c) (x, s, r))
      (fibreDeriv (zoom (heightAt σ c)) (w, s, r)) w :=
    (isSmoothAlongFibres_zoom_of_mem h.isRowCriticalFamily.isOpen hσ.isSmoothAlongFibres_heightAt
      h.isRowCriticalFamily.star).hasFDerivAt (q := (w, s, r)) hq
  exact DFunLike.congr_fun (h₁.unique ((h₂.const_add ((c s).2 (Fin.last n))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ zoomTimes_last (x, s, r)))) v

/-- The derivative of a zoomed time of a row. -/
theorem HasMorseCentre.fibreDeriv_zoomTimes_timed (i : TimedDir n k) :
    fibreDeriv (zoomTimes σ c k) (w, s, r) v i.1.castSucc =
      fibreDeriv (timedAt σ c k) (r • w, s) v i := by
  have hσ := h.isPatchedAround
  have hrow := h.isRowCriticalFamily
  have h₁ := (hasFDerivAt_pi'.1
    ((hσ.isSmoothAlongFibres_zoomTimes (k := k)).hasFDerivAt (q := (w, s, r)) hq)) i.1.castSucc
  have h₂ : HasFDerivAt (fun x ↦ rowZoom (timedAt σ c k) (x, s, r))
      (fibreDeriv (rowZoom (timedAt σ c k)) (w, s, r)) w :=
    (isSmoothAlongFibres_rowZoom hrow.isOpen hrow.star hrow.smooth_rows).hasFDerivAt
      (q := (w, s, r)) hq
  rw [fibreDeriv_rowZoom hrow.isOpen hrow.star hrow.smooth_rows hq] at h₂
  exact DFunLike.congr_fun (h₁.unique (((hasFDerivAt_pi'.1 h₂ i).const_add
    ((c s).2 i.1.castSucc)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ zoomTimes_timed (x, s, r) i))) v

/-- The derivative of a zoomed untimed time. -/
theorem HasMorseCentre.fibreDeriv_zoomTimes_untimed {j : Fin n} (hj : (j : ℕ) < morseStart n k) :
    fibreDeriv (zoomTimes σ c k) (w, s, r) v j.castSucc =
      r * fibreDeriv (lowerAt σ c) (r • w, s) v j := by
  have hσ := h.isPatchedAround
  have h₁ := (hasFDerivAt_pi'.1
    ((hσ.isSmoothAlongFibres_zoomTimes (k := k)).hasFDerivAt (q := (w, s, r)) hq)) j.castSucc
  have h₂ := (hasFDerivAt_pi'.1 (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt
    (q := (r • w, s)) hq) j).comp w ((hasFDerivAt_id w).const_smul r)
  have e := DFunLike.congr_fun (h₁.unique ((h₂.const_add ((c s).2 j.castSucc)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ zoomTimes_untimed (x, s, r) hj))) v
  refine e.trans ?_
  simp

end Derivative

/-- The times of the derivative of the patch of points. -/
theorem IsPatchedAround.fibreDeriv_pointMap_snd (hσ : IsPatchedAround σ c) {W}
    (hW : IsPatchOf σ.family.total W (coordDomain σ c) (pointMap σ c))
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ c)
    (v : Coord (n + 1)) :
    (fibreDeriv (pointMap σ c) q v).2 =
      Fin.snoc (fibreDeriv (lowerAt σ c) q v) (fibreDeriv (heightAt σ c) q v) := by
  have h₁ := hasFDerivAt_pi'.1 (hW.smooth.hasFDerivAt hq).snd
  funext r
  refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · rw [Fin.snoc_last]
    exact DFunLike.congr_fun (((h₁ (Fin.last n)).sub_const ((c q.2).2 (Fin.last n))).unique
      (hσ.isSmoothAlongFibres_heightAt.hasFDerivAt hq)) v
  · rw [Fin.snoc_castSucc]
    exact DFunLike.congr_fun (((h₁ j.castSucc).sub_const ((c q.2).2 j.castSucc)).unique
      ((hasFDerivAt_pi'.1 (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt hq)) j)) v

variable (h : HasMorseCentre σ c k) {S : Canon.TopologicalSimplex a.len → ℝ}
  (hw : IsZoomWindow σ c k ρ S D)

include hw in
/-- Rescaled vectors of the ball are in the coordinates. -/
theorem IsZoomWindow.smul_mem {w : Coord (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (hle : ‖w‖ ≤ ρ s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (r • w, s) ∈ coordDomain σ c :=
  ((hw.scale s).mem_and_surjective hr hle).1

include hw in
/-- No zoomed times on the rim of the ball are over the span. -/
theorem IsZoomWindow.norm_lt_of_span {w : Coord (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (hle : ‖w‖ ≤ ρ s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hspan : zoomTimes σ c k (w, s, r) ∈ D.span s) : ‖w‖ < ρ s := by
  refine lt_of_le_of_ne hle fun e ↦ (hw.scale s).not_confined hr e ⟨?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) (hw.nonneg s))).2 fun i ↦ ?_
    simpa [zoomTimes_timed, Real.norm_eq_abs] using hw.rows_le s _ hspan i
  · have h₁ := hw.window_le s _ hspan
    rw [zoomTimes_last, add_sub_cancel_left] at h₁
    refine le_trans ?_ h₁
    unfold kernelSign
    split_ifs <;> simp [le_abs_self, neg_le_abs]

include h hw in
/-- An untimed cut of the zoomed patches is regular: the family is submersive at the rescaled
point. -/
theorem IsZoomWindow.exists_fibreDeriv_zoomTimes_eq_untimed {w : Coord (n + 1)}
    {s : Canon.TopologicalSimplex a.len} {r : ℝ} (hle : ‖w‖ ≤ ρ s) (hr : r ∈ Icc (0 : ℝ) 1)
    {d : Fin n} (hd : (d : ℕ) < morseStart n k) {j : Fin (k₀ d.castSucc + 1)}
    (hj : zoomTimes σ c k (w, s, r) d.castSucc ∈
      Icc (D.lo d.castSucc j s) (D.hi d.castSucc j s)) (y : Coord (n + 1)) :
    ∃ v, ∀ d', d.castSucc ≤ d' → fibreDeriv (zoomTimes σ c k) (w, s, r) v d' = y d' := by
  have hσ := h.isPatchedAround
  have hrow := h.isRowCriticalFamily
  have hq := hw.smul_mem hle hr
  have hr0 : r ≠ 0 := fun e ↦ by
    refine hw.centre_notMem s d.castSucc j ?_
    rw [zoomTimes_untimed _ hd] at hj
    simpa [e, hσ.lowerAt_zero] using hj
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  rw [zoomTimes_untimed _ hd, (hw.untimed s _ j (by simpa using hd)).1,
    (hw.untimed s _ j (by simpa using hd)).2] at hj
  have hin := (hW.mem_inter hq).2
  obtain ⟨e, he, hev⟩ := σ.family.isBordismFamily_total.submersive _ hin d.castSucc j
    (by
      rw [inclPoint_eq]
      change (pointMap σ c (r • w, s)).2 d.castSucc ∈ _
      convert hj using 1
      exact (add_sub_cancel _ _).symm)
    (Fin.snoc (fun i ↦ if (i : ℕ) < morseStart n k then y i.castSucc / r else y i.castSucc)
      (r * y (Fin.last n)))
  rw [hW.verticalTangent_eq hq] at he
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := he
  refine ⟨v, fun d' hd' ↦ ?_⟩
  have hv := hev d' hd'
  change (fibreDeriv (pointMap σ c) (r • w, s) v).2 d' = _ at hv
  rw [hσ.fibreDeriv_pointMap_snd hW hq] at hv
  induction d' using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last] at hv
    rw [h.fibreDeriv_zoomTimes_last hq,
      fibreDeriv_zoom hrow.isOpen hrow.star hrow.smooth (hrow.critical s) hr0 hq, smul_apply, hv,
      smul_eq_mul, inv_mul_cancel_left₀ hr0]
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hv
    rcases lt_or_ge (i : ℕ) (morseStart n k) with hi | hi
    · rw [if_pos hi] at hv
      rw [h.fibreDeriv_zoomTimes_untimed hq v hi, hv, mul_div_cancel₀ _ hr0]
    · rw [if_neg hi.not_gt] at hv
      rw [h.fibreDeriv_zoomTimes_timed hq v ⟨i, hi⟩, ← hv]
      exact (congrFun (DFunLike.congr_fun ((hσ.isSmoothAlongFibres_timedAt k).hasFDerivAt
        (q := (r • w, s)) hq |>.unique (hasFDerivAt_pi.2 fun i' ↦
          (hasFDerivAt_pi'.1 (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt
            (q := (r • w, s)) hq)) i'.1)) v) ⟨i, hi⟩ :)

include h hw in
/-- **The cuts of the zoomed patches are regular.** -/
theorem IsZoomWindow.exists_fibreDeriv_zoomTimes_eq {w : Coord (n + 1)}
    {s : Canon.TopologicalSimplex a.len} {r : ℝ} (hle : ‖w‖ ≤ ρ s) (hr : r ∈ Icc (0 : ℝ) 1)
    (hspan : zoomTimes σ c k (w, s, r) ∈ D.span s) {d : Fin (n + 1)} {j : Fin (k₀ d + 1)}
    (hj : zoomTimes σ c k (w, s, r) d ∈ Icc (D.lo d j s) (D.hi d j s)) (y : Coord (n + 1)) :
    ∃ v, ∀ d', d ≤ d' → fibreDeriv (zoomTimes σ c k) (w, s, r) v d' = y d' := by
  have hrow := h.isRowCriticalFamily
  have hq := hw.smul_mem hle hr
  obtain ⟨hlast, htimed⟩ : (∀ v, fibreDeriv (zoomTimes σ c k) (w, s, r) v (Fin.last n) =
      fibreDeriv (zoom (heightAt σ c)) (w, s, r) v) ∧ ∀ v (i : TimedDir n k),
      fibreDeriv (zoomTimes σ c k) (w, s, r) v i.1.castSucc =
        fibreDeriv (timedAt σ c k) (r • w, s) v i :=
    ⟨h.fibreDeriv_zoomTimes_last hq, h.fibreDeriv_zoomTimes_timed hq⟩
  induction d using Fin.lastCases with
  | last =>
    have hw0 : w ≠ 0 := fun e ↦ by
      subst e
      refine hw.centre_notMem s (Fin.last n) j ?_
      simpa [zoomTimes_last, zoom] using hj
    obtain ⟨v, hv⟩ : ∃ v, fibreDeriv (zoom (heightAt σ c)) (w, s, r) v ≠ 0 := by
      by_contra! hall
      exact hrow.fibreDeriv_zoom_ne_zero (hw.scale s) hr hle hw0 (ContinuousLinearMap.ext hall)
    refine ⟨(y (Fin.last n) / fibreDeriv (zoom (heightAt σ c)) (w, s, r) v) • v, fun d' hd ↦ ?_⟩
    obtain rfl := le_antisymm (Fin.le_last d') hd
    rw [hlast, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  | cast d =>
    rcases lt_or_ge (d : ℕ) (morseStart n k) with hd | hd
    · exact hw.exists_fibreDeriv_zoomTimes_eq_untimed h hle hr hd hj y
    · -- a timed cut misses the critical values on the rows
      set i : TimedDir n k := ⟨d, hd⟩
      change zoomTimes σ c k (w, s, r) i.1.castSucc ∈
        Icc (D.lo i.1.castSucc j s) (D.hi i.1.castSucc j s) at hj
      rw [zoomTimes_timed] at hj
      have hnar := hw.narrow s _ hspan i j _ hj
      rw [zoomTimes_last, add_sub_cancel_left, add_sub_cancel_left] at hnar
      have hw0 : w ≠ 0 := fun e ↦ by
        subst e
        refine hw.centre_notMem s i.1.castSucc j ?_
        simpa [rowZoom] using hj
      have hsur : Surjective ((fibreDeriv (timedAt σ c k) (r • w, s)).prod
          (fibreDeriv (zoom (heightAt σ c)) (w, s, r))) := by
        by_contra hns
        have hlt := hrow.strip_lt (hw.scale s) hr hle hw0 hns
        refine (hlt.trans_le hnar).not_ge (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hw.scale s).1.le (hw.nonneg s)))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (norm_le_pi_norm (rowZoom (timedAt σ c k) (w, s, r)) i) 2
      obtain ⟨v, hv⟩ := hsur (fun i' ↦ y i'.1.castSucc, y (Fin.last n))
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv
      refine ⟨v, fun d' hd' ↦ ?_⟩
      induction d' using Fin.lastCases with
      | last => rw [hlast, hv.2]
      | cast i' =>
        have hi' : morseStart n k ≤ (i' : ℕ) :=
          hd.trans (Fin.castSucc_le_castSucc_iff.1 hd')
        rw [htimed v ⟨i', hi'⟩, hv.1]

include h hw in
/-- The zoomed patches are proper. -/
theorem isCompact_zoomDomain_over (hρ : Continuous ρ)
    {K : Set (Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval))} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, q.1 ∈ D.span q.2.1) :
    IsCompact {q | q ∈ zoomDomain σ c k ρ D ∧
      (zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)), q.2) ∈ K} := by
  have hσ := h.isPatchedAround
  have hr : ∀ t : unitInterval, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have hT : IsSmoothAlongFibres
      (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)))
      {q | ((1 - (q.2.2 : ℝ)) • q.1, q.2.1) ∈ coordDomain σ c} :=
    (hσ.isSmoothAlongFibres_zoomTimes (k := k)).pullback
      (by fun_prop : Continuous fun p : Canon.TopologicalSimplex a.len × unitInterval ↦
        (p.1, 1 - (p.2 : ℝ)))
  have hC : IsCompact ((fun z : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      (ρ z.2.1 • z.1, z.2)) ''
      (closedBall 0 1 ×ˢ (Prod.snd '' K))) :=
    ((isCompact_closedBall _ _).prod (hK.image continuous_snd)).image
      (((hρ.comp (by fun_prop)).smul continuous_fst).prodMk continuous_snd)
  have hball : ∀ z ∈ (fun z : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      (ρ z.2.1 • z.1, z.2)) ''
      (closedBall 0 1 ×ˢ (Prod.snd '' K)), ‖z.1‖ ≤ ρ z.2.1 := by
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (hw.scale z.2.1).1.le]
    exact mul_le_of_le_one_right (hw.scale z.2.1).1.le (mem_closedBall_zero_iff.1 hz)
  have hcont : ContinuousOn
    (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      (zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)), q.2))
      ((fun z : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        (ρ z.2.1 • z.1, z.2)) ''
        (closedBall 0 1 ×ˢ (Prod.snd '' K))) :=
    (hT.continuousOn.mono fun q hq ↦ hw.smul_mem (hball q hq) (hr q.2.2)).prodMk
      continuousOn_snd
  refine hC.of_isClosed_subset ?_ fun q hq ↦ ⟨((ρ q.2.1)⁻¹ • q.1, q.2),
    ⟨?_, ⟨_, hq.2, rfl⟩⟩, Prod.ext (smul_inv_smul₀ (hw.scale q.2.1).1.ne' q.1) rfl⟩
  · convert hcont.preimage_isClosed_of_isClosed hC.isClosed hK.isClosed using 1
    ext q
    refine ⟨fun ⟨hq, hqK⟩ ↦ ⟨⟨((ρ q.2.1)⁻¹ • q.1, q.2), ⟨?_, ⟨_, hqK, rfl⟩⟩,
        Prod.ext (smul_inv_smul₀ (hw.scale q.2.1).1.ne' q.1) rfl⟩, hqK⟩,
      fun ⟨hq, hqK⟩ ↦ ⟨⟨hw.norm_lt_of_span (hball q hq) (hr _) (hKD _ hqK), hKD _ hqK⟩, hqK⟩⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (hw.scale q.2.1).1.le]
    exact (inv_mul_le_one₀ (hw.scale q.2.1).1).2 hq.1.le
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (hw.scale q.2.1).1.le]
    exact (inv_mul_le_one₀ (hw.scale q.2.1).1).2 hq.1.1.le

include h hw in
/-- **The zoomed patches are placed.** -/
theorem isPlaced_zoomPatches (hρ : Continuous ρ) :
    (zoomPatches σ c k ρ D β).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩) := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have hr : ∀ t : unitInterval, 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have hc : Continuous fun p : Canon.TopologicalSimplex a.len × unitInterval ↦
      (p.1, 1 - (p.2 : ℝ)) := by fun_prop
  set U : Set (Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)) :=
    {q | (q.2.2 • q.1, q.2.1) ∈ coordDomain σ c}
  have hU : IsOpen U := hσ.isOpen_coordDomain.preimage (by fun_prop)
  have hT : IsSmoothAlongFibres
      (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        zoomTimes σ c k (q.1, q.2.1, 1 - (q.2.2 : ℝ)))
      {q | (q.1, q.2.1, 1 - (q.2.2 : ℝ)) ∈ U} :=
    (hσ.isSmoothAlongFibres_zoomTimes (k := k)).pullback hc
  have hU' : IsOpen {q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) |
      (q.1, q.2.1, 1 - (q.2.2 : ℝ)) ∈ U} :=
    hU.preimage (by fun_prop)
  have hmem : ∀ q ∈ zoomDomain σ c k ρ D, (q.1, q.2.1, 1 - (q.2.2 : ℝ)) ∈ U := fun q hq ↦
    hw.smul_mem hq.1.le (hr q.2.2)
  have hpos : IsSmoothAlongFibres
      (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        zoomPosition (n + 1) (q.2.2 : ℝ) (markPoint 0 q.1))
      univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (n + 1) × ℝ ↦ zoomPosition (n + 1) z.2 (markPoint 0 z.1))
      (by
        have := Patches.contDiff_markPoint (n := n + 1) 0
        simp only [zoomPosition, add_apply, smul_apply]
        fun_prop)
      (φ := fun p : Canon.TopologicalSimplex a.len × unitInterval ↦ (p.2 : ℝ)) (by fun_prop) _
  have hopen : IsOpen (zoomDomain σ c k ρ D) := by
    refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
    have h₁ : ∀ᶠ q' in 𝓝 q, ‖q'.1‖ < ρ q'.2.1 :=
      continuousAt_fst.norm.eventually_lt (hρ.continuousAt.comp (by fun_prop)) hq.1
    have hTc := hT.continuousOn.continuousAt (hU'.mem_nhds (hmem q hq))
    have h₂ : ∀ᶠ q' in 𝓝 q, zoomTimes σ c k (q'.1, q'.2.1, 1 - (q'.2.2 : ℝ)) ∈ D.span q'.2.1 := by
      refine Filter.eventually_all.2 fun r ↦ ?_
      have hTr := (continuous_apply r).continuousAt.comp hTc
      exact (((D.lo r 0).continuous.comp
        (continuous_fst.comp continuous_snd)).continuousAt.eventually_lt hTr (hq.2 r).1).and
        (hTr.eventually_lt ((D.hi r (Fin.last _)).continuous.comp
          (continuous_fst.comp continuous_snd)).continuousAt (hq.2 r).2)
    filter_upwards [h₁, h₂] with q' a b using ⟨a, b⟩
  have hsm : IsSmoothAlongFibres ((zoomPatches σ c k ρ D β).param 0) (zoomDomain σ c k ρ D) :=
    (hpos.mono (subset_univ _)).prodMk (hT.mono hmem)
  have hd : ∀ q ∈ zoomDomain σ c k ρ D, ∀ v,
      ((zoomPatches σ c k ρ D β).deriv 0 q v).1 =
          zoomPosition (n + 1) (q.2.2 : ℝ) (fderiv ℝ (markPoint 0) q.1 v) ∧
        ((zoomPatches σ c k ρ D β).deriv 0 q v).2 =
          fibreDeriv (zoomTimes σ c k) (q.1, q.2.1, 1 - (q.2.2 : ℝ)) v := fun q hq v ↦ by
    have h₁ := hsm.hasFDerivAt hq
    refine ⟨DFunLike.congr_fun (h₁.fst.unique ((zoomPosition (n + 1) (q.2.2 : ℝ)).hasFDerivAt.comp
      q.1 ((Patches.contDiff_markPoint (0 : ℕ)).differentiable (by simp) q.1).hasFDerivAt)) v,
      DFunLike.congr_fun (h₁.snd.unique
        ((hσ.isSmoothAlongFibres_zoomTimes (k := k)).hasFDerivAt
          (q := (q.1, q.2.1, 1 - (q.2.2 : ℝ)))
          (hmem q hq))) v⟩
  refine
    { isOpen := fun _ ↦ hopen
      smooth := fun _ ↦ hsm
      continuousOn_frame := fun _ ↦ hW.continuousOn_frame.comp
        (Continuous.continuousOn (by fun_prop)) fun q hq ↦ hmem q hq
      inj := fun {p i i' u u'} _ _ e ↦ ⟨Subsingleton.elim (α := Fin 1) _ _,
        (Patches.markPoint_eq_iff.1
          (injective_zoomPosition _ (p.2 : ℝ) (congrArg Prod.fst e :))).2⟩
      injective_deriv := fun {i q} hq v v' e ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine Patches.injective_fderiv_markPoint 0 q.1 (injective_zoomPosition _ (q.2.2 : ℝ) ?_)
        rw [← (hd q hq v).1, ← (hd q hq v').1, e]
      frame_indep := fun {i q} hq ↦ (hW.isFrameChart_planeChart (hmem q hq)
        (x := ⟨_, (hW.mem_inter (hmem q hq)).2⟩) rfl fun j ↦ hW.fibreDeriv_frame (hmem q hq) j).2
      mem_span := fun hq ↦ hq.2
      proper := fun i K hK hKD ↦ ?_
      bounded := fun i ↦ ?_
      regular := fun {i q} hq d j hj y ↦ ?_ }
  · exact isCompact_zoomDomain_over h hw hρ hK hKD
  · refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) ((0 : ℕ) + Real.pi))).image
        (f := fun z : ℝ × (Fin (n + 1 + 1) → ℝ) ↦ zoomPosition (n + 1) z.1 z.2)
          (by simp only [zoomPosition, add_apply, smul_apply]; fun_prop)).isBounded.subset ?_
    rintro _ ⟨q, -, rfl⟩
    exact ⟨((q.2.2 : ℝ), markPoint 0 q.1),
      ⟨q.2.2.2, mem_closedBall_zero_iff.2 (Patches.norm_markPoint_le 0 q.1)⟩, rfl⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨v, hv⟩ := hw.exists_fibreDeriv_zoomTimes_eq h hq.1.le (hr q.2.2) hq.2 (d := d) hj y
    exact ⟨v, fun d' hd' ↦ by rw [(hd q hq v).2]; exact hv d' hd'⟩

end CobordismGeneral.Generation
