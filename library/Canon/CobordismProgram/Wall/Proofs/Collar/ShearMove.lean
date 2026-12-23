import Canon.CobordismGeneral.Sites.Proofs.Shear.Data
import Canon.CobordismProgram.Wall.Proofs.Collar.SlotShear

/-!
# Shears of the lower times keep a standard collar

A shear by functions of the slot which ignore the collar moves neither the first position nor the
last time, commutes near the wall with the move onto the wall and fixes the vectors along the
collar.  So it keeps a standard collar.

## Main results

* `CobordismProgram.Collar.fst_zero_oldPoint`: a moved point has the old first position.
* `CobordismProgram.Collar.exists_frameChart_oldPoint`: the critical data under a moved point.
* `CobordismProgram.Collar.HasCollar.moveField`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType frameMap frameMap_apply IsFrameChart criticalData)
open CobordismGeneral.Shear (Slot move slot slotDeriv spare spare_castAdd spreadForm timeShift
  lowerTimes backPoint readSlot oldTimes apply_backPoint backPoint_eq_oldPoint oldPoint_snd
  tangentMap_frameMap slopeShift isFrameChart_backPoint hasFDerivAt_chart hasFDerivAt_oldTimes)
open CobordismLow (Generic.Move.moveField Opens.value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow

variable {n N : ℕ}

/-- The spare coordinates do not see the first position. -/
theorem fst_inclLinear_spare (a : ℝ) (v : Fin n → ℝ) (t : Fin (n + 1) → ℝ) :
    (inclLinear (n + 1) (N + 1 + n) (a • spare (N := N + 1) v, t)).1 0 = 0 := by
  have h : (⟨0, by omega⟩ : Fin (N + 1 + n)) = Fin.castAdd n (0 : Fin (N + 1)) := rfl
  simp [inclLinear, show 0 < N + 1 + n by omega, h, spare_castAdd]

variable {ι : Type} [Fintype ι] {H : ι → Slot n (N + 1) → Fin n → ℝ}

/-- Near the wall the point under a point commutes with the move onto the wall. -/
theorem backPoint_collarShear (a : ℝ) (w : ι → ℝ) {e : Bordism.Ambient (n + 1)}
    (h : ∀ i, H i (readSlot e) = H i (wallSlot (readSlot e))) :
    backPoint H a w (collarShear n e) = collarShear n (backPoint H a w e) := by
  have hslot : (readSlot (collarShear n e) : Slot n (N + 1)) = wallSlot (readSlot e) := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · rcases eq_or_ne i (wallIdx n N) with rfl | hi
      · rw [wallSlot_apply_wallIdx]
        simp [readSlot, projLinear, collarShear]
      · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [readSlot, projLinear, collarShear, wallSlot, hi, hi0]
    · simp [readSlot, projLinear, collarShear, wallSlot]
  have htimes : oldTimes H w (collarShear n e) =
      Function.update (oldTimes H w e) (Fin.last n)
        (oldTimes H w e (Fin.last n) - e.1 0 ^ 2) := by
    refine funext (Fin.lastCases ?_ fun j ↦ ?_)
    · simp only [oldTimes, hslot, ← h]
      simp [collarShear, -map_sum]
    · simp only [oldTimes, hslot, ← h]
      simp [collarShear, (Fin.castSucc_lt_last j).ne, -map_sum]
  have hspread : ∀ (t : Fin (n + 1) → ℝ) (c : ℝ),
      CobordismGeneral.Shear.spread (Function.update t (Fin.last n) c) =
        CobordismGeneral.Shear.spread t := fun t c ↦ funext fun j ↦ by
    simp [CobordismGeneral.Shear.spread, (Fin.castSucc_lt_last j).ne]
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · simp only [backPoint, htimes, hspread]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [collarShear, fst_inclLinear_spare]
    · simp [collarShear, hj]
  · simp only [backPoint, htimes]
    simp [collarShear, fst_inclLinear_spare]

variable (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i)) {m : ℕ}
  {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  (a : C(Canon.TopologicalSimplex b.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
  (w : C(Canon.TopologicalSimplex b.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
  {x : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}
  (h : (move hH hHs a ha w hw).Fits x.family)

/-- A point of the moved member has the first position of the one under it. -/
theorem fst_zero_oldPoint (p : (Generic.Move.moveField x h).family.total) :
    (h.oldPoint p).1.1.1 0 = p.1.1.1 0 := by
  rw [← backPoint_eq_oldPoint hH hHs a ha w hw h p]
  simp [backPoint, fst_inclLinear_spare]

/-- A critical chart of the moved member comes from one at the point under its centre, at the same
first position, with the slope shifted by the differentials of the functions. -/
theorem exists_frameChart_oldPoint (p : (Generic.Move.moveField x h).family.total)
    {c : CobordismGeneral.Generation.Coord (n + 1) → Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (fibre (Generic.Move.moveField x h).family.total p.1.2) p.1.1
      (Opens.value (Generic.Move.moveField x h) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ∃ (q : x.family.total)
      (d : CobordismGeneral.Generation.Coord (n + 1) → Bordism.Ambient (n + 1)),
      q.1.1.1 0 = p.1.1.1 0 ∧
      IsFrameChart (fibre x.family.total q.1.2) q.1.1 (Opens.value x q).1 d ∧
      fderiv ℝ (fun ξ ↦ (d ξ).2 (Fin.last n)) 0 = 0 ∧
      criticalData c (Opens.value (Generic.Move.moveField x h) p).2 =
        { criticalData d (Opens.value x q).2 with
          slope := fun v ↦ (criticalData d (Opens.value x q).2).slope v +
            slopeShift H (a q.1.2) (w q.1.2) q.1.1 (Opens.value x q).1 v } := by
  let d := fun ξ ↦ backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) (c ξ)
  have hlast : (fun ξ ↦ (d ξ).2 (Fin.last n)) = fun ξ ↦ (c ξ).2 (Fin.last n) :=
    funext fun ξ ↦ by simp [d, backPoint, oldTimes]
  have hv : ∀ v, fderiv ℝ (fun ξ ↦ (c ξ).2) 0 v = fderiv ℝ (fun ξ ↦ (d ξ).2) 0 v +
      slopeShift H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) (h.oldPoint p).1.1
        (Opens.value x (h.oldPoint p)).1 v := fun v ↦ by
    rw [(hasFDerivAt_chart hH hHs a ha w hw h p hc).2.fderiv,
      show fderiv ℝ (fun ξ ↦ (d ξ).2) 0 = _ from
        (hasFDerivAt_oldTimes hH hHs a ha w hw h p hc).2.fderiv]
    simp [tangentMap_frameMap hH hHs a ha w hw h p, inclLinear, slopeShift]
  have hl : (Opens.value (Generic.Move.moveField x h) p).2 = (Opens.value x (h.oldPoint p)).2 := rfl
  have e₁ : ∀ v v', fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v') 0 v =
      fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (d η).2 (Fin.last n)) ξ v') 0 v := fun v v' ↦ by
    rw [hlast]
  have e₂ : ∀ v : CobordismGeneral.Generation.Coord (n + 1),
      iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 (Fin.last n)) 0 =
        iteratedDeriv 3 (fun r : ℝ ↦ (d (r • v)).2 (Fin.last n)) 0 := fun v ↦
    congrArg (iteratedDeriv 3 · 0) (funext fun r ↦ (congrFun hlast (r • v)).symm)
  refine ⟨h.oldPoint p, d, fst_zero_oldPoint hH hHs a ha w hw h p,
    isFrameChart_backPoint hH hHs a ha w hw h p hc, (by rw [hlast]; exact hcrit), ?_⟩
  exact congr (congr (congr (congrArg CobordismGeneral.CriticalData.mk
    (funext₂ e₁)) (funext e₂)) (funext hv)) hl

/-- **Shears which ignore the collar keep it.** -/
theorem HasCollar.moveField (hx : HasCollar x) (hinv : ∀ i, IsCollarInvariant (H i)) :
    HasCollar (Generic.Move.moveField x h) := by
  have hv : ∀ (p : (Generic.Move.moveField x h).family.total) (i : Fin (n + 1)),
      (Opens.value (Generic.Move.moveField x h) p).1 i =
        (Opens.value x (h.oldPoint p)).1 i + inclLinear (n + 1) (N + 1 + n)
          (a (h.oldPoint p).1.2 • spare
            (spreadForm (projLinear (n + 1) (N + 1 + n) (h.oldPoint p).1.1)
              (projLinear (n + 1) (N + 1 + n) ((Opens.value x (h.oldPoint p)).1 i))),
            lowerTimes (timeShift H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2)
              (projLinear (n + 1) (N + 1 + n) (h.oldPoint p).1.1)
              (projLinear (n + 1) (N + 1 + n) ((Opens.value x (h.oldPoint p)).1 i)))) := by
    intro p i
    have he : frameMap (Opens.value x (h.oldPoint p)).1 (Pi.single i 1) =
        (Opens.value x (h.oldPoint p)).1 i := by simp [frameMap_apply, Pi.single_apply, ite_smul]
    have := tangentMap_frameMap hH hHs a ha w hw h p (Pi.single i 1)
    rw [he] at this
    exact this
  refine
    { frame_tangent := fun p hp i ↦ ?_
      frame_normal := fun p hp ↦ ?_
      product := fun p hp ↦ ?_ }
  · rw [hv, Prod.fst_add, Pi.add_apply, fst_inclLinear_spare, add_zero]
    exact hx.frame_tangent _ ((fst_zero_oldPoint hH hHs a ha w hw h p).trans hp) i
  · have hp' : (h.oldPoint p).1.1.1 0 = 0 := (fst_zero_oldPoint hH hHs a ha w hw h p).trans hp
    obtain ⟨c, hc, hframe⟩ := hx.frame_normal _ hp'
    refine ⟨c, hc, ?_⟩
    rw [hv, hframe]
    set y := projLinear (n + 1) (N + 1 + n) (h.oldPoint p).1.1
    set v := projLinear (n + 1) (N + 1 + n)
      ((Pi.single 0 c, 0) : Bordism.Ambient (n + 1))
    have hv2 : v.2 = 0 := rfl
    have hspread : spreadForm y v = 0 := funext fun j ↦ by simp [spreadForm, hv2]
    have hz : slotDeriv (a (h.oldPoint p).1.2) y v =
        c • ((Pi.single (wallIdx n N) 1, 0) : Slot n (N + 1)) := by
      have e : slotDeriv (a (h.oldPoint p).1.2) y v = (v.1, v.2 (Fin.last n)) := by
        simp [slotDeriv, hspread]
      rw [e]
      refine Prod.ext (funext fun i ↦ ?_) (by simp [hv2])
      rcases eq_or_ne i (wallIdx n N) with rfl | hi
      · simp [v, projLinear]
      · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [v, projLinear, hi, hi0]
    have hy : (slot (a (h.oldPoint p).1.2) y).1 (wallIdx n N) = 0 := by
      simp [slot, y, projLinear, spare_castAdd, hp']
    have hshift : timeShift H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) y v = 0 := by
      rw [timeShift, _root_.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hz, map_smul,
        (hinv i).fderiv_collar (hH i) hy, smul_zero, smul_zero]
    rw [hspread, hshift, map_zero, map_zero, smul_zero, ← Prod.zero_eq_mk, map_zero, add_zero]
  · set s := p.1.2
    have hp' : (h.oldPoint p).1.1.1 0 = 0 := (fst_zero_oldPoint hH hHs a ha w hw h p).trans hp
    have hback : ∀ z : Point (n + 1) b.len,
        z ∈ (Generic.Move.moveField x h).family.total ↔
          ((backPoint H (a z.2) (w z.2) z.1, z.2) : Point (n + 1) b.len) ∈ x.family.total := by
      intro z
      have e := (move hH hHs a ha w hw).homeo.symm_apply_eq.2
        (apply_backPoint hH hHs a ha w hw z.1 z.2).symm
      exact (h.mem_total_moveFamily z).trans (iff_of_eq (congrArg (· ∈ x.family.total) e))
    have hcont : Continuous fun z : Point (n + 1) b.len ↦
        ((backPoint H (a z.2) (w z.2) z.1, z.2) : Point (n + 1) b.len) := by
      have e : (fun z : Point (n + 1) b.len ↦
          ((backPoint H (a z.2) (w z.2) z.1, z.2) : Point (n + 1) b.len)) =
          fun z ↦ (move hH hHs a ha w hw).homeo.symm z := funext fun z ↦
        ((move hH hHs a ha w hw).homeo.symm_apply_eq.2
          (apply_backPoint hH hHs a ha w hw z.1 z.2).symm).symm
      rw [e]
      exact (move hH hHs a ha w hw).homeo.symm.continuous
    have hold : ((backPoint H (a s) (w s) p.1.1, s) : Point (n + 1) b.len) = (h.oldPoint p).1 := by
      have hs := oldPoint_snd hH hHs a ha w hw h p
      refine Prod.ext ?_ hs.symm
      rw [← backPoint_eq_oldPoint hH hHs a ha w hw h p, hs]
    have hslot : Continuous fun z : Point (n + 1) b.len ↦ (readSlot z.1 : Slot n (N + 1)) :=
      ((projLinear (n + 1) (N + 1 + n)).continuous.fst.comp continuous_fst).prodMk
        ((continuous_apply (Fin.last n)).comp continuous_fst.snd)
    have hslot0 : (readSlot p.1.1 : Slot n (N + 1)).1 (wallIdx n N) = 0 := by
      simpa [readSlot, projLinear] using hp
    filter_upwards [(hcont.tendsto' p.1 _ hold).eventually (hx.product _ hp'),
      (hslot.tendsto p.1).eventually (eventually_all.2 fun i ↦ hinv i _ hslot0)] with z hz hH'
    rw [hback, hback, backPoint_collarShear _ _ hH', hz]

end CobordismProgram.Collar
