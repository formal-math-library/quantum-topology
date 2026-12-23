import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomForm
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlot

/-!
# The zoomed families stay in their slot

A family with zoomed times, with the frame and the label of the centre at the origin, has one
centre in each member, the image of the origin.  Its Hessian, its label and the times of its rows
are those of the family there at every factor; only the untimed times shrink.  So its data are
allowed at the step of the index and it is a new family of the slot of the centre.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.isCentre_iff_of_times`: the centres.
* `CobordismGeneral.Generation.HasMorseCentre.hasCriticalPointsIn_of_times`: their data.
* `CobordismGeneral.Generation.HasMorseCentre.mem_slotPart_of_times`: the slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Function Canon Canon.Bordism
  HigherCat CobordismLow
open CobordismLow.DimensionTwo (zoom isSmoothAlongFibres_zoom_of_mem)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Local (Index Sub boundary part vertexMap)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral

/-- Being a Morse point of an index reads only the Hessian and the label. -/
theorem CriticalData.IsMorse.of_hessian_eq {n k : ℕ} {J J' : CriticalData n} (h : J.IsMorse k)
    (hH : J'.hessian = J.hessian) (hL : J'.label = J.label) : J'.IsMorse k := by
  obtain ⟨hk, P, hP, hpos, hlin⟩ := h
  exact ⟨hk, P, ⟨hP.idempotent, hP.symm, hP.finrank_range, hH ▸ hP.orth, hH ▸ hP.neg⟩,
    hH ▸ hpos, hL ▸ hlin⟩

/-- The slope of the step of an index reads only the Hessian, the label and the times of the
rows. -/
theorem CriticalData.IsMorseSlope.of_hessian_eq {n k : ℕ} {J J' : CriticalData (n + 1)}
    (h : J.IsMorseSlope k) (hH : J'.hessian = J.hessian) (hL : J'.label = J.label)
    (hS : k ≤ n → ∀ (u : Generation.Coord (n + 1)) (i : Fin k),
      J'.slope u (Generation.rowDir i) = J.slope u (Generation.rowDir i)) :
    J'.IsMorseSlope k := by
  intro hk Q hQ u hu hneg
  have hM : J'.hessianMatrix = J.hessianMatrix := by
    simp only [CriticalData.hessianMatrix, hH]
  refine (h hk Q (hM ▸ hQ) u hu (hH ▸ hneg)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hS hk, hL]

namespace Generation

variable {n m k m' N' : ℕ} {k₀ k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)} (h : HasMorseCentre σ c k)

section Family

variable {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b}
  {dom₀ : Set (Coord (n + 1) × Canon.TopologicalSimplex b.len)}
  {ψ : Coord (n + 1) × Canon.TopologicalSimplex b.len → (Fin N' → ℝ) × Coord (n + 1)}
  (hψ : IsPatchOf τ.family.total univ dom₀ ψ)
  (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × ℝ))
  (hmem : ∀ q ∈ dom₀, ((u q.2).2 • q.1, (u q.2).1) ∈ coordDomain σ c)
  (htimes : ∀ q ∈ dom₀, (ψ q).2 = zoomTimes σ c k (q.1, u q.2))
  (hzero : ∀ s, ((0 : Coord (n + 1)), s) ∈ dom₀)

include h in
/-- The origin is critical for the rescaled last times. -/
theorem HasMorseCentre.fibreDeriv_zoom_zero (p : Canon.TopologicalSimplex a.len) (r : ℝ) :
    fibreDeriv (zoom (heightAt σ c)) (0, p, r) = 0 := by
  have hrow := h.isRowCriticalFamily
  rcases eq_or_ne r 0 with rfl | hr
  · rw [fibreDeriv_zoom_at_zero hrow.smooth (hrow.zero_mem p), map_zero]
  · rw [fibreDeriv_zoom hrow.isOpen hrow.star hrow.smooth (hrow.critical p) hr
      (by simpa using hrow.zero_mem p), smul_zero, hrow.critical, smul_zero]

include h hψ hmem htimes hzero in
/-- **The centres are the images of the origin.** -/
theorem HasMorseCentre.isCentre_iff_of_times (hk : k ≤ n + 1) (e : Ambient (n + 1))
    (s : Canon.TopologicalSimplex b.len) :
    IsCentre τ e s ↔ e = inclLinear (n + 1) N' (ψ (0, s)) := by
  have hrow := h.isRowCriticalFamily
  have hd : HasFDerivAt
      (fun x ↦ (c (u s).1).2 (Fin.last n) + zoom (heightAt σ c) (x, u s))
      (0 : Coord (n + 1) →L[ℝ] ℝ) 0 := by
    rw [← h.fibreDeriv_zoom_zero (u s).1 (u s).2]
    exact ((isSmoothAlongFibres_zoom_of_mem hrow.isOpen hrow.smooth hrow.star).hasFDerivAt
      (q := ((0 : Coord (n + 1)), u s)) (show _ ∈ coordDomain σ c by
        simpa using hrow.zero_mem (u s).1)).const_add _
  have hns := (hψ.not_surjects_last_iff (q := (0, s)) (hzero s) (fun x hx ↦ by
    rw [htimes (x, s) hx, zoomTimes_last]) hd).2 rfl
  simp only [inclPoint_eq] at hns
  have hmem₀ := (hψ.mem_inter (hzero s)).2
  simp only [inclPoint_eq] at hmem₀
  exact ⟨fun he ↦ (h.isMorseForm_of_times hψ u hmem htimes).eq_of_isCentre hk he ⟨hmem₀, hns⟩,
    fun he ↦ he ▸ ⟨hmem₀, hns⟩⟩

/-- In the chart along a frame the Hessian of a function of the coordinates is the second
derivative at the frame. -/
theorem fderiv_fderiv_comp_frameMap {f : Coord (n + 1) → ℝ} {x : Coord (n + 1)}
    (hf : ContDiffAt ℝ ∞ f x) (hcrit : fderiv ℝ f x = 0) (M : Fin (n + 1) → Coord (n + 1))
    (v w : Coord (n + 1)) :
    fderiv ℝ (fderiv ℝ fun ξ ↦ f (x + frameMap M ξ)) 0 v w =
      fderiv ℝ (fderiv ℝ f) x (frameMap M v) (frameMap M w) := by
  have hd : HasFDerivAt (fun ξ ↦ x + frameMap M ξ) (frameMap M) 0 :=
    (frameMap M).hasFDerivAt.const_add x
  have hf₃ : ContDiffAt ℝ 3 f x := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have e := DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
    (t := f) (ψ := fun ξ ↦ x + frameMap M ξ) (z := (0 : Coord (n + 1)))
    (by simpa using hf₃)
    ((contDiff_const.add (frameMap M).contDiff).contDiffAt) (by simpa using hcrit) v w
  rw [hd.fderiv] at e
  simpa [Function.comp_def] using e

include h in
/-- The coordinates over vectors send the frame at the centre to the frame there. -/
theorem HasMorseCentre.inclLinear_fibreDeriv_pointMap_frame (p : Canon.TopologicalSimplex a.len)
    (j : Fin (n + 1)) :
    inclLinear (n + 1) (pointBound σ) (fibreDeriv (pointMap σ c) (0, p)
        (coordinateFrame σ (pointMap σ c) (0, p) j)) =
      (value σ ⟨(c p, p), (h.isCentre p).1⟩).1 j := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have h0 := hσ.zero_mem_coordDomain p
  have hpt : inclPoint (pointBound σ) (pointMap σ c (0, p), p) = (c p, p) := by
    rw [inclPoint_eq, pointMap, hσ.coordPoint_zero, inclLinear_projLinear_pointBound (hσ.mem p)]
  exact (hW.fibreDeriv_frame h0 j).trans
    (congrArg (fun z ↦ (value σ z).1 j) (Subtype.ext hpt))

include h in
/-- The coordinates over vectors give at the centre a chart along the frame, in which the last
time is critical. -/
theorem HasMorseCentre.isFrameChart_centre (p : Canon.TopologicalSimplex a.len) :
    IsFrameChart (fibre σ.family.total p) (c p) (value σ ⟨(c p, p), (h.isCentre p).1⟩).1
        (planeChart (pointMap σ c) (0, p) (coordinateFrame σ (pointMap σ c) (0, p))) ∧
      fderiv ℝ (fun ξ ↦ (planeChart (pointMap σ c) (0, p)
        (coordinateFrame σ (pointMap σ c) (0, p)) ξ).2 (Fin.last n)) 0 = 0 := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have h0 := hσ.zero_mem_coordDomain p
  have hpt : inclPoint (pointBound σ) (pointMap σ c (0, p), p) = (c p, p) := by
    rw [inclPoint_eq, pointMap, hσ.coordPoint_zero, inclLinear_projLinear_pointBound (hσ.mem p)]
  obtain ⟨hc₀, -⟩ := hW.isFrameChart_planeChart h0 (x := ⟨(c p, p), (h.isCentre p).1⟩) hpt
    (M := coordinateFrame σ (pointMap σ c) (0, p)) (h.inclLinear_fibreDeriv_pointMap_frame p)
  refine ⟨hc₀, (fderiv_time_eq_zero_iff hc₀ (Fin.last n)).2 fun i ↦ ?_⟩
  rw [← h.inclLinear_fibreDeriv_pointMap_frame p]
  change (fibreDeriv (pointMap σ c) (0, p) _).2 (Fin.last n) = 0
  rw [hσ.fibreDeriv_pointMap_snd hW h0, Fin.snoc_last, h.isRowCriticalFamily.critical]
  rfl

include hψ htimes hzero in
/-- The derivatives of the times at the origin are those of the zoomed times. -/
theorem fibreDeriv_zoomTimes_of_times (s : Canon.TopologicalSimplex b.len) (w : Coord (n + 1)) :
    fibreDeriv (zoomTimes σ c k) (0, u s) w = (fibreDeriv ψ (0, s) w).2 := by
  have h₁ := (hψ.smooth.hasFDerivAt (hzero s)).snd
  have hev : (fun x ↦ zoomTimes σ c k (x, u s)) =ᶠ[𝓝 0] fun x ↦ (ψ (x, s)).2 := by
    filter_upwards [(hψ.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds (hzero s)] with x hx
    exact (htimes (x, s) hx).symm
  change fderiv ℝ (fun x ↦ zoomTimes σ c k (x, u s)) 0 w = _
  rw [hev.fderiv_eq, h₁.fderiv]
  rfl

include h hψ htimes hzero in
/-- Along any frame the second derivatives of the last time at the origin are those of the family
at the centre. -/
theorem HasMorseCentre.fderiv_fderiv_planeChart_last (s : Canon.TopologicalSimplex b.len)
    (M : Fin (n + 1) → Coord (n + 1)) :
    fderiv ℝ (fderiv ℝ fun η ↦ (planeChart ψ (0, s) M η).2 (Fin.last n)) 0 =
      fderiv ℝ (fderiv ℝ fun η ↦
        (planeChart (pointMap σ c) (0, (u s).1) M η).2 (Fin.last n)) 0 := by
  have hrow := h.isRowCriticalFamily
  have h0 := hrow.zero_mem (u s).1
  have hev₁ : (fun η ↦ (planeChart ψ (0, s) M η).2 (Fin.last n)) =ᶠ[𝓝 0]
      fun η ↦ (c (u s).1).2 (Fin.last n) + zoom (heightAt σ c) (0 + frameMap M η, u s) := by
    filter_upwards [((hψ.isOpen.preimage (f := fun η ↦ (0 + frameMap M η, s))
      (by fun_prop)).mem_nhds (x := (0 : Coord (n + 1))) (by simpa using hzero s))] with η hη
    change (ψ (0 + frameMap M η, s)).2 (Fin.last n) = _
    rw [htimes _ hη, zoomTimes_last]
  have hev₀ : (fun η ↦ (planeChart (pointMap σ c) (0, (u s).1) M η).2 (Fin.last n)) =ᶠ[𝓝 0]
      fun η ↦ (c (u s).1).2 (Fin.last n) + heightAt σ c (0 + frameMap M η, (u s).1) :=
    Eventually.of_forall fun η ↦ (add_sub_cancel _ _).symm
  have hconst : ∀ g : Coord (n + 1) → ℝ,
      fderiv ℝ (fun η ↦ (c (u s).1).2 (Fin.last n) + g η) = fderiv ℝ g := fun g ↦
    funext fun η ↦ fderiv_const_add _
  rw [hev₁.fderiv.fderiv_eq, hev₀.fderiv.fderiv_eq, hconst, hconst]
  ext v w
  have hz := isSmoothAlongFibres_zoom_of_mem hrow.isOpen hrow.smooth hrow.star
  rw [fderiv_fderiv_comp_frameMap (f := fun x ↦ zoom (heightAt σ c) (x, u s))
      (hz.1 (0, u s) (show _ ∈ coordDomain σ c by simpa using h0))
      (h.fibreDeriv_zoom_zero (u s).1 (u s).2),
    fderiv_fderiv_comp_frameMap (f := fun x ↦ heightAt σ c (x, (u s).1))
      (hrow.smooth.1 (0, (u s).1) h0) (hrow.critical (u s).1)]
  have e := fibreDeriv_fibreDeriv_zoom_of_mem hrow.isOpen hrow.star hrow.smooth
    (hrow.critical (u s).1) (y := (0 : Coord (n + 1))) (r := (u s).2) (by simpa using h0)
  rw [smul_zero] at e
  exact DFunLike.congr_fun (DFunLike.congr_fun e _) _

include h hψ htimes hzero in
/-- The derivatives of the times of the rows at the origin are those of the family at the
centre. -/
theorem HasMorseCentre.fibreDeriv_snd_rowDir_of_times (hkn : k ≤ n)
    (s : Canon.TopologicalSimplex b.len) (v : Coord (n + 1)) (i : Fin k) :
    (fibreDeriv ψ (0, s) v).2 (rowDir i) =
      (fibreDeriv (pointMap σ c) (0, (u s).1) v).2 (rowDir i) := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have h0 := hσ.zero_mem_coordDomain (u s).1
  let l : TimedDir n k :=
    ⟨⟨n + i - k, by omega⟩, by rw [morseStart_of_le hkn]; simp only; omega⟩
  have hil : (rowDir i : Fin (n + 1)) = l.1.castSucc :=
    Fin.ext (by simp only [l, val_rowDir, Fin.val_castSucc])
  rw [← fibreDeriv_zoomTimes_of_times hψ u htimes hzero, hσ.fibreDeriv_pointMap_snd hW h0, hil,
    h.fibreDeriv_zoomTimes_timed (r := (u s).2) (s := (u s).1) (by simpa using h0), smul_zero,
    Fin.snoc_castSucc]
  exact congrFun (DFunLike.congr_fun ((hσ.isSmoothAlongFibres_timedAt k).hasFDerivAt
    (q := ((0 : Coord (n + 1)), (u s).1)) h0 |>.unique (hasFDerivAt_pi.2 fun l' ↦
      (hasFDerivAt_pi'.1 (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt
        (q := ((0 : Coord (n + 1)), (u s).1)) h0)) l'.1)) v) l

section Data

variable
  (hvalue : ∀ s (hp : (inclLinear (n + 1) N' (ψ (0, s)), s) ∈ τ.family.total),
    value τ ⟨_, hp⟩ = ((fun j ↦ inclLinear (n + 1) N' (fibreDeriv ψ (0, s)
      (coordinateFrame σ (pointMap σ c) (0, (u s).1) j))), (pointValue σ c (u s).1).2))
  (hdata : ∀ p, IsCriticalIn (fun J : CriticalData (n + 1) ↦ J.IsMorse k ∧ J.IsMorseSlope k) σ
    ⟨(c p, p), (h.isCentre p).1⟩)

include h hψ hmem htimes hzero hvalue hdata in
/-- **The data at the centres are allowed at the step**, as those of the family. -/
theorem HasMorseCentre.hasCriticalPointsIn_of_times (hk : k ≤ n + 1) :
    HasCriticalPointsIn (IsMorseStepData k) τ := by
  intro q c' hc' hcrit'
  obtain ⟨⟨e, s⟩, hq⟩ := q
  obtain rfl := (h.isCentre_iff_of_times hψ u hmem htimes hzero hk e s).1
    ((isCentre_iff_exists_frameChart τ ⟨(e, s), hq⟩).2 ⟨c', hc', hcrit'⟩)
  set p := (u s).1
  set M := coordinateFrame σ (pointMap σ c) (0, p)
  have hv := hvalue s hq
  -- the chart of the family with zoomed times, and that of the family
  obtain ⟨hc₁, -⟩ := hψ.isFrameChart_planeChart (hzero s) (x := ⟨_, hq⟩)
    (by rw [inclPoint_eq]) (M := M) fun j ↦ (congrFun (congrArg Prod.fst hv) j).symm
  obtain ⟨hc₀, hcrit₀⟩ := h.isFrameChart_centre p
  have hcrit₁ := (fderiv_time_eq_zero_iff hc₁ (Fin.last n)).2 fun i ↦ by
    rw [hv]
    change (fibreDeriv ψ (0, s) (M i)).2 (Fin.last n) = 0
    rw [← fibreDeriv_zoomTimes_of_times hψ u htimes hzero, h.fibreDeriv_zoomTimes_last
      (r := (u s).2) (s := p) (by simpa using h.isPatchedAround.zero_mem_coordDomain p),
      h.fibreDeriv_zoom_zero]
    rfl
  have hQ : IsKernelDetermined (IsMorseStepData (n := n) k) :=
    (isOpenCondition_morseStep k).isKernelDetermined
  refine (criticalData_congr hQ ⟨_, hq⟩ hc₁ hc' hcrit₁ hcrit').1 ?_
  obtain ⟨hM, hS⟩ := hdata p _ hc₀ hcrit₀
  have hlabel : (value τ ⟨_, hq⟩).2 = (value σ ⟨(c p, p), (h.isCentre p).1⟩).2 := by
    rw [hv, pointValue_eq σ c (h.isCentre p).1]
  have hH : (criticalData (planeChart ψ (0, s) M) (value τ ⟨_, hq⟩).2).hessian =
      (criticalData (planeChart (pointMap σ c) (0, p) M)
        (value σ ⟨(c p, p), (h.isCentre p).1⟩).2).hessian := by
    funext v w
    rw [criticalData_eq_ofJet hc₁.contDiffAt_snd, criticalData_eq_ofJet hc₀.contDiffAt_snd]
    exact DFunLike.congr_fun (DFunLike.congr_fun
      (h.fderiv_fderiv_planeChart_last hψ u htimes hzero s M) v) w
  refine ⟨CriticalData.IsMorse.isBeforeBirths (hM.of_hessian_eq hH hlabel) le_rfl,
    hS.of_hessian_eq hH hlabel fun hkn w i ↦ ?_⟩
  change fderiv ℝ (fun ξ ↦ (planeChart ψ (0, s) M ξ).2) 0 w (rowDir i) =
    fderiv ℝ (fun ξ ↦ (planeChart (pointMap σ c) (0, p) M ξ).2) 0 w (rowDir i)
  rw [hc₁.fderiv_snd, hc₀.fderiv_snd, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, hv, ← h.inclLinear_fibreDeriv_pointMap_frame p]
  exact congrArg (w j * ·) (h.fibreDeriv_snd_rowDir_of_times hψ u htimes hzero hkn s (M j) i)

end Data

end Family

include h in
/-- At the origin the zoomed times are those of the centre. -/
theorem HasMorseCentre.zoomTimes_origin (p : Canon.TopologicalSimplex a.len) (r : ℝ) :
    zoomTimes σ c k (0, p, r) = (c p).2 := by
  refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [zoomTimes_last]
    simp [zoom]
  · rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · rw [zoomTimes_untimed _ hj]
      simp [h.isPatchedAround.lowerAt_zero]
    · rw [zoomTimes_timed _ ⟨j, hj⟩]
      simp [rowZoom]

section Slot

variable {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
  {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
  {dom₀ : Set (Coord (n + 1) × Canon.TopologicalSimplex L.unop.len)}
  {ψ : Coord (n + 1) × Canon.TopologicalSimplex L.unop.len → (Fin N' → ℝ) × Coord (n + 1)}
  (hψ : IsPatchOf (family z).total univ dom₀ ψ)
  (u : C(Canon.TopologicalSimplex L.unop.len, Canon.TopologicalSimplex a.len × ℝ))
  (hmem : ∀ q ∈ dom₀, ((u q.2).2 • q.1, (u q.2).1) ∈ coordDomain σ c)
  (htimes : ∀ q ∈ dom₀, (ψ q).2 = zoomTimes σ c k (q.1, u q.2))
  (hzero : ∀ s, ((0 : Coord (n + 1)), s) ∈ dom₀)
  (hvalue : ∀ s (hp : (inclLinear (n + 1) N' (ψ (0, s)), s) ∈ (family z).total),
    value (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) ⟨_, hp⟩ =
      ((fun j ↦ inclLinear (n + 1) N' (fibreDeriv ψ (0, s)
        (coordinateFrame σ (pointMap σ c) (0, (u s).1) j))), (pointValue σ c (u s).1).2))
  (hdata : ∀ p, IsCriticalIn (fun J : CriticalData (n + 1) ↦ J.IsMorse k ∧ J.IsMorseSlope k) σ
    ⟨(c p, p), (h.isCentre p).1⟩)
  (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
  (hpart : ∀ s, ((inclLinear (n + 1) N' (ψ (0, s)), s) : Point (n + 1) L.unop.len) ∈
    (family z).part (offLabel t))
  (hslot : ∀ s r, Sites.slot ((family z).intervals r) ((c (u s).1).2 r) s = vertexMap t.1 r)

include h hψ hmem htimes hzero hvalue hdata hpart hslot in
/-- **A family with zoomed times is a new family of the slot** of the centre. -/
theorem HasMorseCentre.mem_slotPart_of_times :
    ∃ hz : z ∈ (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
        (isCentredStep_morseStep hk).mem_of_simplicial d).obj L,
      (⟨z, hz⟩ : (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d : SSet.{0}).obj L) ∈
        (Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).obj L := by
  have hiff := h.isCentre_iff_of_times hψ u hmem htimes hzero hk
  set s₀ : Canon.TopologicalSimplex L.unop.len := stdSimplex.vertex 0
  have hmem₀ : ∀ s, ((inclLinear (n + 1) N' (ψ (0, s)), s) : Point (n + 1) L.unop.len) ∈
      (family z).total := fun s ↦ ((hiff _ s).2 rfl).1
  have hnew := (mem_newPart_morseStep_iff hk z).2
    ⟨h.hasCriticalPointsIn_of_times hψ u hmem htimes hzero hvalue hdata hk,
      h.isMorseForm_of_times hψ u hmem htimes, ⟨_, hmem₀ s₀⟩, (hiff _ s₀).2 rfl⟩
  refine ⟨hnew, (mem_slotPart_morseStep_iff hk t ⟨z, hnew⟩).2 fun p hp ↦ ?_⟩
  obtain ⟨⟨e, s⟩, hpz⟩ := p
  obtain rfl := (hiff e s).1 hp
  refine (slotAt_eq_iff t _ _).2 ⟨hpart s, fun r ↦ ?_⟩
  change Sites.slot ((family z).intervals r) ((ψ (0, s)).2 r) s = _
  rw [htimes _ (hzero s)]
  change Sites.slot ((family z).intervals r) (zoomTimes σ c k (0, (u s).1, (u s).2) r) s = _
  rw [h.zoomTimes_origin]
  exact hslot s r

end Slot

end Generation

end CobordismGeneral
