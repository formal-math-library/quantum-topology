import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomLast
import Canon.CobordismProgram.Wall.Proofs.Collar.Patches

/-!
# The coordinates about a Morse centre on the wall of a collar

About a Morse centre on the wall of a family with a standard collar the last vector of the frame is
a positive multiple of the direction of the first position, orthogonal to the others.  So the first
position is that multiple of the last coordinate, and the move onto the wall along the collar puts
that coordinate to zero.  Near the wall the times of the points over vectors do not see the last
coordinate, except for its square in the last time, and the frames there are block frames.

## Main definitions

* `CobordismProgram.Transfer.IsWallCentre σ c k`: a Morse centre on the wall of a collar.
* `CobordismProgram.Transfer.collarScale σ c`: the length of the normal vector at the centre.

## Main results

* `IsWallCentre.fst_coordPoint`: the first position in the coordinates.
* `IsWallCentre.eventually_collarShear`: the move onto the wall in the coordinates.
* `IsWallCentre.zoomTimes_product`: the zoomed times near the wall.
* `IsWallCentre.coordinateFrame_tangent`, `coordinateFrame_normal`: the frames on the wall.
* `IsWallCentre.fibreDeriv_lowerAt_last`, `fibreDeriv_heightAt_last`: the derivatives at the
  centre along the last coordinate.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow Matrix
open CobordismLow.Opens (value)
open CobordismLow.Sites (dotMap dotMap_apply)
open CobordismLow.DimensionTwo (zoom zoom_zero sq_mul_zoom_of_mem)
open CobordismGeneral (labelType)
open CobordismGeneral.Sites (frameCoords frameCoords_apply frameCoords_combination dotGram
  isUnit_det_dotGram coordinateFrame inclLinear_fst)
open CobordismGeneral.Generation (Coord HasMorseCentre IsPatchedAround pointBound pointValue
  pointValue_eq pointCoords coordAt coordDomain coordPoint pointMap heightAt lowerAt timedAt
  zoomTimes zoomTimes_last zoomTimes_timed zoomTimes_untimed morseStart rowZoom rowZoom_zero
  smul_rowZoom smul_mem_coordDomain inclLinear_projLinear_pointBound
  inclLinear_projLinear_of_mem_tangent)
open CobordismProgram.Collar (HasCollar collarShear wallCoords eq_of_collarShear_eq
  tendsto_collarShear)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1))

/-- A Morse centre of a family with a standard collar, on the wall. -/
structure IsWallCentre (k : ℕ) : Prop where
  /-- It is a Morse centre. -/
  hasMorseCentre : HasMorseCentre σ c k
  /-- The family has a standard collar. -/
  hasCollar : HasCollar σ
  /-- The centres are on the wall. -/
  fst_zero : ∀ s, (c s).1 0 = 0

/-- The length of the normal vector of the frame at the centre. -/
def collarScale (s : Canon.TopologicalSimplex a.len) : ℝ :=
  ((pointValue σ c s).1 (Fin.last n)).1 0

variable {σ c} (h : IsWallCentre σ c k)
include h

/-- The centre is one patch around. -/
theorem IsWallCentre.isPatchedAround : IsPatchedAround σ c :=
  h.hasMorseCentre.isPatchedAround

/-- The last vector of the frame at the centre points along the collar. -/
theorem IsWallCentre.pointValue_last (s : Canon.TopologicalSimplex a.len) :
    0 < collarScale σ c s ∧
      (pointValue σ c s).1 (Fin.last n) = (Pi.single 0 (collarScale σ c s), 0) := by
  obtain ⟨l, hl, he⟩ := h.hasCollar.frame_normal
    ⟨(c s, s), (h.isPatchedAround).mem s⟩ (h.fst_zero s)
  have hv : (pointValue σ c s).1 (Fin.last n) = (Pi.single 0 l, 0) := by
    rw [pointValue_eq σ c (h.isPatchedAround.mem s)]
    exact he
  have hs : collarScale σ c s = l := by simp [collarScale, hv]
  rw [hs]
  exact ⟨hl, hv⟩

/-- The length is positive. -/
theorem IsWallCentre.collarScale_pos (s : Canon.TopologicalSimplex a.len) :
    0 < collarScale σ c s :=
  (h.pointValue_last s).1

/-- It varies continuously. -/
theorem IsWallCentre.continuous_collarScale : Continuous (collarScale σ c) := by
  have hσ := h.isPatchedAround
  have hv : Continuous fun s ↦ value σ ⟨(c s, s), hσ.mem s⟩ :=
    (σ.str : TangentField (labelType (n + 1)) σ.family.total).continuous_value.comp
      ((hσ.continuous.prodMk continuous_id).subtype_mk _)
  refine ((continuous_apply 0).comp (continuous_fst.comp
    ((continuous_apply (Fin.last n)).comp (continuous_fst.comp hv)))).congr fun s ↦ ?_
  rw [collarScale, pointValue_eq σ c (hσ.mem s)]
  rfl

/-- The frame at the centre has no last time. -/
theorem IsWallCentre.pointValue_snd_last (s : Canon.TopologicalSimplex a.len) (i : Fin (n + 1)) :
    ((pointValue σ c s).1 i).2 (Fin.last n) = 0 := by
  obtain ⟨c', hc, hcrit, -⟩ := h.hasMorseCentre.exists_chart_centre s
  rw [pointValue_eq σ c (h.isPatchedAround.mem s)]
  exact (CobordismGeneral.fderiv_time_eq_zero_iff hc _).1 hcrit i

/-- The coordinates use the first position. -/
theorem IsWallCentre.zero_lt_pointBound : 0 < pointBound σ := by
  set s : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
  by_contra h0
  obtain ⟨hpos, hv⟩ := h.pointValue_last s
  have hσ := h.isPatchedAround
  have hmem : (pointValue σ c s).1 (Fin.last n) ∈ verticalTangent σ.family.total (c s, s) := by
    rw [← (hσ.pointValue_fst s).2]
    exact Submodule.subset_span (mem_range_self _)
  have e := congrArg (fun v : Bordism.Ambient (n + 1) ↦ v.1 0)
    (inclLinear_projLinear_of_mem_tangent (hσ.mem s) hmem)
  simp only [hv, projLinear, inclLinear] at e
  simp [h0, hpos.ne] at e

/-- The last vector of the frame read in the coordinates. -/
theorem IsWallCentre.projLinear_pointValue_last (s : Canon.TopologicalSimplex a.len) :
    projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 (Fin.last n)) =
      (Pi.single (⟨0, h.zero_lt_pointBound⟩ : Fin (pointBound σ)) (collarScale σ c s), 0) := by
  rw [(h.pointValue_last s).2]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp only [projLinear]
  rcases eq_or_ne j (⟨0, h.zero_lt_pointBound⟩ : Fin (pointBound σ)) with rfl | hj
  · simp
  · have hj' : (j : ℕ) ≠ 0 := fun e ↦ hj (Fin.ext e)
    simp [hj, hj']

/-- **The first position is a positive multiple of the last coordinate.** -/
theorem IsWallCentre.fst_eq_collarScale_mul (s : Canon.TopologicalSimplex a.len)
    (e : Bordism.Ambient (n + 1)) :
    e.1 0 = collarScale σ c s * coordAt σ c s e (Fin.last n) := by
  set v := fun i ↦ projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 i)
  set d := projLinear (n + 1) (pointBound σ) e - projLinear (n + 1) (pointBound σ) (c s)
  have hli : LinearIndependent ℝ v := (h.isPatchedAround.pointValue_fst s).1
  set a₀ := collarScale σ c s
  have hpos := h.collarScale_pos s
  have hdot : ∀ x, dotMap (v (Fin.last n)) x = a₀ * x.1 ⟨0, h.zero_lt_pointBound⟩ := fun x ↦ by
    simp only [v, h.projLinear_pointValue_last s, dotMap_apply]
    simp [Pi.single_apply, a₀]
  have hrow : ∀ j, dotGram v (Fin.last n) j =
      if j = Fin.last n then a₀ * a₀ else 0 := fun j ↦ by
    change dotMap (v (Fin.last n)) (v j) = _
    rw [hdot]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [v, h.projLinear_pointValue_last s, a₀]
    · have h0 := h.hasCollar.frame_tangent ⟨(c s, s), h.isPatchedAround.mem s⟩ (h.fst_zero s) i
      simp only [v, pointValue_eq σ c (h.isPatchedAround.mem s)]
      simp [projLinear, h0, Fin.castSucc_ne_last]
  have hy : dotGram v *ᵥ coordAt σ c s e = fun i ↦ dotMap (v i) d := by
    rw [coordAt, pointCoords, frameCoords_apply, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_dotGram hli), one_mulVec]
  have key := congrFun hy (Fin.last n)
  simp only [hdot, mulVec, dotProduct, hrow, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at key
  have hd : d.1 ⟨0, h.zero_lt_pointBound⟩ = e.1 0 := by
    simp [d, projLinear, h.fst_zero s]
  rw [hd] at key
  exact (mul_left_cancel₀ hpos.ne' ((mul_assoc _ _ _).symm.trans key)).symm

/-- The first position at a point over a vector. -/
theorem IsWallCentre.fst_coordPoint {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) :
    (coordPoint σ c q).1 0 = collarScale σ c q.2 * q.1 (Fin.last n) := by
  rw [h.fst_eq_collarScale_mul q.2, (h.isPatchedAround.coordPoint_spec hq).2.1]

/-- The move onto the wall puts the last coordinate to zero. -/
theorem IsWallCentre.coordAt_collarShear (s : Canon.TopologicalSimplex a.len)
    (e : Bordism.Ambient (n + 1)) :
    coordAt σ c s (collarShear n e) = wallCoords (coordAt σ c s e) := by
  set v := fun i ↦ projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 i) with hv
  set a₀ := collarScale σ c s
  have hpos := h.collarScale_pos s
  have hli : LinearIndependent ℝ v := (h.isPatchedAround.pointValue_fst s).1
  set d : (Fin (pointBound σ) → ℝ) × Coord (n + 1) :=
    (Pi.single ⟨0, h.zero_lt_pointBound⟩ (e.1 0), Pi.single (Fin.last n) (e.1 0 ^ 2))
  have hshear : projLinear (n + 1) (pointBound σ) (collarShear n e) =
      projLinear (n + 1) (pointBound σ) e - d := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
    · simp only [projLinear, collarShear, d]
      rcases eq_or_ne j (⟨0, h.zero_lt_pointBound⟩ : Fin (pointBound σ)) with rfl | hj
      · simp
      · have hj' : (j : ℕ) ≠ 0 := fun e ↦ hj (Fin.ext e)
        simp [hj, hj']
    · simp only [projLinear, collarShear, d]
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp
      · simp [hr]
  have hdots : ∀ i, dotMap (v i) d = dotMap (v i) ((e.1 0 / a₀) • v (Fin.last n)) := fun i ↦ by
    simp only [v, d, h.projLinear_pointValue_last s, dotMap_apply]
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Prod.smul_fst, Prod.smul_snd, Pi.zero_apply, Finset.sum_const_zero,
      Pi.smul_apply, smul_eq_mul]
    have h2 : (projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 i)).2 (Fin.last n) = 0 :=
      h.pointValue_snd_last s i
    simp only [h2, zero_mul, add_zero]
    rw [div_mul_cancel₀ _ hpos.ne']
  have hd : frameCoords v d = Pi.single (Fin.last n) (e.1 0 / a₀) := by
    rw [CobordismGeneral.Sites.frameCoords_congr (e' := (e.1 0 / a₀) • v (Fin.last n))
      (fun _ _ ↦ rfl) hdots]
    have hc := frameCoords_combination hli (Pi.single (Fin.last n) (e.1 0 / a₀))
    rwa [Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ by simp [hi]) (by simp),
      Pi.single_eq_same] at hc
  have hlast : e.1 0 / a₀ = coordAt σ c s e (Fin.last n) := by
    rw [h.fst_eq_collarScale_mul s e, mul_div_cancel_left₀ _ hpos.ne']
  have hsplit : coordAt σ c s (collarShear n e) =
      coordAt σ c s e - Pi.single (Fin.last n) (e.1 0 / a₀) := by
    rw [← hd]
    simp only [coordAt, hshear]
    rw [sub_right_comm, map_sub]
    rfl
  rw [hsplit, hlast]
  funext r
  rcases eq_or_ne r (Fin.last n) with rfl | hr
  · simp [wallCoords]
  · simp [wallCoords, hr]

/-- The points over vectors move continuously. -/
theorem IsWallCentre.continuousAt_coordPoint {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) : ContinuousAt (coordPoint σ c) q := by
  have hσ := h.isPatchedAround
  refine ((inclLinear (n + 1) (pointBound σ)).continuous.continuousAt.comp
    (hσ.isSmoothAlongFibres_coordPoint.continuousOn.continuousAt
      (hσ.isOpen_coordDomain.mem_nhds hq))).congr_of_eventuallyEq ?_
  filter_upwards [hσ.isOpen_coordDomain.mem_nhds hq] with q' hq'
  exact (inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq').1).symm

/-- Next to a point over a vector the members consist of points over their coordinates. -/
theorem IsWallCentre.eventually_coordPoint_eq
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ c) :
    ∀ᶠ z in 𝓝 ((coordPoint σ c q, q.2) : Point (n + 1) a.len), z ∈ σ.family.total →
      (coordAt σ c z.2 z.1, z.2) ∈ coordDomain σ c ∧
        coordPoint σ c (coordAt σ c z.2 z.1, z.2) = z.1 := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have hev := CobordismLow.Sites.eventually_exists_of_immersion
    σ.family.isBordismFamily_total.exists_chart.choose_spec.2 (Module.finrank_fin_fun ℝ)
    hσ.isOpen_coordDomain hσ.isSmoothAlongFibres_coordPoint (fun q' hq' ↦ by
      change inclPoint (pointBound σ) (pointMap σ c q', q'.2) ∈ σ.family.total
      exact (hW.mem_inter hq').2) hq (hW.injective_fibreDeriv q hq)
    (hσ.isOpen_coordDomain.mem_nhds hq)
  have hπ : Continuous fun p : Point (n + 1) a.len ↦
      ((projLinear (n + 1) (pointBound σ) p.1, p.2) :
        ((Fin (pointBound σ) → ℝ) × Coord (n + 1)) × Canon.TopologicalSimplex a.len) := by
    fun_prop
  filter_upwards [(hπ.tendsto ((coordPoint σ c q, q.2) : Point (n + 1) a.len)).eventually hev]
    with z hz hzt
  have hback := inclLinear_projLinear_pointBound hzt
  obtain ⟨v, hv, hve⟩ := hz (by
    change inclPoint (pointBound σ) _ ∈ σ.family.total
    rw [inclPoint_eq, hback]
    exact hzt)
  obtain ⟨hmem, hread, -⟩ := hσ.coordPoint_spec hv
  have hpt : coordPoint σ c (v, z.2) = z.1 := by
    rw [← inclLinear_projLinear_pointBound hmem, show projLinear (n + 1) (pointBound σ)
      (coordPoint σ c (v, z.2)) = projLinear (n + 1) (pointBound σ) z.1 from hve, hback]
  rw [hpt] at hread
  exact hread.symm ▸ ⟨hv, hpt⟩

/-- **The move onto the wall in the coordinates**: near vectors on the wall the points over
vectors lie over those with last coordinate zero. -/
theorem IsWallCentre.eventually_collarShear {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) (h0 : q.1 (Fin.last n) = 0) :
    ∀ᶠ q' in 𝓝 q, (wallCoords q'.1, q'.2) ∈ coordDomain σ c ∧
      collarShear n (coordPoint σ c q') = coordPoint σ c (wallCoords q'.1, q'.2) := by
  have hσ := h.isPatchedAround
  have hx : (coordPoint σ c q).1 0 = 0 := by rw [h.fst_coordPoint hq, h0, mul_zero]
  have hp : Tendsto (fun q' ↦ ((coordPoint σ c q', q'.2) : Point (n + 1) a.len)) (𝓝 q)
      (𝓝 (coordPoint σ c q, q.2)) :=
    (h.continuousAt_coordPoint hq).prodMk continuousAt_snd
  filter_upwards [hσ.isOpen_coordDomain.mem_nhds hq,
    hp.eventually (h.hasCollar.product ⟨_, (hσ.coordPoint_spec hq).1⟩ hx),
    ((tendsto_collarShear n (p := ((coordPoint σ c q, q.2) : Point (n + 1) a.len)) hx).comp
      hp).eventually (h.eventually_coordPoint_eq hq)] with q' hq' hiff hpt
  obtain ⟨hmem, hread, -⟩ := hσ.coordPoint_spec hq'
  obtain ⟨hd, he⟩ := hpt (hiff.1 hmem)
  simp only [Function.comp_apply, h.coordAt_collarShear, hread] at hd he
  exact ⟨hd, he.symm⟩

/-- **The times near the wall** do not see the last coordinate, but for its square in the last
time. -/
theorem IsWallCentre.eventually_times {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) (h0 : q.1 (Fin.last n) = 0) :
    ∀ᶠ q' in 𝓝 q, (wallCoords q'.1, q'.2) ∈ coordDomain σ c ∧
      lowerAt σ c q' = lowerAt σ c (wallCoords q'.1, q'.2) ∧
      heightAt σ c q' = heightAt σ c (wallCoords q'.1, q'.2) +
        (collarScale σ c q'.2 * q'.1 (Fin.last n)) ^ 2 := by
  filter_upwards [h.eventually_collarShear hq h0,
    h.isPatchedAround.isOpen_coordDomain.mem_nhds hq] with q' ⟨hd, he⟩ hq'
  refine ⟨hd, funext fun j ↦ ?_, ?_⟩
  · have := congrFun (congrArg Prod.snd he) j.castSucc
    simp only [collarShear, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
      Function.update_of_ne] at this
    simp [lowerAt, this]
  · have := congrFun (congrArg Prod.snd he) (Fin.last n)
    simp only [collarShear, Function.update_self, h.fst_coordPoint hq'] at this
    simp only [heightAt, ← this]
    ring

/-- The lower times at the centre do not change along the last coordinate. -/
theorem IsWallCentre.fibreDeriv_lowerAt_last (s : Canon.TopologicalSimplex a.len) :
    fibreDeriv (lowerAt σ c) (0, s) (Pi.single (Fin.last n) 1) = 0 := by
  have hσ := h.isPatchedAround
  have hd : HasFDerivAt (fun x ↦ lowerAt σ c (x, s)) (fibreDeriv (lowerAt σ c) (0, s))
      (Function.update (0 : Coord (n + 1)) (Fin.last n) 0) := by
    rw [show Function.update (0 : Coord (n + 1)) (Fin.last n) 0 = 0
        from Function.update_eq_self _ _]
    exact hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt (q := (0, s)) (hσ.zero_mem_coordDomain s)
  have hline := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update (0 : Coord (n + 1)) (Fin.last n) 0)
  have hc : Tendsto (fun y : ℝ ↦ ((Function.update (0 : Coord (n + 1)) (Fin.last n) y, s) :
      Coord (n + 1) × Canon.TopologicalSimplex a.len)) (𝓝 0) (𝓝 (0, s)) :=
    (((continuous_const.update _ continuous_id)).prodMk continuous_const).tendsto' _ _ (by simp)
  refine hline.unique ((hasDerivAt_const (0 : ℝ) (0 : Coord n)).congr_of_eventuallyEq ?_)
  filter_upwards [hc.eventually (h.eventually_times (hσ.zero_mem_coordDomain s) rfl)] with y hy
  simpa [wallCoords, hσ.lowerAt_zero] using hy.2.1

/-- Near the centre the last time moves along the last coordinate as its square. -/
theorem IsWallCentre.fibreDeriv_heightAt_eventually (s : Canon.TopologicalSimplex a.len) :
    ∀ᶠ u in 𝓝 (0 : Coord (n + 1)),
      fibreDeriv (heightAt σ c) (u, s) (Pi.single (Fin.last n) 1) =
        2 * collarScale σ c s ^ 2 * u (Fin.last n) := by
  have hσ := h.isPatchedAround
  have hev := ((Continuous.prodMk_left s).tendsto (0 : Coord (n + 1))).eventually
    ((h.eventually_times (hσ.zero_mem_coordDomain s) rfl).and
      (hσ.isOpen_coordDomain.mem_nhds (hσ.zero_mem_coordDomain s))).eventually_nhds
  filter_upwards [hev] with u hu
  have hd : HasFDerivAt (fun x ↦ heightAt σ c (x, s)) (fibreDeriv (heightAt σ c) (u, s))
      (Function.update u (Fin.last n) (u (Fin.last n))) := by
    rw [Function.update_eq_self]
    exact hσ.isSmoothAlongFibres_heightAt.hasFDerivAt (q := (u, s)) hu.self_of_nhds.2
  have hline := hd.comp_hasDerivAt (u (Fin.last n)) (hasDerivAt_update u (Fin.last n) _)
  have hsq : HasDerivAt (fun y : ℝ ↦ heightAt σ c (wallCoords u, s) + (collarScale σ c s * y) ^ 2)
      (2 * collarScale σ c s ^ 2 * u (Fin.last n)) (u (Fin.last n)) :=
    ((((hasDerivAt_id _).const_mul _).pow 2).const_add _).congr_deriv (by simp; ring)
  refine hline.unique (hsq.congr_of_eventuallyEq ?_)
  have hc : Tendsto (fun y : ℝ ↦ ((Function.update u (Fin.last n) y, s) :
      Coord (n + 1) × Canon.TopologicalSimplex a.len)) (𝓝 (u (Fin.last n))) (𝓝 (u, s)) :=
    (((continuous_const.update _ continuous_id)).prodMk continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hc.eventually hu] with y hy
  simpa [wallCoords] using hy.1.2.2

/-- **The second derivative at the centre along the last coordinate.** -/
theorem IsWallCentre.fibreDeriv_heightAt_last (s : Canon.TopologicalSimplex a.len)
    (v : Coord (n + 1)) :
    fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v (Pi.single (Fin.last n) 1) =
        2 * collarScale σ c s ^ 2 * v (Fin.last n) ∧
      fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) (Pi.single (Fin.last n) 1) v =
        2 * collarScale σ c s ^ 2 * v (Fin.last n) := by
  have hσ := h.isPatchedAround
  have hdd := (hσ.isSmoothAlongFibres_heightAt.fibreDeriv hσ.isOpen_coordDomain).hasFDerivAt
    (q := (0, s)) (hσ.zero_mem_coordDomain s)
  have h₁ := hdd.clm_apply (hasFDerivAt_const (Pi.single (Fin.last n) (1 : ℝ) : Coord (n + 1)) 0)
  have h₂ : HasFDerivAt (fun u ↦ fibreDeriv (heightAt σ c) (u, s) (Pi.single (Fin.last n) 1))
      ((2 * collarScale σ c s ^ 2) • ContinuousLinearMap.proj (Fin.last n)) (0 : Coord (n + 1)) :=
    (((2 * collarScale σ c s ^ 2) •
      (ContinuousLinearMap.proj (Fin.last n) :
        Coord (n + 1) →L[ℝ] ℝ)).hasFDerivAt).congr_of_eventuallyEq
      ((h.fibreDeriv_heightAt_eventually s).mono fun u hu ↦ by simp [hu])
  have e := DFunLike.congr_fun (h₁.unique h₂) v
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at e
  exact ⟨e, (h.hasMorseCentre.fibreDeriv_fibreDeriv_heightAt_comm s _ v).trans e⟩

/-- **The zoomed times near the wall.** -/
theorem IsWallCentre.zoomTimes_product
    {q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ)}
    (hq : (q.2.2 • q.1, q.2.1) ∈ coordDomain σ c) (h0 : q.1 (Fin.last n) = 0) :
    ∀ᶠ q' in 𝓝 q, Function.update (zoomTimes σ c k q') (Fin.last n)
        (zoomTimes σ c k q' (Fin.last n) -
          (collarScale σ c q'.2.1 * q'.1 (Fin.last n)) ^ 2) =
      zoomTimes σ c k (wallCoords q'.1, q'.2) := by
  have hσ := h.isPatchedAround
  have hπ : Continuous fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ) ↦
      ((q.2.2 • q.1, q.2.1) : Coord (n + 1) × Canon.TopologicalSimplex a.len) := by fun_prop
  filter_upwards [(hπ.tendsto q).eventually ((h.eventually_times hq (by simp [h0])).and
    (hσ.isOpen_coordDomain.mem_nhds hq))] with ⟨w, s, r⟩ ⟨⟨hWd, hlow, hh⟩, hd⟩
  simp only at hWd hlow hh hd
  have hW : wallCoords (r • w) = r • wallCoords w := funext fun i ↦ by
    rcases eq_or_ne i (Fin.last n) with rfl | hi <;> simp [wallCoords, *]
  rw [hW] at hWd hlow hh
  have hsplit : wallCoords w + w (Fin.last n) • (Pi.single (Fin.last n) 1 : Coord (n + 1)) = w :=
    funext fun i ↦ by
      rcases eq_or_ne i (Fin.last n) with rfl | hi <;> simp [wallCoords, *]
  have hseg : ∀ {y : Coord (n + 1)}, (r • y, s) ∈ coordDomain σ c →
      ∀ u ∈ Icc (0 : ℝ) 1, ((r * u) • y, s) ∈ coordDomain σ c := fun hy u hu ↦ by
    rw [mul_comm, ← smul_smul]
    exact smul_mem_coordDomain hy (by rw [abs_of_nonneg hu.1]; exact hu.2)
  refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Function.update_self, zoomTimes_last, zoomTimes_last]
    suffices zoom (heightAt σ c) (w, s, r) - (collarScale σ c s * w (Fin.last n)) ^ 2 =
        zoom (heightAt σ c) (wallCoords w, s, r) by
      dsimp only
      linarith
    rcases eq_or_ne r 0 with rfl | hr
    · rw [zoom_zero, zoom_zero]
      set B := fibreDeriv (fibreDeriv (heightAt σ c)) (0, s)
      have hB : ∀ v, B (Pi.single (Fin.last n) 1) v = _ :=
        fun v ↦ (h.fibreDeriv_heightAt_last s v).2
      have hB' : ∀ v, B v (Pi.single (Fin.last n) 1) = _ :=
        fun v ↦ (h.fibreDeriv_heightAt_last s v).1
      conv_lhs => rw [← hsplit]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hB, hB',
        Pi.add_apply, Pi.smul_apply, Collar.wallCoords_last, Pi.single_eq_same]
      ring
    · have hcrit := h.hasMorseCentre.isRowCriticalFamily.critical s
      have hsm := hσ.isSmoothAlongFibres_heightAt
      have e₁ := sq_mul_zoom_of_mem hσ.isOpen_coordDomain hsm hcrit (hseg hd)
      have e₂ := sq_mul_zoom_of_mem hσ.isOpen_coordDomain hsm hcrit (hseg hWd)
      refine mul_left_cancel₀ (pow_ne_zero 2 hr) ?_
      rw [mul_sub, e₁, e₂, hσ.heightAt_zero, hh]
      simp
      ring
  · rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
    rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · rw [zoomTimes_untimed _ hj, zoomTimes_untimed _ hj]
      simp [congrFun hlow j]
    · rw [zoomTimes_timed _ ⟨j, hj⟩, zoomTimes_timed _ ⟨j, hj⟩]
      refine congrArg (_ + ·) ?_
      rcases eq_or_ne r 0 with rfl | hr
      · rw [rowZoom_zero, rowZoom_zero, h.hasMorseCentre.fibreDeriv_timedAt_zero,
          h.hasMorseCentre.fibreDeriv_timedAt_zero]
        conv_lhs => rw [← hsplit]
        simp [h.fibreDeriv_lowerAt_last s]
      · have hsm := hσ.isSmoothAlongFibres_timedAt k
        have e₁ := smul_rowZoom hσ.isOpen_coordDomain hsm (hseg hd)
        have e₂ := smul_rowZoom hσ.isOpen_coordDomain hsm (hseg hWd)
        have e : timedAt σ c k (r • w, s) = timedAt σ c k (r • wallCoords w, s) :=
          funext fun l ↦ congrFun hlow l.1
        rw [e, ← e₂] at e₁
        exact congrFun (smul_right_injective (CobordismGeneral.Generation.TimedDir n k → ℝ) hr
          e₁) ⟨j, hj⟩

/-- The derivative of the first position. -/
theorem IsWallCentre.fst_fibreDeriv_pointMap {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) (v : Coord (n + 1)) :
    (inclLinear (n + 1) (pointBound σ) (fibreDeriv (pointMap σ c) q v)).1 0 =
      collarScale σ c q.2 * v (Fin.last n) := by
  have hσ := h.isPatchedAround
  let L : (Fin (pointBound σ) → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Coord (n + 1)))).comp
        (inclLinear (n + 1) (pointBound σ))
  let M : Coord (n + 1) →L[ℝ] ℝ := collarScale σ c q.2 • ContinuousLinearMap.proj (Fin.last n)
  have hd := L.hasFDerivAt.comp q.1 (hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt hq)
  have hM : HasFDerivAt (fun x ↦ L (pointMap σ c (x, q.2))) M q.1 :=
    M.hasFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [(Continuous.prodMk_left q.2).continuousAt.preimage_mem_nhds
        (hσ.isOpen_coordDomain.mem_nhds hq)] with x hx
      change (inclLinear (n + 1) _ (projLinear (n + 1) _ (coordPoint σ c (x, q.2)))).1 0 = _
      rw [inclLinear_projLinear_pointBound (hσ.coordPoint_spec hx).1, h.fst_coordPoint hx]
      rfl)
  exact DFunLike.congr_fun (hd.unique hM) v

/-- On the wall the last coordinate vector goes along the collar. -/
theorem IsWallCentre.fibreDeriv_pointMap_single
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) (h0 : q.1 (Fin.last n) = 0) :
    inclLinear (n + 1) (pointBound σ)
        (fibreDeriv (pointMap σ c) q (Pi.single (Fin.last n) 1)) =
      (Pi.single 0 (collarScale σ c q.2), 0) := by
  have hσ := h.isPatchedAround
  set a₀ := collarScale σ c q.2
  set d₁ : Bordism.Ambient (n + 1) := (Pi.single 0 a₀, 0)
  set d₂ : Bordism.Ambient (n + 1) := (0, Pi.single (Fin.last n) (a₀ ^ 2))
  have hd : HasFDerivAt (fun x ↦ projLinear (n + 1) (pointBound σ) (coordPoint σ c (x, q.2)))
      (fibreDeriv (pointMap σ c) q) (Function.update q.1 (Fin.last n) 0) := by
    rw [← h0, Function.update_eq_self]
    exact hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt hq
  have hline := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update q.1 (Fin.last n) 0)
  have hc : Tendsto (fun y : ℝ ↦ ((Function.update q.1 (Fin.last n) y, q.2) :
      Coord (n + 1) × Canon.TopologicalSimplex a.len)) (𝓝 0) (𝓝 q) :=
    (((continuous_const.update _ continuous_id)).prodMk continuous_const).tendsto' _ _
      (by simp [← h0])
  set P := projLinear (n + 1) (pointBound σ)
  have hcurve : HasDerivAt (fun y : ℝ ↦ P (coordPoint σ c q) + (y • P d₁ + y ^ 2 • P d₂)) (P d₁)
      0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const (P d₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (P d₂))).const_add _).congr_deriv (by simp)
  have e := hline.unique (hcurve.congr_of_eventuallyEq (by
    filter_upwards [hc.eventually ((h.eventually_collarShear hq h0).and
      (hσ.isOpen_coordDomain.mem_nhds hq))] with y hy
    obtain ⟨⟨-, hy⟩, hyd⟩ := hy
    rw [wallCoords, Function.update_idem, ← h0, Function.update_eq_self] at hy
    have hfst : (coordPoint σ c (Function.update q.1 (Fin.last n) y, q.2)).1 0 = a₀ * y := by
      rw [h.fst_coordPoint hyd]
      simp [a₀]
    have hpt : coordPoint σ c (Function.update q.1 (Fin.last n) y, q.2) =
        coordPoint σ c q + (y • d₁ + y ^ 2 • d₂) := by
      have hx : (coordPoint σ c q).1 0 = 0 := by rw [h.fst_coordPoint hq, h0, mul_zero]
      refine eq_of_collarShear_eq ?_ ?_
      · rw [hy]
        refine (Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)).symm
        · rcases eq_or_ne j 0 with rfl | hj
          · simp [collarShear, hx]
          · simp [collarShear, d₁, d₂, hj]
        · rcases eq_or_ne r (Fin.last n) with rfl | hr
          · simp [collarShear, d₁, d₂, hx]
            ring
          · simp [collarShear, d₁, d₂, hr]
      · rw [hfst]
        simp [d₁, d₂, hx, mul_comm]
    change P (coordPoint σ c _) = _
    rw [hpt, map_add, map_add, map_smul, map_smul]))
  rw [e]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rw [inclLinear_fst]
  split_ifs with hj
  · rfl
  · have hj0 : j ≠ 0 := fun e ↦ hj (e ▸ h.zero_lt_pointBound)
    simp [d₁, hj0]

/-- **On the wall the first vectors of the frame are in the hyperplane.** -/
theorem IsWallCentre.coordinateFrame_tangent
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ c)
    (h0 : q.1 (Fin.last n) = 0) (j : Fin n) :
    coordinateFrame σ (pointMap σ c) q j.castSucc (Fin.last n) = 0 := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have e := hW.fibreDeriv_frame hq j.castSucc
  have hx : (inclPoint (pointBound σ) (pointMap σ c q, q.2)).1.1 0 = 0 := by
    rw [inclPoint_eq, pointMap, inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq).1,
      h.fst_coordPoint hq, h0, mul_zero]
  have hv := h.hasCollar.frame_tangent ⟨_, (hW.mem_inter hq).2⟩ hx j
  rw [← e, h.fst_fibreDeriv_pointMap hq] at hv
  exact (mul_eq_zero.1 hv).resolve_left (h.collarScale_pos q.2).ne'

/-- **The last one is a positive multiple of the last coordinate vector.** -/
theorem IsWallCentre.coordinateFrame_normal
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ coordDomain σ c)
    (h0 : q.1 (Fin.last n) = 0) :
    ∃ l > 0, coordinateFrame σ (pointMap σ c) q (Fin.last n) = Pi.single (Fin.last n) l := by
  have hσ := h.isPatchedAround
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have hx : (inclPoint (pointBound σ) (pointMap σ c q, q.2)).1.1 0 = 0 := by
    rw [inclPoint_eq, pointMap, inclLinear_projLinear_pointBound (hσ.coordPoint_spec hq).1,
      h.fst_coordPoint hq, h0, mul_zero]
  obtain ⟨l, hl, hv⟩ := h.hasCollar.frame_normal ⟨_, (hW.mem_inter hq).2⟩ hx
  have hpos := h.collarScale_pos q.2
  refine ⟨l / collarScale σ c q.2, div_pos hl hpos, hW.injective_fibreDeriv q hq
    (LeftInverse.injective projLinear_inclLinear ((hW.fibreDeriv_frame hq _).trans (hv.trans ?_)))⟩
  rw [show Pi.single (Fin.last n) (l / collarScale σ c q.2) =
      (l / collarScale σ c q.2) • (Pi.single (Fin.last n) 1 : Coord (n + 1)) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, map_smul,
    h.fibreDeriv_pointMap_single hq h0, Prod.smul_mk, ← Pi.single_smul', smul_eq_mul, smul_zero,
    div_mul_cancel₀ _ hpos.ne']

end CobordismProgram.Transfer
