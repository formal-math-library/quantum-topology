import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentreData
import Canon.CobordismGeneral.Generation.Proofs.Legs.CentreChart
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseBound
import Canon.CobordismGeneral.Generation.Proofs.Models.FrameProjection
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseModel
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# The end of the zoom about a Morse centre

At zoom factor zero a family with a Morse centre reads as quadratic data: the timed lower times are
linear and the last time is half the second derivative at the centre, with the labels there.  When
the data at the centres are allowed at the step and the intervals may be zoomed, these are Morse
data for the framings read at the centres, and their points over the span are within the scale.
They depend on the members and the centres alone.

## Main definitions

* `CobordismGeneral.Generation.HasMorseCentre.zoomData`: the data at zoom factor zero.
* `CobordismGeneral.Generation.HasMorseCentre.zoomFraming`: the framings at the centres.

## Main results

* `CobordismGeneral.Generation.IsZoomWindow.norm_lt_zoomData`: the points over the span.
* `CobordismGeneral.Generation.IsZoomWindow.isMorseData_zoomData`: they are Morse data.
* `CobordismGeneral.Generation.HasMorseCentre.sameAt_zoomData`, `zoomFraming_piece`: naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow Matrix
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo (zoom zoom_zero)
open scoped Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀}

/-- The projection to the timed directions of a step. -/
def timedMask (n k : ℕ) : Coord n →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun j ↦
    if morseStart n k ≤ (j : ℕ) then ContinuousLinearMap.proj j else 0

/-- The values of that projection. -/
theorem timedMask_apply (n k : ℕ) (v : Coord n) (j : Fin n) :
    timedMask n k v j = if morseStart n k ≤ (j : ℕ) then v j else 0 := by
  rw [timedMask, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

namespace HasMorseCentre

variable (h : HasMorseCentre σ c k)
include h

/-- The derivative of the times of the rows is that of the timed lower times. -/
theorem fibreDeriv_timedAt_zero (s : Canon.TopologicalSimplex a.len) (v : Coord (n + 1))
    (j : TimedDir n k) :
    fibreDeriv (timedAt σ c k) (0, s) v j = fibreDeriv (lowerAt σ c) (0, s) v j.1 := by
  have hσ := h.isPatchedAround
  let R : Coord n →L[ℝ] (TimedDir n k → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.1
  have hd := R.hasFDerivAt.comp (0 : Coord (n + 1))
    (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt (q := (0, s)) (hσ.zero_mem_coordDomain s))
  exact congrArg (fun L : Coord (n + 1) →L[ℝ] (TimedDir n k → ℝ) ↦ L v j)
    (((hσ.isSmoothAlongFibres_timedAt k).hasFDerivAt (q := (0, s))
      (hσ.zero_mem_coordDomain s)).unique hd)

/-- **The data at zoom factor zero.** -/
def zoomData (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) :
    QuadraticData n (Canon.TopologicalSimplex a.len) k₀ where
  grid := D
  centre := ⟨fun s ↦ (c s).2, continuous_snd.comp h.continuous⟩
  rows := ⟨fun s ↦ (timedMask n k).comp (fibreDeriv (lowerAt σ c) (0, s)),
    continuous_const.clm_comp ((h.isPatchedAround.isSmoothAlongFibres_lowerAt.fibreDeriv
      h.isPatchedAround.isOpen_coordDomain).continuousOn.comp_continuous
        (Continuous.prodMk_right (0 : Coord (n + 1))) h.isPatchedAround.zero_mem_coordDomain)⟩
  form := ⟨fun s ↦ (2⁻¹ : ℝ) • fibreDeriv (fibreDeriv (heightAt σ c)) (0, s),
    (((h.isPatchedAround.isSmoothAlongFibres_heightAt.fibreDeriv
      h.isPatchedAround.isOpen_coordDomain).fibreDeriv
        h.isPatchedAround.isOpen_coordDomain).continuousOn.comp_continuous
          (Continuous.prodMk_right (0 : Coord (n + 1)))
            h.isPatchedAround.zero_mem_coordDomain).const_smul (2⁻¹ : ℝ)⟩
  label := ⟨fun s ↦ (pointValue σ c s).2,
    (continuous_snd.comp
      ((σ.str : TangentField (labelType (n + 1)) σ.family.total).continuous_value.comp
      ((h.continuous.prodMk continuous_id).subtype_mk fun s ↦ (h.isCentre s).1))).congr
        fun s ↦ congrArg Prod.snd (pointValue_eq σ c (h.isCentre s).1).symm⟩

variable (D)

/-- A row of the data. -/
theorem rows_zoomData (s : Canon.TopologicalSimplex a.len) (v : Coord (n + 1)) (j : Fin n) :
    (h.zoomData D).rows s v j =
      if morseStart n k ≤ (j : ℕ) then fibreDeriv (lowerAt σ c) (0, s) v j else 0 :=
  timedMask_apply n k _ j

/-- An untimed time of the data is that of the centre. -/
theorem zoomData_times_untimed (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) {j : Fin n}
    (hj : (j : ℕ) < morseStart n k) :
    (h.zoomData D).times q j.castSucc = (c q.2).2 j.castSucc := by
  rw [QuadraticData.times_castSucc, rows_zoomData, if_neg hj.not_ge, add_zero]
  rfl

/-- A timed time of the data is the zoomed row at factor zero. -/
theorem zoomData_times_timed (u : Coord (n + 1)) (s : Canon.TopologicalSimplex a.len)
    (j : TimedDir n k) : (h.zoomData D).times (u, s) j.1.castSucc =
      (c s).2 j.1.castSucc + rowZoom (timedAt σ c k) (u, s, 0) j := by
  rw [QuadraticData.times_castSucc, rows_zoomData, if_pos j.2, rowZoom_zero,
    h.fibreDeriv_timedAt_zero]
  rfl

/-- The last time of the data is the zoomed last time at factor zero. -/
theorem zoomData_times_last (u : Coord (n + 1)) (s : Canon.TopologicalSimplex a.len) :
    (h.zoomData D).times (u, s) (Fin.last n) =
      (c s).2 (Fin.last n) + zoom (heightAt σ c) (u, s, 0) := by
  rw [QuadraticData.times_last, zoom_zero]
  rfl

/-- The second derivative at the centre is symmetric. -/
theorem fibreDeriv_fibreDeriv_heightAt_comm (s : Canon.TopologicalSimplex a.len)
    (v w : Coord (n + 1)) : fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v w =
      fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) w v :=
  ((h.isPatchedAround.isSmoothAlongFibres_heightAt.1 (0, s)
    (h.isPatchedAround.zero_mem_coordDomain s)).isSymmSndFDerivAt (by simp; decide)).eq v w

/-- The differential of the last time of the data is the second derivative at the centre. -/
theorem form_zoomData_add (s : Canon.TopologicalSimplex a.len) (v w : Coord (n + 1)) :
    (h.zoomData D).form s v w + (h.zoomData D).form s w v =
      fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v w := by
  change (2⁻¹ : ℝ) * fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v w +
    (2⁻¹ : ℝ) * fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) w v = _
  rw [h.fibreDeriv_fibreDeriv_heightAt_comm s w v]
  ring

variable {D} (hk : k ≤ n + 1)
  (hdata : ∀ s, IsCriticalIn (IsMorseStepData k) σ ⟨(c s, s), (h.isCentre s).1⟩)
include hk hdata

/-- The centres are Morse points of the index. -/
theorem isCriticalIn_isMorse (s : Canon.TopologicalSimplex a.len) :
    IsCriticalIn (fun J ↦ J.IsMorse k) σ ⟨(c s, s), (h.isCentre s).1⟩ := by
  intro c' hc hcrit
  have h₁ := (hdata s c' hc hcrit).1
  have h₂ : morseFormPart n k σ univ := h.form
  have h₃ := not_isInFiltration_morseFormPart (σ := σ) hk h₂
  exact CriticalData.IsBeforeBirths.isMorse_of_not h₁ (h₃ _ c' hc hcrit)

/-- The rows read at the centres are independent. -/
theorem linearIndependent_readAt_centre (s : Canon.TopologicalSimplex a.len) :
    LinearIndependent ℝ
      (readAt (fun J ↦ J.framingRows k) σ ⟨(c s, s), (h.isCentre s).1⟩) := by
  obtain ⟨c', hc, hcrit, -⟩ := h.exists_chart_centre s
  have hJ := h.isCriticalIn_isMorse hk hdata s c' hc hcrit
  rw [readAt_eq (isReadable_framingRows k) (p := ⟨(c s, s), (h.isCentre s).1⟩) hc hcrit]
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hJ ⊢
  exact linearIndependent_framingRows_ofJet ⟨_, chartJet_symm hc.contDiffAt_snd _⟩ hJ

/-- The framings at the centres. -/
def zoomFraming : C(Canon.TopologicalSimplex a.len, FramingSpace k (n + 1)) where
  toFun s := ⟨readAt (fun J ↦ J.framingRows k) σ ⟨(c s, s), (h.isCentre s).1⟩,
    h.linearIndependent_readAt_centre hk hdata s⟩
  continuous_toFun :=
    (continuous_readAt (isReadable_framingRows k)
      ((h.continuous.prodMk continuous_id).subtype_mk fun s ↦ (h.isCentre s).1)
      h.isCentre (h.isCriticalIn_isMorse hk hdata)).subtype_mk _

/-- **The data have the shape of a Morse point with slope**, and their labels project to the
framings. -/
theorem isMorseShape_zoomData (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀)
    (s : Canon.TopologicalSimplex a.len) :
    IsMorseShape (h.zoomFraming hk hdata s) ((h.zoomData D).rows s) ((h.zoomData D).form s) ∧
      ∀ i : Fin k, frameProjection (h.zoomFraming hk hdata s).1
        ((h.zoomData D).label s (i.castLE hk)) = (h.zoomFraming hk hdata s).1 i := by
  obtain ⟨c', hc, hcrit, hJ'⟩ := h.exists_chart_centre s
  set lab := (value σ ⟨(c s, s), (h.isCentre s).1⟩).2
  obtain ⟨hhess, hslope⟩ := hJ' lab
  set J := criticalData c' lab with hJdef
  have hreg : J.IsRegular := by
    rw [hJdef, criticalData_eq_ofJet hc.contDiffAt_snd]
    exact isRegular_ofJet ⟨_, chartJet_symm hc.contDiffAt_snd _⟩
  obtain ⟨_, M, hM, hneg, hpos, -⟩ :=
    (CriticalData.isMorse_iff hreg).1 (h.isCriticalIn_isMorse hk hdata s c' hc hcrit)
  set B := h.zoomFraming hk hdata s
  have hrow : ∀ i : Fin k, B.1 i = M *ᵥ lab (i.castLE hk) := fun i ↦ by
    change readAt (fun J ↦ J.framingRows k) σ ⟨(c s, s), (h.isCentre s).1⟩ i = _
    rw [readAt_eq (isReadable_framingRows k) (p := ⟨(c s, s), (h.isCentre s).1⟩) hc hcrit,
      CriticalData.framingRows_eq hk, CriticalData.framingProjection_eq hM (Or.inl hneg)]
    rfl
  have hP : ∀ u, frameProjection B.1 u = M *ᵥ u :=
    frameProjection_eq_mulVec hM B.2 fun i ↦ by rw [hrow, mulVec_mulVec, hM.mul_self]
  have hH : ∀ v w, (h.zoomData D).form s v w = 2⁻¹ * J.hessian v w := fun v w ↦
    congrArg ((2⁻¹ : ℝ) * ·) (hhess v w).symm
  have hsplit := CriticalData.isSplitting_toLin' hreg hM hneg
  refine ⟨⟨fun u w ↦ ?_, fun u hu ↦ ?_, fun u hu h0 ↦ ?_, fun hkn u hu hle ↦ ?_,
    fun u j hj ↦ ?_⟩, fun i ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hsplit.orth u w
    simp only [Matrix.toLin'_apply] at h₁ h₂
    simp only [hH, hP, h₁, h₂, mul_zero, and_self]
  · have := hsplit.neg u (by simpa [hP] using hu)
    simp only [Matrix.toLin'_apply] at this
    rw [hH, hP]
    linarith
  · rw [hH, hreg.hessian_eq]
    exact mul_pos (by norm_num) (hpos u (by rw [← hP, hu]) h0)
  · rw [hH] at hle
    refine lt_of_lt_of_eq ((hdata s c' hc hcrit).2 hkn M hM u hu (by linarith)) ?_
    refine Fintype.sum_of_injective (fun i : Fin k ↦ (⟨n + i - k, by omega⟩ : Fin n))
      (fun i j e ↦ Fin.ext (by simp only [Fin.mk.injEq] at e; omega)) _
      (fun j ↦ (h.zoomData D).rows s u j * timedRow B.1 u j) (fun j hj ↦ ?_) fun i ↦ ?_
    · have hlt : (j : ℕ) + k < n := by
        by_contra hle'
        exact hj ⟨⟨(j : ℕ) + k - n, by omega⟩, Fin.ext (by simp only; omega)⟩
      rw [rows_zoomData, if_neg (by rw [morseStart_of_le hkn]; omega), zero_mul]
    · rw [timedRow_apply_row B.1 u (i := i) (by simp only; omega), hrow, rows_zoomData,
        if_pos (by rw [morseStart_of_le hkn]; simp only; omega), ← hslope]
      congr 2
  · rw [rows_zoomData, if_neg hj.not_ge]
  · change frameProjection B.1 ((pointValue σ c s).2 (i.castLE hk)) = _
    rw [pointValue_eq σ c (h.isCentre s).1, hP, hrow]

omit hk hdata

section Piece

variable {m' : ℕ} {k' : Fin (n + 1) → ℕ} {b : SimplexCategory} {i : ℕ}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k₀ b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  (hτ : Stage.IsPiece i σ τ u) {c' : Canon.TopologicalSimplex b.len → Ambient (n + 1)}
  (h' : HasMorseCentre τ c' k) (hc : ∀ t, c' t = c (u t))
  (hall : ∀ t e, (e, u t) ∈ σ.family.total → (e, t) ∈ τ.family.total)
include hτ hc hall

/-- **Naturality.** A piece with the members and centres of a family has the same data at zoom
factor zero, in the same intervals. -/
theorem sameAt_zoomData {D' : MovingGrid (Canon.TopologicalSimplex b.len) k₀}
    (hlo : ∀ r j t, D'.lo r j t = D.lo r j (u t)) (hhi : ∀ r j t, D'.hi r j t = D.hi r j (u t))
    (t : Canon.TopologicalSimplex b.len) :
    (h'.zoomData D').SameAt t (h.zoomData D) (u t) where
  lo_eq r j := hlo r j t
  hi_eq r j := hhi r j t
  centre_eq := congrArg Prod.snd (hc t)
  rows_eq := congrArg (timedMask n k).comp (congrArg (fun f ↦ fderiv ℝ f 0)
    (funext (h.isPatchedAround.lowerAt_piece hτ h'.isPatchedAround (hc t) (hall t))))
  form_eq := congrArg ((2⁻¹ : ℝ) • ·) (congrArg (fun f ↦ fderiv ℝ (fderiv ℝ f) 0)
    (funext (h.isPatchedAround.heightAt_piece hτ h'.isPatchedAround (hc t) (hall t))))
  label_eq := by
    change (pointValue τ c' t).2 = (pointValue σ c (u t)).2
    rw [pointValue_eq τ c' (h'.isCentre t).1, hτ.value_eq _ (h'.isCentre t).1,
      pointValue_eq σ c (h.isCentre (u t)).1]
    exact congrArg (fun p ↦ (value σ p).2) (Subtype.ext (Prod.ext (hc t) rfl))

omit hall

/-- A piece with the centres of a family has its framings. -/
theorem zoomFraming_piece (hk : k ≤ n + 1)
    (hdata : ∀ s, IsCriticalIn (IsMorseStepData k) σ ⟨(c s, s), (h.isCentre s).1⟩)
    (hdata' : ∀ t, IsCriticalIn (IsMorseStepData k) τ ⟨(c' t, t), (h'.isCentre t).1⟩)
    (t : Canon.TopologicalSimplex b.len) :
    h'.zoomFraming hk hdata' t = h.zoomFraming hk hdata (u t) := by
  refine Subtype.ext ((readAt_piece (isReadable_framingRows k) hτ ⟨(c' t, t), (h'.isCentre t).1⟩
    (h'.isCentre t)).trans ?_)
  exact congrArg (readAt _ σ) (Subtype.ext (Prod.ext (hc t) rfl))

end Piece

end HasMorseCentre

namespace IsZoomWindow

variable {ρ S : Canon.TopologicalSimplex a.len → ℝ} (hw : IsZoomWindow σ c k ρ S D)
  (h : HasMorseCentre σ c k)
include hw

/-- **The points over the span are within the scale.** -/
theorem norm_lt_zoomData {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : (h.zoomData D).times q ∈ D.span q.2) : ‖q.1‖ < ρ q.2 := by
  obtain ⟨w, s⟩ := q
  by_contra! hρ
  have hρS : 0 ≤ ρ s ^ 2 * S s := mul_nonneg (sq_nonneg _) (hw.nonneg s)
  refine (hw.scale s).not_confined_model (hw.nonneg s) hρ
    ⟨(pi_norm_le_iff_of_nonneg hρS).2 fun j ↦ ?_, ?_⟩
  · have e := hw.rows_le s _ hq j
    rwa [h.zoomData_times_timed, add_sub_cancel_left, rowZoom_zero, ← Real.norm_eq_abs] at e
  · have e := abs_le.1 (hw.window_le s _ hq)
    rw [h.zoomData_times_last, add_sub_cancel_left, zoom_zero] at e
    unfold kernelSign
    split_ifs <;> linarith [e.1, e.2]

/-- Over the timed intervals the data are submersive from their direction on. -/
theorem regular_zoomData {w : Coord (n + 1)} {s : Canon.TopologicalSimplex a.len}
    (hq : (h.zoomData D).times (w, s) ∈ D.span s) {i : Fin n} {j : Fin (k₀ i.castSucc + 1)}
    (hj : (h.zoomData D).times (w, s) i.castSucc ∈
      Icc (D.lo i.castSucc j s) (D.hi i.castSucc j s)) (target : Coord (n + 1)) :
    ∃ v, ∀ r, i.castSucc ≤ r →
      profileDeriv (h.zoomData D).rows 0 (h.zoomData D).form (w, s) v r = target r := by
  rcases lt_or_ge (i : ℕ) (morseStart n k) with hi | hi
  · exact (hw.centre_notMem s i.castSucc j (h.zoomData_times_untimed D (w, s) hi ▸ hj)).elim
  let i' : TimedDir n k := ⟨i, hi⟩
  have htime := h.zoomData_times_timed D w s i'
  rw [rowZoom_zero] at htime
  have hd : fibreDeriv (zoom (heightAt σ c)) (w, s, 0) =
      fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) w :=
    fibreDeriv_zoom_at_zero h.isPatchedAround.isSmoothAlongFibres_heightAt
      (h.isPatchedAround.zero_mem_coordDomain s) w
  by_cases hs : Surjective ((fibreDeriv (timedAt σ c k) ((0 : ℝ) • w, s)).prod
      (fibreDeriv (zoom (heightAt σ c)) (w, s, 0)))
  · obtain ⟨v, hv⟩ := hs (fun l ↦ target l.1.castSucc, target (Fin.last n))
    simp only [zero_smul, ContinuousLinearMap.prod_apply, Prod.mk.injEq, hd] at hv
    refine ⟨v, fun r hr ↦ ?_⟩
    induction r using Fin.lastCases with
    | last => rw [QuadraticData.profileDeriv_zero_last, h.form_zoomData_add, hv.2]
    | cast l =>
      have hl : morseStart n k ≤ (l : ℕ) := hi.trans (Fin.castSucc_le_castSucc_iff.1 hr)
      have := congrFun hv.1 ⟨l, hl⟩
      rw [h.fibreDeriv_timedAt_zero] at this
      simpa [h.rows_zoomData, if_pos hl] using this
  · exfalso
    have hne : fibreDeriv (timedAt σ c k) (0, s) w i' ≠ 0 := fun e ↦
      hw.centre_notMem s i.castSucc j (by
        rwa [show (c s).2 i.castSucc = (h.zoomData D).times (w, s) i.castSucc by
          rw [htime, e, add_zero]])
    have hw0 : w ≠ 0 := fun e ↦ hne (by simp [e])
    have hlt := h.isRowCriticalFamily.strip_lt (hw.scale s) (left_mem_Icc.2 zero_le_one)
      (hw.norm_lt_zoomData h (q := (w, s)) hq).le hw0 hs
    have hle := hw.narrow s _ hq i' j _ hj
    rw [h.zoomData_times_last, add_sub_cancel_left, htime, add_sub_cancel_left] at hle
    have hcomp : (fibreDeriv (timedAt σ c k) (0, s) w i') ^ 2 ≤
        ‖rowZoom (timedAt σ c k) (w, s, 0)‖ ^ 2 := by
      rw [rowZoom_zero, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i') 2
    exact (hlt.trans_le (hle.trans (mul_le_mul_of_nonneg_left hcomp
      (mul_nonneg (hw.scale s).1.le (hw.nonneg s))))).false

omit h in
/-- The slots of the centres in the intervals are those of data in them. -/
theorem hasSlots_zoomData (h : HasMorseCentre σ c k) {θ : ∀ r, Fin (k₀ r + 1) →o Fin 2}
    (hθ : ∀ s r, CobordismLow.Sites.slot (D.grid (ContinuousMap.id _) r) ((c s).2 r) s = θ r) :
    (h.zoomData D).HasSlots θ where
  slot_ends r := by
    set s : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
    rw [← hθ s r]
    refine ⟨if_neg (hw.centre_mem s r).1.not_gt, if_pos (not_le.1 fun e ↦ ?_)⟩
    exact hw.centre_notMem s r _ ⟨e, (hw.centre_mem s r).2.le⟩
  hi_lt s r j hj := by
    rw [← hθ s r] at hj
    refine not_le.1 fun e ↦ hw.centre_notMem s r j ⟨not_lt.1 fun e' ↦ ?_, e⟩
    exact Fin.zero_ne_one (hj.symm.trans (if_pos e'))
  lt_lo s r j hj := by
    rw [← hθ s r] at hj
    exact not_le.1 fun e ↦ Fin.zero_ne_one ((if_neg e.not_gt).symm.trans hj)

variable (hk : k ≤ n + 1)
  (hdata : ∀ s, IsCriticalIn (IsMorseStepData k) σ ⟨(c s, s), (h.isCentre s).1⟩)

/-- **The data at zoom factor zero are Morse data** in the slots of the centres. -/
theorem isMorseData_zoomData {θ : ∀ r, Fin (k₀ r + 1) →o Fin 2}
    (hs : (h.zoomData D).HasSlots θ) :
    (h.zoomData D).IsMorseData (h.zoomFraming hk hdata) θ where
  admissible :=
    { toHasSlots := hs
      nondeg := fun s _ hu hf ↦ (h.isMorseShape_zoomData hk hdata D s).1.nondeg hu hf
      nondegenerate := fun s _ hu ↦ (h.isMorseShape_zoomData hk hdata D s).1.nondegenerate hu
      regular := fun _ hq _ _ hj ↦ hw.regular_zoomData h hq hj }
  shape s := (h.isMorseShape_zoomData hk hdata D s).1
  label s := (h.isMorseShape_zoomData hk hdata D s).2

end IsZoomWindow

end CobordismGeneral.Generation
