import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseBound
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Ball
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Regular
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Rows

/-!
# The margins of the members with a Morse form

A margin of a member about its centre is an allowed scale of the rows and the last time read in
the coordinates, for one more than the bound of the zoomed windows, such that the rows zoomed by
its square are above the level.  Then the fold is narrow in the window zoomed by the fifth power,
so the squeeze by these factors is regular, and the member over the squeezed rows below the
squeezed window lies over the ball of the margin.

## Main definitions

* `CobordismGeneral.Generation.AllowsMargin`.

## Main results

* `CobordismGeneral.Generation.AllowsMargin.allowsRowScale`: a margin is an allowed scale for the
  bound of the zoomed windows.
* `CobordismGeneral.Generation.HasMorseCentre.hasNarrowFold`: the factors of a margin are allowed.
* `CobordismGeneral.Generation.HasMorseCentre.mem_ball`: the squeezed member lies over the ball.
* `CobordismGeneral.Generation.HasMorseCentre.isOpen_allowsMargin`, `exists_allowsMargin`,
  `ordConnected_allowsMargin`.
-/

open Set Filter Function Metric Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo (zoom sq_mul_zoom_of_mem)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

section Zoom

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {P : Type*} [TopologicalSpace P] {ε : ℝ} {f : E × P → ℝ}
  {T : E × P → G} {D : Set (E × P)}

/-- At scale one the rescaled rows and function are the rows and function. -/
theorem IsRowCriticalFamily.zoom_one (h : IsRowCriticalFamily ε f T D) {w : E} {p : P}
    (hw : (w, p) ∈ D) :
    rowZoom T (w, p, 1) = T (w, p) ∧ zoom f (w, p, 1) = f (w, p) ∧
      fibreDeriv (zoom f) (w, p, 1) = fibreDeriv f (w, p) := by
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, (((1 : ℝ) * u) • w, p) ∈ D := fun u hu ↦ by
    simpa using h.star _ hw u hu
  refine ⟨?_, ?_, ?_⟩
  · simpa [h.rows_zero] using smul_rowZoom h.isOpen h.smooth_rows hseg
  · simpa [h.apply_zero] using sq_mul_zoom_of_mem h.isOpen h.smooth (h.critical p) hseg
  · simpa using fibreDeriv_zoom h.isOpen h.star h.smooth (h.critical p) one_ne_zero
      (y := w) (by simpa using hw)

end Zoom

variable {n m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Ambient (n + 1))

/-- **A margin at a parameter**: an allowed scale of the reading for one more than the bound,
whose square zooms the rows above the level. -/
def AllowsMargin (k : ℕ) (s : Canon.TopologicalSimplex a.len) (ρ : ℝ) : Prop :=
  AllowsRowScale (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c)
      (fun s ↦ 1 + zoomBound σ c k s) s ρ ∧
    AllowsRows σ s k (c s).2 (ρ ^ 2)

variable {σ c}

/-- An allowed scale for a bound is one for a smaller bound. -/
theorem AllowsMargin.allowsRowScale {k : ℕ} {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hM : AllowsMargin σ c k s ρ) :
    AllowsRowScale (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c)
      (zoomBound σ c k) s ρ := by
  refine ⟨hM.1.1, hM.1.2.1, fun x hx σ' hσ' ↦ ?_⟩
  have hs := hM.1.2.2 x hx σ' hσ'
  have hle : σ' * zoomBound σ c k s ≤ σ' * (1 + zoomBound σ c k s) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hσ'.1
  exact ⟨hs.mem, hs.surjective, hs.noncritical,
    fun w hw hns ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_lt (hs.strip w hw hns),
    fun w hw h' ↦ hs.confined w hw ⟨h'.1.trans hle, h'.2.trans hle⟩⟩

/-- The signed window has the width of the span of the last time. -/
theorem upperLevel_sub_lowerLevel (k : ℕ) (s : Canon.TopologicalSimplex a.len) :
    upperLevel σ s k - lowerLevel σ s k = (σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
      (σ.family.intervals (Fin.last n)).lo 0 s := by
  unfold upperLevel lowerLevel
  split_ifs <;> ring

/-- The height read in the coordinates, with the sign, is the signed last time from the centre. -/
theorem kernelSign_mul_heightAt (k : ℕ) (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) :
    kernelSign n k * heightAt σ c q =
      signedLast n k (coordPoint σ c q).2 - signedLast n k (c q.2).2 :=
  mul_sub _ _ _

variable {k : ℕ} (h : HasMorseCentre σ c k)
include h

/-- At a fold point the rows and the height are not submersive in the coordinates. -/
theorem HasMorseCentre.not_surjective_of_isFoldPoint {y : Coord (n + 1)}
    {s : Canon.TopologicalSimplex a.len} (hy : (y, s) ∈ coordDomain σ c)
    (hfold : IsFoldPoint σ s k (coordPoint σ c (y, s))) :
    ¬ Surjective ((fibreDeriv (timedAt σ c k) (y, s)).prod
      (fibreDeriv (heightAt σ c) (y, s))) := fun hsurj ↦ hfold.2 fun w ↦ by
  have hσ := h.isPatchedAround
  obtain ⟨z, hz⟩ := hsurj (fun j ↦ w j.1.castSucc, w (Fin.last n))
  obtain ⟨hz₁, hz₂⟩ := Prod.ext_iff.1 hz
  obtain ⟨v, hv, hvi⟩ := hσ.exists_tangent hy z
  refine ⟨v, hv, fun d hd ↦ ?_⟩
  rw [hvi]
  rcases Fin.eq_castSucc_or_eq_last d with ⟨j, rfl⟩ | rfl
  · have hj : morseStart n k ≤ (j : ℕ) := hd
    refine Eq.trans ?_ (congrFun hz₁ ⟨j, hj⟩)
    have h₁ := (hσ.isSmoothAlongFibres_timedAt k).hasFDerivAt (q := (y, s)) hy
    have h₂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TimedDir n k ↦ ℝ)
      ⟨j, hj⟩).hasFDerivAt.comp y h₁
    exact congrArg (fun L : Coord (n + 1) →L[ℝ] ℝ ↦ L z)
      (((hσ.isSmoothAlongFibres_time j.castSucc).hasFDerivAt (q := (y, s)) hy).unique h₂)
  · exact hz₂

/-- A fold point over the ball has its value more than the margin times the bound times the square
of its rows. -/
theorem HasMorseCentre.fold_strip_lt {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hM : AllowsMargin σ c k s ρ) {y : Coord (n + 1)} (hy : ‖y‖ ≤ ρ) (hy₀ : y ≠ 0)
    (hfold : IsFoldPoint σ s k (coordPoint σ c (y, s))) :
    ρ * (1 + zoomBound σ c k s) * ‖timedAt σ c k (y, s)‖ ^ 2 < |heightAt σ c (y, s)| := by
  have hrc := h.isRowCriticalFamily
  have hmem : (y, s) ∈ coordDomain σ c := by
    simpa using (hM.1.mem_and_surjective (right_mem_Icc.2 zero_le_one) hy).1
  obtain ⟨e₁, e₂, e₃⟩ := hrc.zoom_one hmem
  have hlt := hrc.strip_lt hM.1 (right_mem_Icc.2 zero_le_one) hy hy₀ (by
    rw [one_smul, e₃]
    exact h.not_surjective_of_isFoldPoint hmem hfold)
  rwa [e₁, e₂] at hlt

/-- In the window zoomed by the fifth power a fold point has its value within that power of the
width. -/
theorem HasMorseCentre.abs_heightAt_le {s : Canon.TopologicalSimplex a.len} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : Coord (n + 1)} (hfold : IsFoldPoint σ s k (coordPoint σ c (y, s)))
    (hwin : signedLast n k (c s).2 + ρ ^ 5 * (lowerLevel σ s k - signedLast n k (c s).2) ≤
      signedLast n k (coordPoint σ c (y, s)).2) :
    |heightAt σ c (y, s)| ≤ ρ ^ 5 * ((σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
      (σ.family.intervals (Fin.last n)).lo 0 s) := by
  obtain ⟨C, -, -⟩ := h.form.exists_morseCoords h.isCentre
  have h₂ := (C s).signedLast_le_centre hfold
  have h₃ : |heightAt σ c (y, s)| = |kernelSign n k * heightAt σ c (y, s)| := by
    rw [abs_mul, abs_eq (zero_le_one' ℝ) |>.2 (mul_self_eq_one_iff.1 (kernelSign_mul_self n k)),
      one_mul]
  rw [h₃, kernelSign_mul_heightAt, abs_of_nonpos (sub_nonpos.2 h₂), ← upperLevel_sub_lowerLevel k s]
  have hv := signedLast_mem_window σ (k := k) s (time_mem_box (h.isCentre s).1 _)
  have hlev : signedLast n k (c s).2 - lowerLevel σ s k ≤ upperLevel σ s k - lowerLevel σ s k := by
    linarith [hv.2]
  nlinarith [mul_le_mul_of_nonneg_left hlev (pow_nonneg hρ 5)]

/-- **The fold in the window zoomed by the fifth power lies over the ball of the margin.** -/
theorem HasMorseCentre.fold_mem_ball {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hM : AllowsMargin σ c k s ρ) {e : Ambient (n + 1)} (he : IsFoldPoint σ s k e)
    (hwin : signedLast n k (c s).2 + ρ ^ 5 * (lowerLevel σ s k - signedLast n k (c s).2) ≤
      signedLast n k e.2) :
    ∃ y ∈ ball (0 : Coord (n + 1)) ρ, coordPoint σ c (y, s) = e := by
  have hσ := h.isPatchedAround
  have hc := h.isCentre s
  obtain ⟨hρ, hρ₁, -⟩ := hM.1
  have hρ5 : ρ ^ 5 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hρ 5, pow_lt_one₀ hρ.le hρ₁ (by norm_num)⟩
  obtain ⟨hv₁, -⟩ := signedLast_mem_window σ (k := k) s (time_mem_box hc.1 _)
  set v₀ := signedLast n k (c s).2
  set a' := v₀ + ρ ^ 5 * (lowerLevel σ s k - v₀)
  have ha : lowerLevel σ s k < a' := by nlinarith [hρ5.2]
  have ha₀ : a' ≤ v₀ := by nlinarith [hρ5.1]
  obtain ⟨C, -, -⟩ := h.form.exists_morseCoords h.isCentre
  have hmem : ∀ y ∈ closedBall (0 : Coord (n + 1)) ρ, (y, s) ∈ coordDomain σ c := fun y hy ↦ by
    simpa using (hM.1.mem_and_surjective (right_mem_Icc.2 zero_le_one)
      (mem_closedBall_zero_iff.1 hy)).1
  refine hσ.subset_image_ball hρ hmem ((C s).isPreconnected_foldAbove ha ha₀)
    (fun e he ↦ he.1.1) ⟨hc.isFoldPoint, ha₀⟩ (fun y hy ⟨hf, hya⟩ ↦ ?_) ⟨he, hwin⟩
  have hy₀ : y ≠ 0 := fun e ↦ hρ.ne' (by simpa [e] using hy.symm)
  have hlt := (h.fold_strip_lt hM hy.le hy₀ hf).trans_le (h.abs_heightAt_le hρ.le hf hya)
  have hS : 1 ≤ 1 + zoomBound σ c k s := le_add_of_nonneg_right (zoomBound_nonneg s)
  obtain ⟨e₁, e₂, -⟩ :=
    h.isRowCriticalFamily.zoom_one (hmem y (mem_closedBall_zero_iff.2 hy.le))
  refine hM.1.not_confined (right_mem_Icc.2 zero_le_one) hy ⟨?_, ?_⟩
  · rw [e₁]
    have hT : ‖timedAt σ c k (y, s)‖ < ρ ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hρ.le 2) ?_
      refine lt_of_mul_lt_mul_left (a := ρ * (1 + zoomBound σ c k s)) ?_
        (mul_nonneg hρ.le (zero_le_one.trans hS))
      calc _ < _ := hlt
        _ ≤ ρ ^ 5 * (1 + zoomBound σ c k s) := mul_le_mul_of_nonneg_left
          ((width_le_zoomBound _ s).trans (le_add_of_nonneg_left zero_le_one)) hρ5.1.le
        _ = _ := by ring
    exact hT.le.trans (le_mul_of_one_le_right (pow_nonneg hρ.le 2) hS)
  · rw [e₂, kernelSign_mul_heightAt]
    exact (sub_nonpos.2 ((C s).signedLast_le_centre hf)).trans
      (mul_nonneg (pow_nonneg hρ.le 3) (zero_le_one.trans hS))

/-- **The factors of a margin are allowed for the squeeze.** -/
theorem HasMorseCentre.hasNarrowFold {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hM : AllowsMargin σ c k s ρ) :
    HasNarrowFold σ s k (c s).2 (ρ ^ 2) (ρ ^ 5) := by
  intro e he hwin r hr hr' x hx j hj
  have hσ := h.isPatchedAround
  have hc := h.isCentre s
  obtain ⟨hρ, -, -⟩ := hM.1
  obtain ⟨y, hy, rfl⟩ := h.fold_mem_ball hM he hwin
  obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j'.castSucc = r :=
    (Fin.eq_castSucc_or_eq_last r).resolve_right hr'.ne |>.imp fun _ ↦ Eq.symm
  have hj' : morseStart n k ≤ (j' : ℕ) := hr
  have hx₀ : 0 < x := (pow_pos hρ 2).trans_le hx.1
  set d := (coordPoint σ c (y, s)).2 j'.castSucc - (c s).2 j'.castSucc with hd
  have hcoord : |d| ≤ ‖timedAt σ c k (y, s)‖ := norm_le_pi_norm (timedAt σ c k (y, s)) ⟨j', hj'⟩
  -- the window is narrow against the interval
  have hW := h.width_le_zoomBound_mul_sq s ⟨j', hj'⟩ j hj
  rw [add_sub_cancel_left] at hW
  rcases eq_or_ne y 0 with rfl | hy₀
  · have hd₀ : d = 0 := by rw [hd, hσ.coordPoint_zero, sub_self]
    rw [hd₀, zero_div, add_zero] at hj
    exact hc.isBetween j'.castSucc j hj
  have hlt := (h.fold_strip_lt hM (mem_ball_zero_iff.1 hy).le hy₀ he).trans_le
    (h.abs_heightAt_le hρ.le he hwin)
  -- so a zoom by a factor from the square on does not bring the row onto the interval
  have h₁ : ρ * zoomBound σ c k s * d ^ 2 < ρ ^ 5 *
      ((σ.family.intervals (Fin.last n)).hi (Fin.last _) s -
        (σ.family.intervals (Fin.last n)).lo 0 s) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [← sq_abs d]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ.le)
      (pow_le_pow_left₀ (abs_nonneg d) hcoord 2) (sq_nonneg _)
      (mul_nonneg hρ.le (add_nonneg zero_le_one (zoomBound_nonneg s)))
  have h₂ : ρ ^ 4 * (d / x) ^ 2 ≤ d ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hx₀ 2), mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hx.1, sq_nonneg ρ]) (sq_nonneg d)
  nlinarith [mul_le_mul_of_nonneg_left hW (pow_nonneg hρ.le 5),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hρ.le (zoomBound_nonneg (σ := σ) (c := c) (k := k) s))]

/-- **The squeezed member lies over the ball of the margin.** -/
theorem HasMorseCentre.mem_ball {s : Canon.TopologicalSimplex a.len} {ρ : ℝ}
    (hM : AllowsMargin σ c k s ρ) {e : Ambient (n + 1)} (he : (e, s) ∈ σ.family.total)
    (hrows : e.2 ∈ zoomedRows σ s k (c s).2 (ρ ^ 2))
    (hlast : signedLast n k e.2 ≤
      signedLast n k (c s).2 + ρ ^ 5 * (upperLevel σ s k - signedLast n k (c s).2)) :
    ∃ y ∈ ball (0 : Coord (n + 1)) ρ, (y, s) ∈ coordDomain σ c ∧ coordPoint σ c (y, s) = e := by
  have hσ := h.isPatchedAround
  have hc := h.isCentre s
  obtain ⟨hρ, hρ₁, -⟩ := hM.1
  have hρ2 : ρ ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hρ 2, pow_lt_one₀ hρ.le hρ₁ two_ne_zero⟩
  have hρ5 : ρ ^ 5 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hρ 5, pow_lt_one₀ hρ.le hρ₁ (by norm_num)⟩
  obtain ⟨hv₁, hv₂⟩ := signedLast_mem_window σ (k := k) s (time_mem_box hc.1 _)
  set v₀ := signedLast n k (c s).2
  set b' := v₀ + ρ ^ 5 * (upperLevel σ s k - v₀)
  have hb : b' < upperLevel σ s k := by nlinarith [hρ5.2]
  have hb₀ : v₀ ≤ b' := by nlinarith [hρ5.1]
  obtain ⟨C, -, -⟩ := h.form.exists_morseCoords h.isCentre
  have hmem : ∀ y ∈ closedBall (0 : Coord (n + 1)) ρ, (y, s) ∈ coordDomain σ c := fun y hy ↦ by
    simpa using (hM.1.mem_and_surjective (right_mem_Icc.2 zero_le_one)
      (mem_closedBall_zero_iff.1 hy)).1
  have hcz : (c s).2 ∈ zoomedRows σ s k (c s).2 (ρ ^ 2) := fun i _ _ ↦ by
    obtain ⟨h₁, h₂⟩ := time_mem_box hc.1 i
    exact ⟨by nlinarith [hρ2.1], by nlinarith [hρ2.1]⟩
  have hsub := hσ.subset_image_ball hρ hmem ((C s).isPreconnected_below hρ2 hM.2 hb hb₀)
    (fun e he ↦ he.1) ⟨hc.1, hcz, hb₀⟩ (fun y hy ⟨_, hyr, hyb⟩ ↦ by
      obtain ⟨e₁, e₂, -⟩ := h.isRowCriticalFamily.zoom_one
        (hmem y (mem_closedBall_zero_iff.2 hy.le))
      have hS : 1 ≤ 1 + zoomBound σ c k s := le_add_of_nonneg_right (zoomBound_nonneg s)
      have hSW := (width_le_zoomBound (σ := σ) (c := c) (k := k) (Fin.last n) s).trans
        (le_add_of_nonneg_left zero_le_one)
      refine hM.1.not_confined (right_mem_Icc.2 zero_le_one) hy ⟨?_, ?_⟩
      · rw [e₁]
        refine (pi_norm_le_iff_of_nonneg
          (mul_nonneg hρ2.1.le (zero_le_one.trans hS))).2 fun j ↦ ?_
        obtain ⟨h₁, h₂⟩ := hyr j.1.castSucc j.2 (Fin.castSucc_lt_last j.1)
        obtain ⟨b₁, b₂⟩ := time_mem_box hc.1 j.1.castSucc
        have hw := (width_le_zoomBound (σ := σ) (c := c) (k := k) j.1.castSucc s).trans
          (le_add_of_nonneg_left zero_le_one)
        change |(coordPoint σ c (y, s)).2 j.1.castSucc - (c s).2 j.1.castSucc| ≤ _
        rw [abs_le]
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left hw hρ2.1.le]
      · rw [e₂, kernelSign_mul_heightAt]
        have hW := upperLevel_sub_lowerLevel (σ := σ) k s
        calc _ ≤ ρ ^ 5 * (upperLevel σ s k - v₀) := sub_le_iff_le_add'.2 hyb
          _ ≤ ρ ^ 5 * (1 + zoomBound σ c k s) :=
            mul_le_mul_of_nonneg_left (by linarith) hρ5.1.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ.le hρ₁.le (by norm_num))
            (zero_le_one.trans hS))
  obtain ⟨y, hy, rfl⟩ := hsub ⟨he, hrows, hlast⟩
  exact ⟨y, hy, hmem y (ball_subset_closedBall hy), rfl⟩

/-- The margins form an open set. -/
theorem HasMorseCentre.isOpen_allowsMargin :
    IsOpen {q : Canon.TopologicalSimplex a.len × ℝ | AllowsMargin σ c k q.1 q.2} := by
  convert (h.isRowCriticalFamily.isOpen_allowsRowScale
    (continuous_const.add h.continuous_zoomBound)).inter
    ((isOpen_allowsRows h.form h.isCentre h.continuous).preimage
      (continuous_fst.prodMk (continuous_snd.pow 2))) using 1
  ext q
  exact ⟨fun hq ↦ ⟨hq.1, pow_pos hq.1.1 2, hq.2⟩, fun hq ↦ ⟨hq.1, hq.2.2⟩⟩

/-- Each parameter has a margin. -/
theorem HasMorseCentre.exists_allowsMargin (s : Canon.TopologicalSimplex a.len) :
    ∃ ρ, AllowsMargin σ c k s ρ := by
  obtain ⟨ρ₀, hρ₀⟩ := h.isRowCriticalFamily.exists_allowsRowScale
    (S := fun s ↦ 1 + zoomBound σ c k s) (continuous_const.add h.continuous_zoomBound) s
  obtain ⟨r, hA, hr⟩ := (
    (eventually_allowsRows h.form h.isCentre s).and self_mem_nhdsWithin).exists
  refine ⟨min ρ₀ r, ⟨lt_min hρ₀.1 hr, (min_le_left _ _).trans_lt hρ₀.2.1, fun x hx σ' hσ' ↦
    hρ₀.2.2 x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ σ' ⟨hσ'.1, hσ'.2.trans (min_le_left _ _)⟩⟩, ?_⟩
  refine hA.mono (h.isCentre s).1 (le_trans ?_ (min_le_right ρ₀ r))
  exact pow_le_of_le_one (lt_min hρ₀.1 hr).le ((min_le_left _ _).trans hρ₀.2.1.le) two_ne_zero

/-- The margins at a parameter form an interval. -/
theorem HasMorseCentre.ordConnected_allowsMargin (s : Canon.TopologicalSimplex a.len) :
    OrdConnected {ρ | AllowsMargin σ c k s ρ} :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨(ordConnected_allowsRowScale s).out hx.1 hy.1 hz,
    hy.2.mono (h.isCentre s).1 (pow_le_pow_left₀ (hx.1.1.le.trans hz.1) hz.2 2)⟩⟩

end CobordismGeneral.Generation
