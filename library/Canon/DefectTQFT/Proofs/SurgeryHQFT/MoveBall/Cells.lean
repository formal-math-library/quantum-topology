/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Levels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Straighten

/-!
# The tetrahedra in the ball of a move

The ball is the region over the pentagon between the floor and the roof.  The tetrahedron of a
quadrilateral goes onto its layer: straightened, projected along the slope, and carried along
each fibre by the height between the two levels of the layer.  It is an injective continuous map
with the lower faces on the lower level and the upper faces on the upper level.

## Main definitions

* `DefectTQFT.MoveBall.ballSpace`: the ball.
* `DefectTQFT.MoveBall.layerMap`, `DefectTQFT.MoveBall.cellMap`: the tetrahedra.

## Main results

* `DefectTQFT.MoveBall.injOn_layerMap`, `DefectTQFT.MoveBall.exists_layerMap_eq`: the layer is
  covered once.
* `DefectTQFT.MoveBall.layerMap_eq_lowerLevel_iff`, `DefectTQFT.MoveBall.layerMap_eq_upperLevel_iff`:
  the faces on the two levels.
* `DefectTQFT.MoveBall.continuousOn_cellMap`: continuity.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary)

/-- The ball: the region below the roof over the pentagon. -/
def ballSpace : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ pentagonDepth (x.1, x.2.1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ roofLevel (x.1, x.2.1)}

/-- The height in its layer of a point of a straightened tetrahedron. -/
def fibreHeight (τ : Fin 5 → ℝ × ℝ → ℝ) (l : Fin 5) (v : ℝ × ℝ × ℝ) : ℝ :=
  layerHeight (lowerLevel l (place l v)) (upperLevel l (place l v)) (middleLevel l + τ l (place l v))
    (lensHeight band v)
    (lowerDepth v) (upperDepth v)

/-- A straightened tetrahedron in its layer. -/
def layerMap (τ : Fin 5 → ℝ × ℝ → ℝ) (l : Fin 5) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((place l v).1, (place l v).2, fibreHeight τ l v)

/-- **The tetrahedron of a quadrilateral in the ball.** -/
def cellMap (τ : Fin 5 → ℝ × ℝ → ℝ) (l : Fin 5) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  layerMap τ l (straighten 1 (quadSlope l) w)

variable (τ : Fin 5 → ℝ × ℝ → ℝ)

theorem isCompact_ballSpace : IsCompact ballSpace := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isCompact_Icc (a := ((-5, -5, 0) : ℝ × ℝ × ℝ)) (b := (5, 5, 4))).isBounded.subset ?_)
  · have hp : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) := by fun_prop
    have hz : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := by fun_prop
    simp only [ballSpace, ofPred_and]
    exact (isClosed_le continuous_const (continuous_pentagonDepth.comp hp)).inter
      ((isClosed_le continuous_const hz).inter
        (isClosed_le hz (continuous_roofLevel.comp hp)))
  · rintro ⟨x, y, z⟩ ⟨hp, h₀, h₁⟩
    simp [pentagonDepth, edgeForm, position] at hp
    obtain ⟨⟨p₀, p₁⟩, p₂, p₃, p₄⟩ := hp
    exact ⟨⟨by linarith, by linarith, h₀⟩, by linarith, by linarith,
      h₁.trans (roofLevel_mem (x, y)).2⟩

theorem lowerDepth_le_two {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    lowerDepth v ∈ Icc (0 : ℝ) 2 ∧ upperDepth v ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨hA, hB⟩ := mem_solid_iff.1 hv
  have := abs_le.1 (abs_vertical_le hv)
  have := abs_nonneg v.1
  have := abs_nonneg v.2.1
  exact ⟨⟨hA, by simp only [lowerDepth]; linarith⟩, hB, by simp only [upperDepth]; linarith⟩

theorem fibreHeight_mem (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    fibreHeight τ l v ∈ Icc (lowerLevel l (place l v)) (upperLevel l (place l v)) :=
  layerHeight_mem (lowerLevel_le_upperLevel _ _) (lensHeight_mem band_pos hv) (lowerDepth_le_two hv).1
    (lowerDepth_le_two hv).2

theorem layerMap_mem (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    layerMap τ l v ∈ ballSpace :=
  ⟨pentagonDepth_place_nonneg l hv, (lowerLevel_nonneg l _).trans (fibreHeight_mem τ l hv).1,
    (fibreHeight_mem τ l hv).2.trans (upperLevel_le l _)⟩

theorem cellMap_mem (l : Fin 5) {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) : cellMap τ l w ∈ ballSpace :=
  layerMap_mem τ l (straighten_mem (isSlope_quadSlope l).isScale hw)

/-- Off the rim a layer has room over the point. -/
theorem lowerLevel_lt_of_depth {l : Fin 5} {v : ℝ × ℝ × ℝ} (hv : v ∈ solid)
    (h : 0 < lowerDepth v ∨ 0 < upperDepth v) :
    lowerLevel l (place l v) < upperLevel l (place l v) := by
  have hd : 0 < quadDepth l (place l v) :=
    (quadDepth_place_nonneg l hv).lt_of_ne fun e => by
      obtain ⟨hA, hB⟩ := (quadDepth_place_eq_zero l hv).1 e.symm
      rcases h with h | h <;> linarith
  exact lowerLevel_lt_upperLevel (lt_of_lt_of_le (by linarith) (pentagonDepth_ge l hd.le le_rfl)) hd

/-- Along a fibre the height increases strictly. -/
theorem fibreHeight_lt (l : Fin 5) {v : ℝ × ℝ × ℝ} {t : ℝ} (ht : 0 < t) (hv : v ∈ solid)
    (hv' : along (quadSlope l) v t ∈ solid) :
    fibreHeight τ l v < fibreHeight τ l (along (quadSlope l) v t) := by
  have he := isSlope_quadSlope l
  have hA := lowerDepth_along_add he v ht.le
  have hB := upperDepth_along_add he v ht.le
  have hh := lensHeight_lt band_pos he.abs_lt ht hv hv'
  have hlt := lowerLevel_lt_of_depth (l := l) hv'
    (Or.inl (by linarith [(lowerDepth_le_two hv).1.1]))
  rw [place_along] at hlt
  set d := min (2 * (lensHeight band (along (quadSlope l) v t) - lensHeight band v)) (2 / 3 * t)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have h := layerHeight_add_le (m := middleLevel l + τ l (place l v)) hlt.le (lensHeight_mem band_pos hv) hh.le
    (lowerDepth_le_two hv).1.2 (lowerDepth_le_two hv).2.2 (d := d) (min_le_left _ _)
    (le_trans (min_le_right _ _)
      (show 2 / 3 * t ≤ lowerDepth (along (quadSlope l) v t) - lowerDepth v by linarith))
    (le_trans (min_le_right _ _)
      (show 2 / 3 * t ≤ upperDepth v - upperDepth (along (quadSlope l) v t) by linarith))
  simp only [fibreHeight, place_along]
  linarith [mul_pos (gapRate_pos hlt) hd]

/-- **The layer is covered at most once.** -/
theorem injOn_layerMap (l : Fin 5) : InjOn (layerMap τ l) solid := by
  intro v hv v' hv' he
  simp only [layerMap, Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃⟩ := he
  have e := place_eq_place_iff.1 (Prod.ext h₁ h₂)
  rcases lt_trichotomy (v'.2.2 - v.2.2) 0 with ht | ht | ht
  · have e' := place_eq_place_iff.1 (Prod.ext h₁ h₂).symm
    have := fibreHeight_lt τ l (t := v.2.2 - v'.2.2) (by linarith) hv' (e' ▸ hv)
    rw [← e', h₃] at this
    exact absurd this (lt_irrefl _)
  · rw [e, ht, along_zero]
  · have := fibreHeight_lt τ l ht hv (e ▸ hv')
    rw [← e, h₃] at this
    exact absurd this (lt_irrefl _)

theorem fibreHeight_lower (l : Fin 5) {v : ℝ × ℝ × ℝ} (h : lowerDepth v = 0) :
    fibreHeight τ l v = lowerLevel l (place l v) := by
  rw [fibreHeight, lensHeight_lower band_pos h, h, layerHeight_zero]

theorem fibreHeight_upper (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) (h : upperDepth v = 0) :
    fibreHeight τ l v = upperLevel l (place l v) := by
  rcases eq_or_lt_of_le (lowerDepth_le_two hv).1.1 with hA | hA
  · rw [fibreHeight_lower τ l hA.symm,
      upperLevel_eq_lowerLevel ((quadDepth_place_eq_zero l hv).2 ⟨hA.symm, h⟩).le]
  · rw [fibreHeight, lensHeight_upper band_pos hv hA h, h, layerHeight_one]

/-- **The lower faces are the points on the lower level.** -/
theorem layerMap_eq_lowerLevel_iff (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    fibreHeight τ l v = lowerLevel l (place l v) ↔ lowerDepth v = 0 := by
  refine ⟨fun h => ?_, fibreHeight_lower τ l⟩
  obtain ⟨t, -, hs, h0⟩ := exists_lower (isSlope_quadSlope l) hv
  have e : layerMap τ l (along (quadSlope l) v t) = layerMap τ l v := by
    simp only [layerMap, fibreHeight_lower τ l h0, place_along, h]
  rwa [← injOn_layerMap τ l hs hv e]

/-- **The upper faces are the points on the upper level.** -/
theorem layerMap_eq_upperLevel_iff (l : Fin 5) {v : ℝ × ℝ × ℝ} (hv : v ∈ solid) :
    fibreHeight τ l v = upperLevel l (place l v) ↔ upperDepth v = 0 := by
  refine ⟨fun h => ?_, fibreHeight_upper τ l hv⟩
  obtain ⟨t, -, hs, h0⟩ := exists_upper (isSlope_quadSlope l) hv
  have e : layerMap τ l (along (quadSlope l) v t) = layerMap τ l v := by
    simp only [layerMap, fibreHeight_upper τ l hs h0, place_along, h]
  rwa [← injOn_layerMap τ l hs hv e]

theorem continuousOn_layerMap (hτ : ∀ l, Continuous (τ l)) (l : Fin 5) : ContinuousOn (layerMap τ l) solid := by
  have hp := continuous_place l
  refine hp.fst.continuousOn.prodMk (hp.snd.continuousOn.prodMk fun v hv => ?_)
  have hL := (continuous_lowerLevel l).comp hp
  have hH := (continuous_upperLevel l).comp hp
  by_cases h : 0 < lowerDepth v ∨ 0 < upperDepth v
  · have hc := continuousAt_lensHeight band_pos hv h
    have hA := continuous_lowerDepth.continuousAt (x := v)
    have hB := continuous_upperDepth.continuousAt (x := v)
    exact (continuous_layerHeight.continuousAt.comp
      (hL.continuousAt.prodMk (hH.continuousAt.prodMk
        (((continuousAt_const (y := middleLevel l)).add ((hτ l).comp hp).continuousAt).prodMk
          (hc.prodMk (hA.prodMk hB)))))).continuousWithinAt
  · simp only [not_or, not_lt] at h
    have hA := le_antisymm h.1 (lowerDepth_le_two hv).1.1
    have hrim := upperLevel_eq_lowerLevel
      ((quadDepth_place_eq_zero l hv).2 ⟨hA, le_antisymm h.2 (lowerDepth_le_two hv).2.1⟩).le
    have hv' := fibreHeight_lower τ l hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun w => lowerLevel l (place l w)) (h := fun w => upperLevel l (place l w)) ?_ ?_ ?_ ?_
    · rw [show 𝓝 (fibreHeight τ l v) = 𝓝 (lowerLevel l (place l v)) by rw [hv']]
      exact hL.continuousWithinAt
    · rw [show 𝓝 (fibreHeight τ l v) = 𝓝 (upperLevel l (place l v)) by rw [hv', hrim]]
      exact hH.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with w hw using (fibreHeight_mem τ l hw).1
    · filter_upwards [self_mem_nhdsWithin] with w hw using (fibreHeight_mem τ l hw).2

/-- **Continuity of a tetrahedron.** -/
theorem continuousOn_cellMap (hτ : ∀ l, Continuous (τ l)) (l : Fin 5) : ContinuousOn (cellMap τ l) solid :=
  (continuousOn_layerMap τ hτ l).comp (contDiff_straighten 1 _).continuous.continuousOn
    fun _ => straighten_mem (isSlope_quadSlope l).isScale

theorem injOn_cellMap (l : Fin 5) : InjOn (cellMap τ l) solid :=
  (injOn_layerMap τ l).comp (straighten_injOn (isSlope_quadSlope l).isScale)
    fun _ => straighten_mem (isSlope_quadSlope l).isScale

/-- **The layer is covered.** -/
theorem exists_layerMap_eq (hτ : ∀ l, Continuous (τ l)) (l : Fin 5) {x : ℝ × ℝ × ℝ} (hx : 0 ≤ quadDepth l (x.1, x.2.1))
    (h : x.2.2 ∈ Icc (lowerLevel l (x.1, x.2.1)) (upperLevel l (x.1, x.2.1))) :
    ∃ v ∈ solid, layerMap τ l v = x := by
  obtain ⟨w, hw, e⟩ := exists_place l hx
  have he := isSlope_quadSlope l
  obtain ⟨t₀, ht₀, hs₀, h₀⟩ := exists_lower he hw
  obtain ⟨t₁, ht₁, hs₁, h₁⟩ := exists_upper he hw
  have hmem : ∀ t ∈ Icc t₀ t₁, along (quadSlope l) w t ∈ solid := by
    intro t ht
    have hA := lowerDepth_along_add he (along (quadSlope l) w t₀) (t := t - t₀) (by linarith [ht.1])
    have hB := upperDepth_along_add he (along (quadSlope l) w t) (t := t₁ - t) (by linarith [ht.2])
    rw [along_along, add_sub_cancel] at hA hB
    exact mem_solid_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn (fun t => fibreHeight τ l (along (quadSlope l) w t)) (Icc t₀ t₁) :=
    ((continuous_snd.comp continuous_snd).comp_continuousOn (continuousOn_layerMap τ hτ l)).comp
      (Continuous.continuousOn (by unfold along; fun_prop)) hmem
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (ht₀.trans ht₁) hc (show x.2.2 ∈ Icc _ _ by
    simpa [fibreHeight_lower τ l h₀, fibreHeight_upper τ l hs₁ h₁, place_along, e] using h)
  refine ⟨_, hmem t ht, ?_⟩
  simp only [layerMap, place_along, e]
  exact Prod.ext rfl (Prod.ext rfl hz)

/-- The tetrahedron covers its layer. -/
theorem exists_cellMap_eq (hτ : ∀ l, Continuous (τ l)) (l : Fin 5) {x : ℝ × ℝ × ℝ} (hx : 0 ≤ quadDepth l (x.1, x.2.1))
    (h : x.2.2 ∈ Icc (lowerLevel l (x.1, x.2.1)) (upperLevel l (x.1, x.2.1))) :
    ∃ w ∈ solid, cellMap τ l w = x := by
  obtain ⟨v, hv, e⟩ := exists_layerMap_eq τ hτ l hx h
  obtain ⟨w, hw, rfl⟩ := straighten_surjOn (isSlope_quadSlope l).isScale hv
  exact ⟨w, hw, e⟩

end DefectTQFT.MoveBall

end
