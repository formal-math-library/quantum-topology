import Canon.Lemmas.DefectTQFT.Gray.Crossing.LaneAtom
import Canon.Lemmas.DefectTQFT.Gray.Crossing.StripBands
import Canon.Lemmas.DefectTQFT.Gray.Lanes.LaneStretch

/-!
# Coordinates of a lane in a strip

A stretched margin is undone coordinatewise, and a lane of a strip seen through it runs evenly
through the steps of the sphere in it.

## Main results

* `DefectTQFT.exists_unstretch`, `DefectTQFT.exists_laneTime`, `DefectTQFT.twoLanes_eq`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {t : ℝ}

/-- The inverse of a stretch, coordinate by coordinate. -/
theorem exists_unstretch (ht : t ≤ 1 / 4) :
    ∃ I : ℝ → ℝ, IsPiecewiseAffine I ∧ StrictMono I ∧ (∀ s, stretchCoord t (I s) = s) ∧
      (∀ y, I (stretchCoord t y) = y) ∧
      ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ q i, T q i = stretchCoord t (q i)) →
        ∀ r i, T.symm r i = I (r i) := by
  set S : ℝ × ℝ → ℝ := fun p => stretchCoord t p.1 with hS
  have hpa : IsPiecewiseAffine S :=
    (isPiecewiseAffine_stretchCoord t).comp IsPiecewiseAffine.fst
  have hm : ∀ e : ℝ, StrictMono fun s => S (s, e) := fun _ => strictMono_stretchCoord t
  have hs : ∀ e : ℝ, Function.Surjective fun s => S (s, e) := fun _ => surjective_stretchCoord ht
  set I : ℝ → ℝ := fun s => fibreInverse S (s, 0) with hI
  have h1 : ∀ s, stretchCoord t (I s) = s := fun s => apply_fibreInverse hs s 0
  refine ⟨I, (isPiecewiseAffine_fibreInverse hpa hm hs).comp
    (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0)),
    fun s s' h => (strictMono_stretchCoord t).lt_iff_lt.1 (by rwa [h1, h1]), h1,
    fun y => fibreInverse_apply hm y 0, fun {T} hT r i => ?_⟩
  refine (strictMono_stretchCoord t).injective ?_
  rw [h1, ← hT]
  exact congrFun (T.apply_symm_apply r) i

/-- The time of the lane of shift `e` of a strip, seen through the stretches: it increases, leads
from before the unit interval to after it and is the given coordinate away from the two ends. -/
theorem exists_laneTime (h0 : 0 < t) (ht : t ≤ 1 / 8) {κ : ℝ} (hκ : 2 * t ≤ κ)
    {V : ℝ → ℝ} (hV : IsPiecewiseAffine V) (hVm : StrictMono V) (hV0 : ∀ y ≤ 0, V y = y)
    (hV1 : ∀ y, 1 ≤ y → V y = y + 1) {e : ℝ} (he : e = 0 ∨ e = 1)
    (hVe : ∀ y ∈ Icc κ (1 - κ), innerCoord (V y - e) = y) {I : ℝ → ℝ} (hI : IsPiecewiseAffine I)
    (hIm : StrictMono I)
    (hIy : ∀ y, I (stretchCoord t y) = y) :
    ∃ v : ℝ → ℝ, IsPiecewiseAffine v ∧ StrictMono v ∧ v 0 ≤ 0 ∧ 1 ≤ v 1 ∧
      (∀ y, v y = I (laneStretch t (innerCoord (V (stretchCoord t y))) - 2 * e)) ∧
      ∀ y ∈ Icc κ (1 - κ), v y = y := by
  refine ⟨fun y => I (laneStretch t (innerCoord (V (stretchCoord t y))) - 2 * e), ?_, ?_, ?_, ?_,
    fun y => rfl, fun y hy => ?_⟩
  · exact hI.comp (((isPiecewiseAffine_laneStretch t).comp
      (((hV.comp (isPiecewiseAffine_stretchCoord t)).const_mul 2).sub
        (IsPiecewiseAffine.const _))).sub (IsPiecewiseAffine.const _))
  · intro y y' h
    refine hIm (sub_lt_sub_right (strictMono_laneStretch t ?_) _)
    have := hVm (strictMono_stretchCoord t h)
    simp only [innerCoord]
    linarith
  · refine (hIm.monotone ?_).trans_eq (hIy 0)
    have := (laneStretch_of_outside h0.le ht (x := innerCoord (V (stretchCoord t 0)))).1
    rw [stretchCoord_zero h0.le (by linarith), hV0 _ (by linarith)] at this ⊢
    simp only [innerCoord] at this ⊢
    rcases he with rfl | rfl <;> linarith [this (by linarith)]
  · refine (hIy 1).symm.trans_le (hIm.monotone ?_)
    have := (laneStretch_of_outside h0.le ht (x := innerCoord (V (stretchCoord t 1)))).2.1
    rw [stretchCoord_one h0.le (by linarith), hV1 _ (by linarith)] at this ⊢
    simp only [innerCoord] at this ⊢
    rcases he with rfl | rfl <;> linarith [this (by linarith)]
  · obtain ⟨hy₁, hy₂⟩ := hy
    have hst : stretchCoord t y = y := stretchCoord_of_mem ⟨hκ.trans hy₁, by linarith⟩
    have h01 : stretchCoord t y ∈ Icc (0 : ℝ) 1 := by
      rw [hst]; exact ⟨by linarith, by linarith⟩
    have hc := hVe y ⟨hy₁, hy₂⟩
    obtain ⟨e₀, e₁, -, -⟩ := laneStretch_eq h0.le ht (innerCoord (V (stretchCoord t y)))
    show I _ = y
    rcases he with rfl | rfl
    · rw [sub_zero] at hc
      rw [hst, hc, hst] at e₀
      rw [mul_zero, sub_zero, hst, hc, e₀ (.inl ⟨by linarith, by linarith⟩)]
      simpa [hst] using hIy y
    · have hc' : innerCoord (V (stretchCoord t y)) - 2 = y := by
        rw [hst]; simp only [innerCoord] at hc ⊢; linarith
      rw [hc'] at e₁
      rw [mul_one, e₁ (.inl h01)]
      exact hIy y

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- Heights that agree, or that are both below the two lanes or both above, show the same. -/
theorem twoLanes_eq (X : StepSequence G f f') (Y : StepSequence G g g') {t₀ t₁ u u' : ℝ}
    (h : u = u' ∨ u ≤ 0 ∧ u' ≤ 0 ∨ 3 ≤ u ∧ 3 ≤ u') :
    (if 3 / 2 ≤ u then X.drawingAt glyph t₁ (u - 2) else Y.drawingAt glyph t₀ u) =
      if 3 / 2 ≤ u' then X.drawingAt glyph t₁ (u' - 2) else Y.drawingAt glyph t₀ u' := by
  rcases h with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
  · rfl
  · rw [if_neg (by linarith), if_neg (by linarith), (Y.drawingAt_outside glyph _ _).2 h,
      (Y.drawingAt_outside glyph _ _).2 h']
  · rw [if_pos (by linarith), if_pos (by linarith),
      (X.drawingAt_outside glyph _ _).1 (by linarith),
      (X.drawingAt_outside glyph _ _).1 (by linarith)]

end DefectTQFT

end
