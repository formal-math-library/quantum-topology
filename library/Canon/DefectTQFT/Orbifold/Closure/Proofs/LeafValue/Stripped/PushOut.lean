/-
Motions that push outward across, on a room of depths and heights.
-/
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CoreContraction

/-!
# Pushes across

An increasing map of the places across that rests on an interval and near the ends of the cube
carries two places outside the interval beyond two given ones; cut off in depth and in height it is
a motion of the cube that keeps both.

## Main results

* `FurtherProofs.Orbifold.exists_pushMap`: the map.
* `FurtherProofs.Orbifold.exists_pushMotion`: the motion, with its derivative.
-/

open Set Filter Topology Function RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- A map that rests up to `L`, carries `u₀` beyond `u₁` and rests again before `B`. -/
theorem exists_pushMap_right {L u₀ u₁ B : ℝ} (hL : L < u₀) (hu : u₀ ≤ u₁) (hB : u₁ < B) :
    ∃ (f : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ f ∧ (∀ w, 0 < deriv f w) ∧ R < B ∧
      (∀ w ≤ L, f w = w) ∧ (∀ w, R ≤ w → f w = w) ∧ u₁ < f u₀ := by
  set t := (u₁ + B) / 2 with ht
  obtain ⟨f₁, hf₁, hf₁', hf₁l, hf₁r⟩ := exists_smooth_increasing_glue contDiff_id
    (contDiff_id.add contDiff_const (n := ∞) (g := fun _ : ℝ => t - u₀)) (fun _ => by simp)
    (fun _ => by simp) hL (show L < u₀ + (t - u₀) by linarith)
  have e : f₁ u₀ = t := by
    rw [hf₁r u₀ le_rfl]
    simp
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_smooth_increasing_glue hf₁ contDiff_id hf₁'
    (fun _ => by simp) (show u₀ < (t + B) / 2 by linarith)
    (show f₁ u₀ < (t + B) / 2 by linarith)
  refine ⟨f, (t + B) / 2, hf, hf', by linarith, fun w hw => ?_, fun w hw => hfr w hw, ?_⟩
  · rw [hfl w (by linarith), hf₁l w hw]
    rfl
  · rw [hfl u₀ le_rfl, e]
    linarith

/-- **A map of the places across that pushes outward** on both sides of an interval. -/
theorem exists_pushMap {L' L u₀ v₀ u₁ v₁ : ℝ} (hv : 0 < v₁) (hv' : v₁ ≤ v₀) (hL' : v₀ < L')
    (hLL : L' ≤ L) (hu : L < u₀) (hu' : u₀ ≤ u₁) (h1 : u₁ < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ w, 0 < deriv f w) ∧ (∀ w ∈ Icc L' L, f w = w) ∧
      (∃ c R, 0 < c ∧ R < 1 ∧ ∀ w ∉ Icc c R, f w = w) ∧ u₁ < f u₀ ∧ f v₀ < v₁ := by
  obtain ⟨f, R, hf, hf', hR, hfl, hfr, hfu⟩ := exists_pushMap_right hu hu' h1
  obtain ⟨h, c, hh, hh', hc, hhl, hhr, hhu⟩ := exists_pushMap_right
    (neg_lt_neg hL') (neg_le_neg hv') (show -v₁ < (0 : ℝ) by linarith)
  set m : ℝ → ℝ := fun w => -h (-w)
  have hm : ∀ w, HasDerivAt m (deriv h (-w)) w := fun w => by
    exact ((((hh.differentiable (by simp)) (-w)).hasDerivAt.comp w (hasDerivAt_neg w)).neg
      ).congr_deriv (by simp)
  have hmono : StrictMono f := strictMono_of_deriv_pos hf'
  have hml : ∀ w, L' ≤ w → m w = w := fun w hw => by simp [m, hhl (-w) (by linarith)]
  have hmono' : StrictMono m := strictMono_of_hasDerivAt_pos hm fun w => hh' _
  have hmL : ∀ w ≤ L', m w ≤ L' := fun w hw => by
    simpa [hml L' le_rfl] using hmono'.monotone hw
  refine ⟨f ∘ m, hf.comp (hh.comp contDiff_neg).neg, fun w => ?_, fun w hw => ?_,
    ⟨min (-c) v₁, max R L, ?_, max_lt hR (by linarith), fun w hw => ?_⟩, ?_, ?_⟩
  · rw [deriv_comp w (hf.differentiable (by simp) _) (hm w).differentiableAt, (hm w).deriv]
    exact mul_pos (hf' _) (hh' _)
  · simp [hml w hw.1, hfl w hw.2]
  · exact lt_min (by linarith) hv
  · rcases not_and_or.1 hw with hw | hw <;> rw [not_le] at hw
    · have h₁ : m w = w := by simp [m, hhr (-w) (by linarith [min_le_left (-c) v₁])]
      simp [h₁, hfl w (by linarith [min_le_right (-c) v₁])]
    · simp [hml w (by linarith [le_max_right R L]), hfr w (by linarith [le_max_left R L])]
  · simpa [hml u₀ (by linarith)] using hfu
  · have h₁ : m v₀ < v₁ := by
      simp only [m]
      linarith
    simp only [comp_apply]
    rwa [hfl _ ((hmL v₀ hL'.le).trans hLL)]

/-- **The push as a motion of the cube.** -/
theorem exists_pushMotion {f κ χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ w, 0 < deriv f w)
    (hf0 : ∃ c R, 0 < c ∧ R < 1 ∧ ∀ w ∉ Icc c R, f w = w) (hκ : ContDiff ℝ ∞ κ)
    (hκ01 : ∀ d, κ d ∈ Icc (0 : ℝ) 1) {D : Set ℝ} (hD : IsCompact D) (hD1 : D ⊆ Ioo 0 1)
    (hκ0 : ∀ d ∉ D, κ d = 0) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    {W : Set ℝ} (hW : IsCompact W) (hW1 : W ⊆ Ioo 0 1) (hχ0 : ∀ z ∉ W, χ z = 0) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).2.2 = x.2.2) ∧
      (∀ x, G 1 x = (x.1, x.2.1 + κ x.1 * χ x.2.2 * (f x.2.1 - x.2.1), x.2.2)) ∧
      ∀ x v, fderiv ℝ (G 1) x v = (v.1,
        (1 + κ x.1 * χ x.2.2 * (deriv f x.2.1 - 1)) * v.2.1 +
          (deriv κ x.1 * χ x.2.2 * v.1 + κ x.1 * deriv χ x.2.2 * v.2.2) * (f x.2.1 - x.2.1),
        v.2.2) := by
  obtain ⟨c, R, hc, hR, hf0⟩ := hf0
  set σ := Real.smoothTransition
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    (x.1, x.2.1 + σ t * (κ x.1 * χ x.2.2) * (f x.2.1 - x.2.1), x.2.2)
  have hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hκ.comp contDiff_snd.fst).mul (hχ.comp contDiff_snd.snd.snd))).mul
      ((hf.comp contDiff_snd.snd.fst).sub contDiff_snd.snd.fst))).prodMk contDiff_snd.snd.snd)
  have hw : ∀ t x z, σ t * (κ x * χ z) ∈ Icc (0 : ℝ) 1 := fun t x z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg t) (mul_nonneg (hκ01 _).1 (hχ01 _).1),
      mul_le_one₀ (Real.smoothTransition.le_one t) (mul_nonneg (hκ01 _).1 (hχ01 _).1)
        (mul_le_one₀ (hκ01 _).2 (hχ01 _).1 (hχ01 _).2)⟩
  have hpos : ∀ t x z w, 0 < 1 + σ t * (κ x * χ z) * (deriv f w - 1) := fun t x z w => by
    obtain ⟨h₁, h₂⟩ := hw t x z
    rcases h₂.eq_or_lt with h | h
    · rw [h]; linarith [hf' w]
    · nlinarith [mul_nonneg h₁ (hf' w).le]
  have hd : ∀ t (x : ℝ × ℝ × ℝ) v, fderiv ℝ (G t) x v = (v.1,
      (1 + σ t * (κ x.1 * χ x.2.2) * (deriv f x.2.1 - 1)) * v.2.1 + σ t *
        (deriv κ x.1 * χ x.2.2 * v.1 + κ x.1 * deriv χ x.2.2 * v.2.2) * (f x.2.1 - x.2.1),
      v.2.2) := fun t x v => by
    have hu := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).fst
    have hk := ((hκ.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).mul
      ((hχ.differentiable (by simp) x.2.2).hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).snd)
    have h : HasFDerivAt (G t) _ x := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk
      ((hu.add ((hk.const_mul (σ t)).mul
        (((hf.differentiable (by simp) x.2.1).hasDerivAt.comp_hasFDerivAt x hu).sub hu))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).snd)
    rw [h.fderiv]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp
    ring
  refine ⟨G, D ×ˢ Icc c R ×ˢ W, hG, hD.prod (isCompact_Icc.prod hW), ?_, fun x => ?_,
    fun t x hx => ?_, fun t x y e => ?_, fun t x => ?_, fun t x => rfl, fun x => ?_,
    fun x v => ?_⟩
  · rintro x ⟨h₁, h₂, h₃⟩
    exact ⟨⟨hD1 h₁, ⟨hc.trans_le h₂.1, h₂.2.trans_lt hR⟩⟩, hW1 h₃⟩
  · simp [G, σ, Real.smoothTransition.zero]
  · simp only [mem_prod, not_and_or] at hx
    rcases hx with h | h | h
    · simp [G, hκ0 _ h]
    · simp [G, hf0 _ h]
    · simp [G, hχ0 _ h]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    obtain ⟨x₁, x₂, x₃⟩ := x
    obtain ⟨y₁, y₂, y₃⟩ := y
    obtain rfl : x₁ = y₁ := e₁
    obtain rfl : x₃ = y₃ := e₃
    have hline : ∀ w, HasDerivAt (fun w => w + σ t * (κ x₁ * χ x₃) * (f w - w))
        (1 + σ t * (κ x₁ * χ x₃) * (deriv f w - 1)) w := fun w =>
      (hasDerivAt_id' w).add ((((hf.differentiable (by simp)) w).hasDerivAt.sub
        (hasDerivAt_id' w)).const_mul _)
    obtain rfl : x₂ = y₂ :=
      (strictMono_of_hasDerivAt_pos hline fun w => hpos t x₁ x₃ w).injective e₂
    rfl
  · simpa [hd, det3] using hpos t x.1 x.2.2 x.2.1
  · simp [G, σ, Real.smoothTransition.one]
  · simp [hd, σ, Real.smoothTransition.one]

end FurtherProofs.Orbifold

end
