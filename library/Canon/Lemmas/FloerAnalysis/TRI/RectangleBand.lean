/-
Rectangles of nearby heights are brought to one height by translations in a band.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds

/-!
# Translations in a band

A translation of the strip whose length depends on the second coordinate, equal to `δ` in a band
about the height `h₀` and to zero below and above, is a change of coordinates of the disc that
carries the rectangle of height `h₀` to that of height `h₀ + δ`, is the identity near `-i`, `-1`
and `i`, and is the exact translation near the moving vertex.

## Main results

* `FloerAnalysis.isRectangleMap_shift`, `FloerAnalysis.isRectangleMap_diskShift`: translations
  that carry rectangles to rectangles.
* `FloerAnalysis.exists_rectangleBand`: the changes of coordinates, continuous in `δ`.
-/

open Complex Set Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- A translation moves the points of the strip. -/
theorem diskShift_endPoint (τ : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    diskShift τ (endPoint 1 1 (s, t)) = endPoint 1 1 (s, t + τ) := by
  refine Subtype.ext ?_
  simp only [diskShift, endPoint, coe_diskTranslation, Circle.coe_one, one_mul]
  rw [shiftParam, ← stripMap_add_mul_I τ (by simpa using s.2.1) (by simpa using s.2.2)]
  push_cast
  ring_nf

/-- A translation moves the vertex of a puncture. -/
theorem diskShift_heightPoint (τ c : ℝ) : diskShift τ (heightPoint c) = heightPoint (c + τ) := by
  have e : ∀ b : ℝ, heightPoint b = endPoint 1 1 ((0 : Icc (0 : ℝ) 1), b) := fun b =>
    Subtype.ext (by simp [heightPoint, endPoint])
  rw [e, e, diskShift_endPoint]

/-- A translation of varying length that carries the second coordinates cut at `u` and `v` into
those cut at `u'` and `v'` is a change of coordinates of rectangles. -/
theorem isRectangleMap_shift {u v u' v' : ℝ} (huv : u ≤ v) {ψ : ℝ → ℝ}
    (hlow : ∀ t, t ≤ u → t + ψ (Real.tanh (π * t)) ≤ u')
    (hmid : ∀ t, u ≤ t → t ≤ v →
      u' ≤ t + ψ (Real.tanh (π * t)) ∧ t + ψ (Real.tanh (π * t)) ≤ v')
    (hhigh : ∀ t, v ≤ t → v' ≤ t + ψ (Real.tanh (π * t)))
    {p : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hp : ∀ z : Metric.closedBall (0 : ℂ) 1, p z = diskShift (ψ (discHeight z)) z) :
    IsRectangleMap (Real.tanh (π * u)) (Real.tanh (π * v)) (Real.tanh (π * u'))
      (Real.tanh (π * v')) p := by
  have hρ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hht : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      discHeight (endPoint 1 1 (s, t) : ℂ) = Real.tanh (π * t) := fun s t => by
    simpa using (discHeight_endPoint hρ 1 s t).2
  have hn' : ∀ ζ : Metric.closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → ‖(p ζ : ℂ)‖ = 1 := fun ζ hn => by
    rw [hp]
    exact norm_diskTranslationFun_eq (abs_shiftParam_lt _) hn
  have hfix : ∀ ζ : Metric.closedBall (0 : ℂ) 1,
      ((ζ : ℂ) = Complex.I → (p ζ : ℂ) = Complex.I) ∧
        ((ζ : ℂ) = -Complex.I → (p ζ : ℂ) = -Complex.I) := fun ζ => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hp, diskShift, coe_diskTranslation, h]
    · exact diskTranslationFun_I (abs_shiftParam_lt _)
    · exact diskTranslationFun_neg_I (abs_shiftParam_lt _)
  have hmono : ∀ {a b : ℝ}, Real.tanh (π * a) ≤ Real.tanh (π * b) → a ≤ b := fun h =>
    le_of_mul_le_mul_left (strictMono_tanh.le_iff_le.1 h) Real.pi_pos
  have him : ∀ ζ : Metric.closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 →
      (ζ : ℂ) = Complex.I ∨ (ζ : ℂ) = -Complex.I ∨ ∃ t, (ζ : ℂ).im = Real.tanh (π * t) ∧
        (p ζ : ℂ).im = Real.tanh (π * (t + ψ (Real.tanh (π * t)))) := fun ζ hn => by
    by_cases h1 : (ζ : ℂ) = Complex.I
    · exact Or.inl h1
    by_cases h2 : (ζ : ℂ) = -Complex.I
    · exact Or.inr (Or.inl h2)
    obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 (Or.inl rfl) (z := ζ) (by simpa using h1)
      (by simpa using h2)
    refine Or.inr (Or.inr ⟨t, by rw [← discHeight_of_norm_eq_one hn, hht], ?_⟩)
    rw [← discHeight_of_norm_eq_one (hn' _ hn), hp, hht, diskShift_endPoint, hht]
  refine ⟨fun ζ hn => ⟨hn' ζ hn, ?_, ?_, (hfix ζ).1, (hfix ζ).2⟩, tanh_pi_mul_le huv,
    fun ζ hn _ hi => ?_, fun ζ hn _ hl hu => ?_, fun ζ hn _ hi => ?_⟩
  iterate 2
    intro hr
    rw [hp, diskShift, coe_diskTranslation, re_diskTranslationFun]
    have hq : 0 ≤ (1 - shiftParam (ψ (discHeight ζ)) ^ 2) /
        normSq (1 + Complex.I * shiftParam (ψ (discHeight ζ)) * ζ) := by
      refine div_nonneg ?_ (normSq_nonneg _)
      have := abs_lt.1 (abs_shiftParam_lt (ψ (discHeight ζ)))
      nlinarith
    first
      | exact mul_nonneg hq hr
      | exact mul_nonpos_of_nonneg_of_nonpos hq hr
  all_goals
    have l1 := fun a => Real.neg_one_lt_tanh (π * a)
    have l2 := fun a => Real.tanh_lt_one (π * a)
    obtain e | e | ⟨t, et, et'⟩ := him ζ hn
  · rw [e, I_im] at hi; linarith [l2 u]
  · rw [(hfix ζ).2 e, neg_im, I_im]; exact (l1 _).le
  · rw [et] at hi; rw [et']; exact tanh_pi_mul_le (hlow t (hmono hi))
  · rw [e, I_im] at hu; linarith [l2 v]
  · rw [e, neg_im, I_im] at hl; linarith [l1 u]
  · rw [et] at hl hu
    rw [et']
    exact ⟨tanh_pi_mul_le (hmid t (hmono hl) (hmono hu)).1,
      tanh_pi_mul_le (hmid t (hmono hl) (hmono hu)).2⟩
  · rw [(hfix ζ).1 e, I_im]; exact (l2 _).le
  · rw [e, neg_im, I_im] at hi; linarith [l1 v]
  · rw [et] at hi; rw [et']; exact tanh_pi_mul_le (hhigh t (hmono hi))

/-- The translation by `c` moves every rectangle up by `c`. -/
theorem isRectangleMap_diskShift {u v : ℝ} (huv : u ≤ v) (c : ℝ) :
    IsRectangleMap (Real.tanh (π * u)) (Real.tanh (π * v)) (Real.tanh (π * (u + c)))
      (Real.tanh (π * (v + c))) (diskShift c) :=
  isRectangleMap_shift (ψ := fun _ => c) huv (fun _ h => add_le_add h le_rfl)
    (fun _ h h' => ⟨add_le_add h le_rfl, by linarith⟩) (fun _ h => add_le_add h le_rfl) fun _ => rfl

/-- A translation whose length is a fraction `χ` of `δ` at each height, all of it in the band and
none of it outside a wider one, carries the rectangle of height `h₀` to that of height `h₀ + δ`. -/
theorem isRectangleMap_band {h₀ δ : ℝ} (hh₀ : 0 < h₀) (hδ : |δ| ≤ h₀ / 4) {χ : ℝ → ℝ}
    (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ y, y ≤ Real.tanh (π * (h₀ / 4)) ∨ Real.tanh (π * (3 * h₀)) ≤ y → χ y = 0)
    (hχ1 : ∀ y ∈ Icc (Real.tanh (π * (h₀ / 2))) (Real.tanh (π * (2 * h₀))), χ y = 1)
    {p : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hp : ∀ z : Metric.closedBall (0 : ℂ) 1, p z = diskShift (δ * χ (discHeight z)) z) :
    IsRectangleMap 0 (Real.tanh (π * h₀)) 0 (Real.tanh (π * (h₀ + δ))) p := by
  obtain ⟨hd, hd'⟩ := abs_le.1 hδ
  have hlow : ∀ t, t ≤ h₀ / 4 → χ (Real.tanh (π * t)) = 0 := fun t ht =>
    hχ0 _ (Or.inl (tanh_pi_mul_le ht))
  have hmid : ∀ t, h₀ / 2 ≤ t → t ≤ 2 * h₀ → χ (Real.tanh (π * t)) = 1 := fun t h h' =>
    hχ1 _ ⟨tanh_pi_mul_le h, tanh_pi_mul_le h'⟩
  have hsmall : ∀ y, |δ * χ y| ≤ h₀ / 4 := fun y => by
    rw [abs_mul, abs_of_nonneg (hχ01 y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ01 y).2).trans hδ
  have h := isRectangleMap_shift (u := 0) (v := h₀) (u' := 0) (v' := h₀ + δ)
    (ψ := fun y => δ * χ y) hh₀.le (fun t ht => by rw [hlow t (by linarith)]; linarith)
    (fun t h1 h2 => ⟨?_, ?_⟩) (fun t ht => ?_) hp
  · simpa using h
  · rcases le_total t (h₀ / 4) with ht | ht
    · rw [hlow t ht]
      linarith
    · linarith [(abs_le.1 (hsmall (Real.tanh (π * t)))).1]
  · rcases le_total t (h₀ / 2) with ht | ht
    · linarith [(abs_le.1 (hsmall (Real.tanh (π * t)))).2]
    · rw [hmid t ht ((le_add_of_le_of_nonneg h2 hh₀.le).trans_eq (two_mul _).symm)]
      linarith
  · rcases le_total t (2 * h₀) with ht' | ht'
    · rw [hmid t ((half_le_self hh₀.le).trans ht) ht']
      linarith
    · linarith [(abs_le.1 (hsmall (Real.tanh (π * t)))).1]

/-- A continuous fraction that is one on an interval and zero outside a larger one. -/
theorem exists_bandBump {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ < a₂) (hb : b₂ < b₁) :
    ∃ χ : C(ℝ, ℝ), (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, y ≤ a₁ ∨ b₁ ≤ y → χ y = 0) ∧
      ∀ y ∈ Icc a₂ b₂, χ y = 1 := by
  refine ⟨⟨fun y => max 0 (min 1 (min ((y - a₁) / (a₂ - a₁)) ((b₁ - y) / (b₁ - b₂)))),
    by fun_prop⟩, fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun y hy => max_eq_left ((min_le_right _ _).trans ?_), fun y hy => ?_⟩
  · rcases hy with hy | hy
    · exact (min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (by linarith))
    · exact (min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (sub_nonneg.2 hb.le))
  · have e1 : 1 ≤ (y - a₁) / (a₂ - a₁) := (one_le_div (sub_pos.2 ha)).2 (sub_le_sub hy.1 le_rfl)
    have e2 : 1 ≤ (b₁ - y) / (b₁ - b₂) := (one_le_div (sub_pos.2 hb)).2 (sub_le_sub le_rfl hy.2)
    rw [ContinuousMap.coe_mk, min_eq_left (le_min e1 e2), max_eq_right zero_le_one]

/-- A translation by a bounded length that varies continuously from point to point reaches every
point of the disc. -/
theorem exists_diskShift_eq {ψ : Metric.closedBall (0 : ℂ) 1 → ℝ} (hψ : Continuous ψ) {C : ℝ}
    (hC : ∀ z, |ψ z| ≤ C) (ζ : Metric.closedBall (0 : ℂ) 1) :
    ∃ z, diskShift (ψ z) z = ζ := by
  have hcont : Continuous fun c : ℝ => c - ψ (diskShift (-c) ζ) :=
    continuous_id.sub (hψ.comp ((continuous_diskShift.comp continuous_neg).eval_const ζ))
  have hlow := fun c => abs_le.1 (hC (diskShift (-c) ζ))
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc
    (show -C ≤ C from neg_le_self ((abs_nonneg _).trans (hC ζ))) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.2 (hlow (-C)).1, sub_nonneg.2 (hlow C).2⟩)
  refine ⟨diskShift (-c) ζ, ?_⟩
  rw [show ψ (diskShift (-c) ζ) = c from le_antisymm (sub_nonneg.1 hc.ge) (sub_nonpos.1 hc.le), ←
      ContinuousMap.comp_apply, ← diskShift_add,
    add_neg_cancel, diskShift_zero]
  rfl

/-- Between the heights `h₀` and `h₀ + δ` of rectangles there is a change of coordinates,
continuous in `δ`, onto the disc, that moves only a band about the upper puncture. -/
theorem exists_rectangleBand {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ p : ℝ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1),
      Continuous p ∧ p 0 = ContinuousMap.id _ ∧ (∀ δ, Function.Surjective (p δ)) ∧
      (∀ δ, |δ| ≤ h₀ / 4 →
        IsRectangleMap 0 (Real.tanh (π * h₀)) 0 (Real.tanh (π * (h₀ + δ))) (p δ)) ∧
      (∀ δ (z : Metric.closedBall (0 : ℂ) 1), discHeight (z : ℂ) ≤ Real.tanh (π * (h₀ / 4)) ∨
        Real.tanh (π * (3 * h₀)) ≤ discHeight (z : ℂ) → p δ z = z) ∧
      ∀ δ (z : Metric.closedBall (0 : ℂ) 1),
        discHeight (z : ℂ) ∈ Icc (Real.tanh (π * (h₀ / 2))) (Real.tanh (π * (2 * h₀))) →
          p δ z = diskShift δ z := by
  set a₁ := Real.tanh (π * (h₀ / 4)) with ha₁
  set a₂ := Real.tanh (π * (h₀ / 2)) with ha₂
  set b₂ := Real.tanh (π * (2 * h₀)) with hb₂
  set b₁ := Real.tanh (π * (3 * h₀)) with hb₁
  have h12 : a₁ < a₂ := strictMono_tanh (by nlinarith [Real.pi_pos])
  have h22 : a₂ < b₂ := strictMono_tanh (by nlinarith [Real.pi_pos])
  have h21 : b₂ < b₁ := strictMono_tanh (by nlinarith [Real.pi_pos])
  obtain ⟨χ, hχ01, hχ0, hχ1⟩ := exists_bandBump h12 h21 (b₂ := b₂) (a₂ := a₂)
  have hc : Continuous fun a : ℝ × Metric.closedBall (0 : ℂ) 1 =>
      diskShift (a.1 * χ (discHeight a.2)) a.2 :=
    continuous_eval.comp ((continuous_diskShift.comp (continuous_fst.mul
      (χ.continuous.comp (continuous_discHeight.comp
        (continuous_subtype_val.comp continuous_snd))))).prodMk continuous_snd)
  obtain ⟨P, hP⟩ : ∃ P : C(ℝ, C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)),
      ∀ δ z, P δ z = diskShift (δ * χ (discHeight z)) z :=
    ⟨ContinuousMap.curry ⟨_, hc⟩, fun _ _ => rfl⟩
  refine ⟨fun δ => P δ, P.continuous, ?_, fun δ ζ => ?_,
    fun δ hδ => isRectangleMap_band hh₀ hδ hχ01 hχ0 hχ1 (hP δ), fun δ z hz => ?_, fun δ z hz => ?_⟩
  · refine ContinuousMap.ext fun z => ?_
    rw [hP, zero_mul, diskShift_zero]
  · obtain ⟨z, hz⟩ := exists_diskShift_eq
      (ψ := fun z => δ * χ (discHeight z)) (C := |δ|)
      (continuous_const.mul (χ.continuous.comp (continuous_discHeight.comp continuous_subtype_val)))
      (fun z => by
        rw [abs_mul, abs_of_nonneg (hχ01 _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2) ζ
    exact ⟨z, (hP δ z).trans hz⟩
  · rw [hP, hχ0 _ hz, mul_zero, diskShift_zero]
    rfl
  · rw [hP, hχ1 _ hz, mul_one]

end FloerAnalysis
