/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RunSetting

/-!
# The bands and the coupons under the motion of the runs

The motion of the runs rests off two bands of times and keeps each of them, so it keeps the
middle, the ends and the windows.  A coupon of a layer lies over the places of its layer in a band
and its time still rises under the motion, so the moved figure is that of a diagram of the same
value.

## Main results

* `FurtherProofs.Orbifold.RunSetting.abs_time_move`: the times kept by the motion.
* `FurtherProofs.Orbifold.RunSetting.exists_moved`: the moved diagram.
* `FurtherProofs.Orbifold.RunSetting.coupons`: the moved coupons.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A path is shown in the image of its figure where the map is the identity about it. -/
theorem ShowsPath.map_of_eventually_id {F : Figure C} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (h : ShowsPath F X d γ I) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ∀ t ∈ I, G =ᶠ[𝓝 (γ t)] id) : ShowsPath (F.map G) X d γ I := by
  intro t ht
  obtain ⟨hγ, hne, ν, hν, hmem⟩ := h t ht
  exact ⟨hγ, hne, ν, hν, _, hmem, by simp [(hG t ht).eq_of_nhds, (hG t ht).fderiv_eq]⟩

namespace RunSetting

variable {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ}
  {N : ℕ} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StraightenedPicture E.figure T sl R N coupon} (S : RunSetting P)

/-- The motion is smooth. -/
theorem move_smooth : ContDiff ℝ ∞ S.move :=
  S.run.smooth

/-- Off the bands the motion rests. -/
theorem move_eq {y : ℝ × ℝ × ℝ} (h : |y.2.2 - 1 / 2| ∉ Icc (P.p - S.δ) (P.q + S.δ)) :
    S.move y = y :=
  (S.run.rest y h).eq_of_nhds

/-- A point whose image is off the bands is at rest. -/
theorem eq_of_move {y : ℝ × ℝ × ℝ}
    (h : |(S.move y).2.2 - 1 / 2| ∉ Icc (P.p - S.δ) (P.q + S.δ)) : S.move y = y :=
  S.run.injective (S.move_eq h)

/-- The motion keeps the times up to a distance from the middle outside the bands. -/
theorem abs_time_move {y : ℝ × ℝ × ℝ} {a : ℝ} (ha : a ∉ Icc (P.p - S.δ) (P.q + S.δ)) :
    (|(S.move y).2.2 - 1 / 2| ≤ a ↔ |y.2.2 - 1 / 2| ≤ a) ∧
      (a ≤ |(S.move y).2.2 - 1 / 2| ↔ a ≤ |y.2.2 - 1 / 2|) := by
  by_cases h : |y.2.2 - 1 / 2| ∈ Icc (P.p - S.δ) (P.q + S.δ)
  · have h' : |(S.move y).2.2 - 1 / 2| ∈ Icc (P.p - S.δ) (P.q + S.δ) := by
      by_contra hn
      rw [S.eq_of_move hn] at hn
      exact hn h
    simp only [mem_Icc, not_and_or, not_le] at ha
    rcases ha with ha | ha
    · exact ⟨⟨fun e => absurd e (by linarith [h'.1]), fun e => absurd e (by linarith [h.1])⟩,
        ⟨fun _ => by linarith [h.1], fun _ => by linarith [h'.1]⟩⟩
    · exact ⟨⟨fun _ => by linarith [h.2], fun _ => by linarith [h'.2]⟩,
        ⟨fun e => absurd e (by linarith [h'.2]), fun e => absurd e (by linarith [h.2])⟩⟩
  · rw [S.move_eq h]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The motion keeps the window. -/
theorem window_iff {y : ℝ × ℝ × ℝ} :
    (S.move y).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ↔
      y.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
  have e : ∀ z : ℝ, z ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) ↔ |z - 1 / 2| ≤ P.fin := fun z => by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [e, e]
  exact (S.abs_time_move fun h => by linarith [h.2, S.lt_fin]).1

include S in
/-- The nearer cut is off the bands. -/
theorem lev_lt_cut : P.lev < S.cutTime 0 ∧ S.cutTime 0 < P.p - S.δ := by
  have := S.lev_lt
  simp only [cutTime, Matrix.cons_val_zero]
  constructor <;> linarith

/-- At a time near the middle the motion rests. -/
theorem move_core {y : ℝ × ℝ × ℝ} (h : |y.2.2 - 1 / 2| ≤ S.cutTime 0) : S.move y = y :=
  S.move_eq fun h' => by linarith [h'.1, S.lev_lt_cut.2]

/-- **A coupon of a layer lies in a band over the places of its layer.** -/
theorem box_bounds (x : RegionIndex g) (c : Bool) {a : ℝ × ℝ} (ha : a ∈ unitSquare) :
    let y := straightBox x c (P.lam x) P.p P.q a
    (y.1, y.2.1) ∈ layerBox (layerOf x) S.e ∧ sheetTime c y.2.2 ∈ Ioo P.p P.q ∧
      |y.2.1 - rayPlace (.inl x)| ≤ S.ρ := by
  intro y
  obtain ⟨⟨a₁, a₁'⟩, a₂, a₂'⟩ := ha
  obtain ⟨hU, hlam, hD⟩ := S.coupon_fits x
  have hl := P.lam_pos x
  have hm := P.m_le
  have hρ := S.ρ_turn
  have hs0 : raySlope x ≠ 0 := fun h => by simpa [h] using (raySlope_pos x).1
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set U := |raySlope x| * P.lam x * (3 * Real.sqrt 2 / 5) * (a.1 - 1 / 2) with hUdef
  have hk : |3 * Real.sqrt 2 / 5 * (a.1 - 1 / 2)| ≤ 1 := by
    have := Real.sqrt_nonneg 2
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : |a.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (a.1 - 1 / 2)]
  have hU' : |U| ≤ S.ρ := by
    rw [hUdef, mul_assoc, abs_mul, abs_mul, abs_abs, abs_of_pos hl]
    exact (mul_le_of_le_one_right (by positivity) hk).trans hU
  have hQ : |U / raySlope x| ≤ P.lam x := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hs0), hUdef, mul_assoc, abs_mul, abs_mul, abs_abs,
      abs_of_pos hl]
    exact (mul_le_of_le_one_right (by positivity) hk).trans_eq (mul_comm _ _)
  have hdep : |straightScale (g + 2) * (slitDir.im / 20) * (U / raySlope x)| ≤ S.ρ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hQ (abs_nonneg _)).trans hD
  have e₁ : y.1 = 1 / 2 - outward (regionAbove x) / 16 -
      straightScale (g + 2) * (slitDir.im / 20) * (U / raySlope x) := rfl
  have e₂ : y.2.1 = rayPlace (.inl x) + U := rfl
  have e₃ : y.2.2 = 1 / 2 + outward c * ((P.p + P.q) / 2) +
      (P.q - P.p) * (P.lam x / 10) * (a.2 - 1 / 2) := rfl
  have hpl : |y.2.1 - rayPlace (.inl x)| ≤ S.ρ := by rwa [e₂, add_sub_cancel_left]
  refine ⟨⟨?_, S.near_mem x ?_⟩, ?_, hpl⟩
  · obtain ⟨d₁, d₂⟩ := abs_le.1 hdep
    rw [layerSide_layerOf, e₁]
    cases regionAbove x <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  · obtain ⟨d₁, d₂⟩ := abs_le.1 hpl
    have := S.ρ_room
    have := S.ρ_pos
    constructor <;> linarith
  · rw [e₃]
    have hw := mul_pos (sub_pos.2 P.p_lt) hl
    have h3 : |(P.q - P.p) * (P.lam x / 10) * (a.2 - 1 / 2)| ≤ (P.q - P.p) * (1 / 4) := by
      rw [mul_assoc, abs_mul, abs_of_pos (sub_pos.2 P.p_lt)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 P.p_lt).le
      rw [abs_mul, abs_of_pos (by positivity)]
      have : |a.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (a.2 - 1 / 2)]
    obtain ⟨d₁, d₂⟩ := abs_le.1 h3
    have := P.p_lt
    simp only [sheetTime]
    cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith

/-- **The moved coupons.** -/
theorem coupons : ∀ w ∈ (E.figure.map S.move).2, (∀ a, |(w.1 a).2.2 - 1 / 2| < P.lev) ∨
    ∃ x c, w = (S.box x c, coupon x c) := by
  rintro _ ⟨w, hw, rfl⟩
  rcases P.coupons w hw with h | ⟨x, c, rfl⟩
  · refine .inl fun a => ?_
    show |(S.move (w.1 a)).2.2 - 1 / 2| < P.lev
    rw [S.move_core ((h a).le.trans S.lev_lt_cut.1.le)]
    exact h a
  · exact .inr ⟨x, c, rfl⟩

section

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The moved figure is that of a diagram of the same value.** -/
theorem exists_moved (hθ : TensorCat.IsRibbon θ) {A : Boundary C} (hA : A.IsCentred)
    {E : Diagram A A} {P : StraightenedPicture E.figure T sl R N coupon} (S : RunSetting P) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      E'.figure = E.figure.map S.move := by
  obtain ⟨E', -, hfig, hval⟩ := exists_motionShape hθ hA hA E S.motion_smooth S.support_compact.1
    S.support_compact.2 S.motion_zero S.motion_off S.motion_injective S.motion_det fun d q hq => by
    change 0 < (fderiv ℝ S.move (E.plaque d q) _).2.2
    have hw : (unitSquare.domRestrict (E.plaque d), Arrow.mk (E.colouring.coupon d)) ∈
        E.figure.2 := ⟨d, rfl⟩
    rcases P.coupons _ hw with h | ⟨x, c, e⟩
    · have hid : S.move =ᶠ[𝓝 (E.plaque d q)] id := S.run.rest _ fun h' => by
        have h₁ : |(E.plaque d q).2.2 - 1 / 2| < P.lev := h ⟨q, hq⟩
        linarith [h'.1, S.lev_lt]
      rw [hid.fderiv_eq, fderiv_id]
      exact E.plaque_upward d q hq
    have hbox : ∀ a ∈ unitSquare, E.plaque d a = straightBox x c (P.lam x) P.p P.q a :=
      fun a ha => (congrFun ((Prod.ext_iff.1 e).1.trans (P.box_mem x c).2) ⟨a, ha⟩ :)
    have hline : HasDerivAt (fun s => straightBox x c (P.lam x) P.p P.q (q.1, s))
        (0, 0, (P.q - P.p) * (P.lam x / 10)) q.2 := by
      have h₃ : HasDerivAt (fun s => 1 / 2 + outward c * ((P.p + P.q) / 2) +
          (P.q - P.p) * (P.lam x / 10) * (s - 1 / 2)) ((P.q - P.p) * (P.lam x / 10)) q.2 := by
        simpa using (((hasDerivAt_id q.2).sub_const (1 / 2 : ℝ)).const_mul
          ((P.q - P.p) * (P.lam x / 10))).const_add (1 / 2 + outward c * ((P.p + P.q) / 2))
      simp only [straightBox]
      exact (hasDerivAt_const q.2 _).prodMk ((hasDerivAt_const q.2 _).prodMk h₃)
    have hplaque : HasDerivAt (fun s => E.plaque d (q.1, s))
        (fderiv ℝ (E.plaque d) q (0, 1)) q.2 :=
      ((E.plaque_contDiff d).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)) rfl
    have hv : fderiv ℝ (E.plaque d) q (0, 1) = (0, 0, (P.q - P.p) * (P.lam x / 10)) :=
      (uniqueDiffOn_Icc zero_lt_one q.2 hq.2).eq_deriv (Icc (0 : ℝ) 1) hplaque.hasDerivWithinAt
        (hline.hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_of_mem self_mem_nhdsWithin fun s hs => hbox _ ⟨hq.1, hs⟩) (hbox _ hq))
    rw [hv, hbox q hq]
    obtain ⟨D, χ, hD, hrate⟩ := S.run.rate _ _ (S.box_bounds x c hq).1
    rw [show S.move = S.motion 1 from rfl, hrate]
    simp only [mul_zero, add_zero]
    exact mul_pos hD (mul_pos (sub_pos.2 P.p_lt) (div_pos (P.lam_pos x) (by norm_num)))
  exact ⟨E', hval, hfig⟩

end

end RunSetting

end FurtherProofs.Orbifold

end
