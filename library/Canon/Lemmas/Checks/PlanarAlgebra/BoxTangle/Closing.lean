/-
Closing drawings in the standard box.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Smale
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Tangles

/-!
# Closing drawings in the standard box

A drawing in the standard box has strings below and above. When the lower strings are led up beside
the box, it becomes a drawing of a picture in the unit disc. Outside the box the new strings do not
depend on the drawing.

## Main results

* `Checks.BoxTangle.IsBoxDrawing.mem_iff_of_notMem`: drawings outside the open box.
* `Checks.BoxTangle.IsBoxDrawing.exists_isRoundDrawing`: two drawings are closed by the same
  strings.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {k : ℕ}

/-- There are finitely many strings at an edge of the standard box. -/
theorem finite_places (k : ℕ) : (places k).Finite :=
  ((finite_lt_nat k).image fun j : ℕ => (j : ℝ) + 1 - (k + 1) / 2).subset
    fun _ ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩

/-- The number of strings at an edge of the standard box. -/
theorem ncard_places (k : ℕ) : (places k).ncard = k := by
  have h : places k = (fun j : ℕ => (j : ℝ) + 1 - (k + 1) / 2) '' Iio k :=
    ext fun x => exists_congr fun j => and_congr_right fun _ => eq_comm
  rw [h, ncard_image_of_injective, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  intro i j hij
  simpa using hij

/-- The strings leave the standard box between its vertical edges. -/
theorem abs_lt_of_mem_places {x : ℝ} (hx : x ∈ places k) : |x| < ((k : ℝ) + 1) / 2 := by
  obtain ⟨j, hj, rfl⟩ := hx
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  exact abs_lt.2 ⟨by linarith, by linarith⟩

namespace IsBoxDrawing

variable {u u' : List (ShadedPlanar.Slice ι)} {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ}

/-- A drawing in the standard box, moved to the middle of the plane. -/
theorem isDrawing' (h : IsBoxDrawing X k u v ρ S) :
    IsDrawing X (fun i => v i - (((k : ℝ) + 1) / 2 : ℝ)) 0 1 (((k : ℝ) + 1) / 2) (places k) u
      (places k) ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) '' S) := by
  obtain ⟨δ, hδ, h⟩ := h.isDrawing
  exact h.mono hδ.1.le (by linarith [hδ.1]) le_rfl

/-- Outside the open box a drawing consists of vertical lines. -/
theorem mem_iff_of_notMem (h : IsBoxDrawing X k u v ρ S) {z : ℂ}
    (hz : z ∉ interior (standardBox k)) :
    z ∈ S ↔ (z.im ≤ 0 ∨ 1 ≤ z.im) ∧ z.re - ((k : ℝ) + 1) / 2 ∈ places k := by
  have hinj : Function.Injective fun z : ℂ => z - (((k : ℝ) + 1) / 2 : ℝ) := sub_left_injective
  rw [← hinj.mem_set_image]
  have him : (z - (((k : ℝ) + 1) / 2 : ℝ)).im = z.im := by simp
  have hre : (z - (((k : ℝ) + 1) / 2 : ℝ)).re = z.re - ((k : ℝ) + 1) / 2 := by
    rw [Complex.sub_re, Complex.ofReal_re]
  by_cases h0 : z.im ≤ 0
  · rw [h.isDrawing'.below _ (him.trans_le h0), hre]
    exact (and_iff_right (Or.inl h0)).symm
  by_cases h1 : 1 ≤ z.im
  · rw [h.isDrawing'.above _ (h1.trans_eq him.symm), hre]
    exact (and_iff_right (Or.inr h1)).symm
  refine iff_of_false (fun h2 => hz ?_) fun h2 => h2.1.elim h0 h1
  have h3 := abs_lt.1 (h.isDrawing'.abs_re_lt _ h2)
  rw [hre] at h3
  exact mem_interior_standardBox.2 ⟨⟨by linarith, by linarith⟩, not_le.1 h0, not_le.1 h1⟩

/-- **Closing drawings in the standard box.** Outside the box two drawings are continued by the same
strings: `k` nested minima below, whose right ends lead up beside the box. -/
theorem exists_isRoundDrawing {T T' : ShadedPlanar.Picture X (false, k)}
    (hT : T.word = ShadedPlanar.mins 0 k ++ u) (hT' : T'.word = ShadedPlanar.mins 0 k ++ u')
    (h : IsBoxDrawing X k u v ρ S) (h' : IsBoxDrawing X k u' v' ρ' S') :
    ∃ (b : ℂ) (l : ℝ) (R R' : Set ℂ), 0 < l ∧ (∀ z ∈ standardBox k, ‖b + l * z‖ < 1) ∧
      IsRoundDrawing T (fun i => b + l * v i) (fun i => l * ρ i) R ∧
      IsRoundDrawing T' (fun i => b + l * v' i) (fun i => l * ρ' i) R' ∧
      (∀ z ∈ interior (standardBox k), (b + l * z ∈ R ↔ z ∈ S) ∧ (b + l * z ∈ R' ↔ z ∈ S')) ∧
      ∀ z ∉ interior (standardBox k), b + l * z ∈ R ↔ b + l * z ∈ R' := by
  obtain ⟨y, l, hl, hy0, hy1, hlr⟩ := exists_fit (s' := -1 / 4) (t' := 1 / 4) 0 1
    (((k : ℝ) + 1) / 2) (by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨V, hV⟩ := exists_isMargin (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) < 1 / 2 by norm_num) 0 k
  rw [mul_zero, add_zero] at hy0
  rw [mul_one] at hy1
  -- the strings below and above the box
  have hp := h.isDrawing'.place hl y hV hlr (by norm_num)
  rw [mul_zero, add_zero, mul_one] at hp
  have hBn : (placeEnds l V (places k)).ncard = 2 * k := by
    rw [ncard_placeEnds hl hV hlr (finite_places k) fun x => abs_lt_of_mem_places, ncard_places]
    ring
  have hv : ShadedPlanar.Valid X false 0 (ShadedPlanar.mins 0 k) (2 * k) := by
    have h1 := runs_mins (X := X) (a := 0) (p := 0) le_rfl k
    rw [zero_add] at h1
    exact valid_iff.2 ⟨h1, isShaded_mins X false 0 k⟩
  obtain ⟨w, D, hD⟩ := exists_isDrawing hv (by rw [discs_mins]; exact List.nodup_nil)
    (show (-1 / 2 : ℝ) < y by linarith) (show (0 : ℝ) < 1 / 2 by norm_num) finite_empty (by simp)
    (ncard_empty ℝ) hp.finite_bottom (fun x => hp.abs_lt_of_mem_bottom) hBn
  obtain ⟨D', hD'⟩ := exists_isDrawing_nil X w (show y + l < 1 / 2 by linarith) hp.finite_bottom
    (finite_ends (2 * k)) (hBn.trans (ncard_ends _).symm) (fun x => hp.abs_lt_of_mem_bottom)
    fun x => abs_lt_of_mem_ends
  obtain ⟨b, hb⟩ : ∃ b : ℂ, ∀ z : ℂ, b + l * z = ⟨0, y⟩ + l * (z - (((k : ℝ) + 1) / 2 : ℝ)) :=
    ⟨⟨0, y⟩ - l * (((k : ℝ) + 1) / 2 : ℝ), fun z => by ring⟩
  have hre : ∀ z : ℂ, (b + l * z).re = l * (z.re - ((k : ℝ) + 1) / 2) := fun z => by
    rw [hb, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, zero_add]
  have him : ∀ z : ℂ, (b + l * z).im = y + l * z.im := fun z => by
    rw [hb, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hsurj : ∀ w : ℂ, ∃ z, b + l * z = w := fun w => ⟨(w - b) / l, by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hl.ne'), add_sub_cancel]⟩
  obtain ⟨R, hR⟩ : ∃ R : Set ℂ → Set ℂ, ∀ S, R S = stack y D (stack (y + l)
    (place y l V ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) '' S)) D') := ⟨_, fun _ => rfl⟩
  have hplace : ∀ (S : Set ℂ) (z : ℂ), b + l * z ∈ place y l V
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) '' S) ↔ z ∈ S ∨ (b + l * z).re ∈ V := fun S z => by
    refine or_congr ?_ Iff.rfl
    rw [hb, affine_mem_image hl, sub_left_injective.mem_set_image]
  have hnorm : ∀ z ∈ standardBox k, ‖b + l * z‖ < 1 := fun z ⟨⟨h1, h2⟩, h3, h4⟩ => by
    have h5 := Complex.norm_le_abs_re_add_abs_im (b + l * z)
    have h6 : |(b + l * z).re| ≤ 1 / 4 := by
      rw [hre, abs_mul, abs_of_pos hl]
      exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hl.le).trans hlr
    have h7 : |(b + l * z).im| < 1 / 4 := by
      rw [him, abs_lt]
      constructor <;> nlinarith
    linarith
  have hin : ∀ S, ∀ z ∈ interior (standardBox k), b + l * z ∈ R S ↔ z ∈ S := fun S z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_interior_standardBox.1 hz
    rw [hR, mem_stack_of_gt (by rw [him]; linarith [mul_pos hl h3]),
      mem_stack_of_lt (by rw [him]; linarith [mul_lt_mul_of_pos_left h4 hl]), hplace]
    refine or_iff_left fun hV' => (hV.le_abs _ hV').not_gt ?_
    rw [hre, abs_mul, abs_of_pos hl]
    exact (mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, by linarith⟩) hl).trans_le hlr
  have key : ∀ {T : ShadedPlanar.Picture X (false, k)} {u : List (ShadedPlanar.Slice ι)}
      {v : ι → ℂ} {ρ : ι → ℝ} {S : Set ℂ}, T.word = ShadedPlanar.mins 0 k ++ u →
      IsBoxDrawing X k u v ρ S →
      IsRoundDrawing T (fun i => b + l * v i) (fun i => l * ρ i) (R S) := by
    intro T u v ρ S hT h
    have hball : ∀ i, ∀ z : ℂ, b + l * z ∈ closedBall (b + l * v i) (2 * (l * ρ i)) ↔
        z ∈ closedBall (v i) (2 * ρ i) := fun i z => by
      rw [mem_closedBall, mem_closedBall, dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_left_comm,
        mul_le_mul_iff_right₀ hl]
    refine ⟨⟨fun i => mul_pos hl (h.pos i), fun i w hw => ?_, fun i w hw => ?_, fun i j hij => ?_⟩,
      ?_⟩
    · obtain ⟨z, rfl⟩ := hsurj w
      have hz := (hball i z).1 hw
      rw [hin S z (h.subset i hz), h.mem_iff i z hz, add_sub_add_left_eq_sub, ← mul_sub,
        mul_mem_cone_iff hl]
    · obtain ⟨z, rfl⟩ := hsurj w
      exact mem_ball_zero_iff.2 (hnorm z (interior_subset (h.subset i ((hball i z).1 hw))))
    · refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨z, rfl⟩ := hsurj w
      exact disjoint_left.1 (h.disjoint hij) ((hball i z).1 hw) ((hball j z).1 hw')
    · have hp := h.isDrawing'.place hl y hV hlr (by norm_num)
      rw [mul_zero, add_zero, mul_one] at hp
      simp only [← hb] at hp
      have h1 := (hD.congr_vertex (v' := fun i => b + l * v i) (by simp [discs_mins])).stack
        (hp.stack (hD'.congr_vertex (v' := fun i => b + l * v i) (by simp [ShadedPlanar.discs]))
          (by linarith) (by linarith)) (by linarith) (by linarith)
      rw [hT, hR]
      have h2 : u.map (ShadedPlanar.Slice.shift 0) = u := sh_zero u
      rwa [h2, List.append_nil] at h1
  refine ⟨b, l, R S, R S', hl, hnorm, key hT h, key hT' h', fun z hz => ⟨hin S z hz, hin S' z hz⟩,
    fun z hz => ?_⟩
  simp only [hR, stack, mem_ofPred_eq, hplace, h.mem_iff_of_notMem hz, h'.mem_iff_of_notMem hz]

end IsBoxDrawing

end Checks.BoxTangle
