import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Linearise
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Sketch
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.TurnedBox

/-!
# Drawings of tangles in the standard box

A tangle in normal position in the standard box is carried onto the drawing of a list of slices by a
diffeomorphism that moves only points in the interior of the box.

## Main results

* `Checks.BoxTangle.IsNormal.exists_isShownBy`: the drawing and the diffeomorphism.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-- Outside the box, a turn carries the rays through the marked points to the rays of a vertex. -/
theorem IsTurn.apply_mem_cone_iff {m : ℕ} {s : ℝ} {J : ℂ ≃ₜ ℂ} (h : IsTurn m s J) {z : ℂ}
    (hz : z ∉ interior (standardBox m)) : J z ∈ cone (2 * m) ↔ z ∈ spokes m := by
  have hz' : 1 / 2 ≤ ‖z - centre m‖ :=
    not_lt.1 fun h => hz (ball_centre_subset m (mem_ball_iff_norm.2 h))
  have hpos : ∀ w, 1 / 2 ≤ ‖w - centre m‖ → 0 < ‖J w‖ := fun w hw => by
    rw [h.norm_eq]
    exact mul_pos h.pos (by linarith)
  -- points of one ray are carried to points of one ray
  have key : ∀ w, 1 / 2 ≤ ‖w - centre m‖ → ∀ t : ℝ, 0 < t →
      (z = centre m + t * (w - centre m) ↔ J z = t * J w) := fun w hw t ht => by
    obtain ⟨l, hl, hlt⟩ : ∃ l : ℝ, 1 ≤ l ∧ 1 ≤ l * t :=
      ⟨max 1 t⁻¹, le_max_left _ _, by
        rw [← inv_mul_cancel₀ ht.ne']
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le⟩
    have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le hl).ne'
    have h1 := h.ray z (by linarith) l hl
    have h2 := h.ray w (by linarith) (l * t) hlt
    rw [Complex.ofReal_mul, mul_assoc, mul_assoc] at h2
    rw [← mul_right_inj' hl0 (b := J z), ← h1, ← h2, J.injective.eq_iff, add_right_inj,
      mul_right_inj' hl0, sub_eq_iff_eq_add']
  constructor
  · rintro (h0 | ⟨j, hj, t, ht, hzt⟩)
    · exact absurd (hpos z hz') (by simp [h0])
    · have hp := hpos _ (half_le_norm_mark ⟨j, hj⟩)
      have hm := h.mark ⟨j, hj⟩
      have ht0 : 0 < t := lt_of_le_of_ne ht fun h0 => (hpos z hz').ne' (by rw [hzt, ← h0]; simp)
      refine mem_iUnion.2 ⟨⟨j, hj⟩, _, div_pos ht0 hp,
        (key _ (half_le_norm_mark ⟨j, hj⟩) _ (div_pos ht0 hp)).2 ?_⟩
      set q := ‖J (standardBoxMark m ⟨j, hj⟩)‖
      rw [hm, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne', hzt]
  · intro h1
    obtain ⟨j, t, ht, h1⟩ := mem_iUnion.1 h1
    refine .inr ⟨j, j.2, t * ‖J (standardBoxMark m j)‖, by positivity, ?_⟩
    rw [(key _ (half_le_norm_mark j) t ht).1 h1, Complex.ofReal_mul, mul_assoc, ← h.mark]

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {k : ℕ} {J : ℕ → ℂ ≃ₜ ℂ} {s : ℕ → ℝ} {A : Set ℂ}
  {c : ι → ℂ ≃ₜ ℂ}

/-- **A tangle in normal position is carried onto a drawing.** Strings that are vertical lines are
vertical lines of the drawing, if the charts of the boxes keep away from them. -/
theorem IsNormal.exists_isShownBy_lines [Finite ι] (hJ : ∀ m, IsTurn m (s m) (J m))
    (h : IsNormal k J A (fun i => (X i).2) c) :
    ∃ (u : List (ShadedPlanar.Slice ι)) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (Θ : ℂ ≃ₜ ℂ),
      IsBoxDrawing X k u v ρ S ∧ (ShadedPlanar.discs u).Nodup ∧ (∀ i, i ∈ ShadedPlanar.discs u) ∧
        IsShownBy k J A (fun i => (X i).2) c v ρ S Θ ∧
          ∀ n < k, (∀ y ∈ Icc (0 : ℝ) 1, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ A ∧
            ∀ i z, ‖J (X i).2 z‖ ≤ 3 → c i z ≠ ⟨(n : ℝ) + 1, y⟩) →
              ∀ y : ℝ, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ S := by
  let ψ : ι → ℂ ≃ₜ ℂ := fun i => (J (X i).2).symm.trans (c i)
  have hψ : ∀ i z, ψ i (J (X i).2 z) = c i z := fun i z =>
    congrArg (c i) ((J (X i).2).symm_apply_apply z)
  have himage : ∀ i r, ψ i '' closedBall 0 r = c i '' {z | ‖J (X i).2 z‖ ≤ r} := fun i r => by
    ext z
    obtain ⟨z, rfl⟩ := (c i).surjective z
    rw [(c i).injective.mem_set_image, ← hψ, (ψ i).injective.mem_set_image, mem_closedBall_zero_iff]
    rfl
  obtain ⟨φ, v, ρ, hφ, hφo, hφi⟩ := linearise (ψ := ψ)
    (fun i => isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 (hJ _).diffeo).symm.trans
      (isOrientedDiffeo_iff.1 (h.chart i)))) fun i j hij => by
      simpa only [himage] using h.disjoint hij
  have hρ : ∀ i, 0 < ρ i := fun i => (hφi i).1
  have hφc : ∀ i z, ‖J (X i).2 z‖ ≤ 2 → φ (c i z) = v i + ρ i * J (X i).2 z := fun i z hz => by
    rw [← hψ, (hφi i).2 _ hz]
  have hC : IsCompact (⋃ i, ψ i '' closedBall 0 3) :=
    isCompact_iUnion fun i => (isCompact_closedBall _ _).image (ψ i).continuous
  have hCk : (⋃ i, ψ i '' closedBall 0 3) ⊆ interior (standardBox k) := iUnion_subset fun i => by
    rw [himage]
    rintro - ⟨z, hz, rfl⟩
    exact h.inside i z hz
  have hφk : IsInside k φ := ⟨_, hCk, hC, fun z hz => hφo z fun i hi => hz (mem_iUnion.2 ⟨i, hi⟩)⟩
  -- the points of the round discs
  have hdisc : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), ∃ w, ‖J (X i).2 w‖ ≤ 2 ∧ φ (c i w) = z ∧
      z - v i = ρ i * J (X i).2 w := fun i z hz => by
    obtain ⟨w, hw⟩ := (J (X i).2).surjective ((z - v i) / ρ i)
    have h1 : (ρ i : ℂ) * J (X i).2 w = z - v i := by
      rw [hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hρ i).ne')]
    have h2 : ‖J (X i).2 w‖ ≤ 2 := by
      rw [mem_closedBall_iff_norm, ← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le,
        mul_comm] at hz
      exact le_of_mul_le_mul_right hz (hρ i)
    exact ⟨w, h2, by rw [hφc i w h2, h1, add_sub_cancel], h1.symm⟩
  have hnorm : ∀ i, ∀ a b : ℂ, a - v i = ρ i * b → ‖a - v i‖ = ρ i * ‖b‖ := fun i a b h => by
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
  obtain ⟨ε, hε, hεC⟩ := exists_margin hC hCk
  obtain ⟨δ, hδ, hδA⟩ := h.vertical
  obtain ⟨S, hS, hSA⟩ := exists_isBoxSketch (X := X) (k := k) (v := v) (ρ := ρ) (A := φ '' A)
    (by
      have h1 : φ '' A ∩ standardBox k = φ '' (A ∩ standardBox k) := by
        ext z
        obtain ⟨z, rfl⟩ := φ.surjective z
        simp only [mem_inter_iff, φ.injective.mem_set_image, hφk.mem_standardBox_iff]
      rw [h1]
      exact φ.isClosed_image.2 h.isClosed)
    (fun z hz => by
      obtain ⟨z, rfl⟩ := φ.surjective z
      by_cases h1 : z ∈ interior (standardBox k)
      · exact (mem_interior_standardBox.1 (hφk.mem_interior_iff.2 h1)).1
      · rw [hφk.apply_eq h1] at hz ⊢
        refine h.re_pos z ⟨?_, hz.2⟩
        have h2 := hz.1
        rwa [← hφk.apply_eq h1, φ.injective.mem_set_image] at h2)
    ⟨min δ ε, lt_min hδ hε.1, fun z hz hz' => by
      have h1 : φ z = z := hφo z fun i hi => by
        have h2 := hεC z (mem_iUnion.2 ⟨i, hi⟩)
        rcases hz' with h | h <;> linarith [min_le_right δ ε]
      rw [← hδA z hz (hz'.imp (fun h => h.trans (min_le_left _ _)) fun h => by
        linarith [min_le_left δ ε]), ← φ.injective.mem_set_image (s := A), h1]⟩
    hρ
    (fun i z hz => by
      obtain ⟨w, hw, rfl, -⟩ := hdisc i z hz
      exact hφk.mem_interior_iff.2 (h.inside i w (by linarith)))
    (fun i j hij => disjoint_left.2 fun z hz hz' => by
      obtain ⟨w, hw, rfl, -⟩ := hdisc i z hz
      obtain ⟨w', hw', h1, -⟩ := hdisc j _ hz'
      exact disjoint_left.1 (h.disjoint hij) (mem_image_of_mem _ (hw.trans (by norm_num)))
        (φ.injective h1 ▸ mem_image_of_mem _ (hw'.trans (by norm_num))))
    (fun i z hz => by
      obtain ⟨w, hw, rfl, hwv⟩ := hdisc i z hz.1
      have h1 : 1 ≤ ‖J (X i).2 w‖ := by
        have h2 := hz.2
        rw [mem_ball_iff_norm, hnorm i _ _ hwv, not_lt] at h2
        exact le_of_mul_le_mul_left (by rwa [mul_one]) (hρ i)
      have h3 : w ∉ interior (standardBox (X i).2) := fun h2 => h1.not_gt (mem_ball_zero_iff.1
        ((hJ _).subset (mem_image_of_mem _ (interior_subset h2))))
      rw [φ.injective.mem_set_image, h.inner i w (hw.trans (by norm_num)), hwv,
        mul_mem_cone_iff (hρ i), (hJ _).apply_mem_cone_iff h3, and_iff_left h3])
    (fun z hz hz' => by
      obtain ⟨⟨z, hzA, rfl⟩, hzk⟩ := hz
      refine (h.curve z ⟨hzA, hφk.mem_interior_iff.1 hzk⟩ fun i hi => hz' i ?_).image hφ
      obtain ⟨w, hw, rfl⟩ := hi
      have h1 := mem_ball_zero_iff.1 ((hJ (X i).2).subset (mem_image_of_mem _ hw))
      rw [hφc i w (by linarith), mem_closedBall_iff_norm, hnorm i _ _ (add_sub_cancel_left _ _)]
      exact mul_le_of_le_one_right (hρ i).le h1.le)
  obtain ⟨u, v', ρ', Ψ, hΨ, hΨk, hD, hu, hu', hΨv, hline⟩ := hS.exists_isBoxDrawing
  refine ⟨u, v', ρ', _, φ.trans Ψ, hD, hu, hu', ⟨isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 hφ).trans (isOrientedDiffeo_iff.1 hΨ)), hφk.trans hΨk,
    fun i z hz => ?_, fun z hz hz' => ?_⟩, fun n hn hnA => hline _ fun y => ?_⟩
  · rw [φ.trans_apply, hφc i z (hz.trans one_le_two), hΨv i _ hz]
  · rw [φ.trans_apply, Ψ.injective.mem_set_image, ← hSA _ (hφk.mem_standardBox_iff.2 hz),
      φ.injective.mem_set_image]
    intro i hi
    obtain ⟨w, hw, h1, h2⟩ := hdisc i (φ z) (closedBall_subset_closedBall (by linarith [hρ i])
      (ball_subset_closedBall hi))
    have h3 : ‖J (X i).2 w‖ < 1 := by
      rw [mem_ball_iff_norm, hnorm i _ _ h2] at hi
      exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (hρ i).le
    refine hz' i ?_
    rw [φ.trans_apply, ← add_sub_cancel (v i) (φ z), h2, hΨv i _ h3.le, mem_ball_iff_norm,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD.pos i).le]
    exact mul_lt_of_lt_one_right (hD.pos i) h3
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · obtain ⟨h1, h2⟩ := hnA y hy
      have h3 : φ ⟨(n : ℝ) + 1, y⟩ = ⟨(n : ℝ) + 1, y⟩ := hφo _ fun i hi => by
        rw [himage] at hi
        obtain ⟨z, hz, h4⟩ := hi
        exact h2 i z hz h4
      have h4 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
      refine (hSA _ ⟨⟨by simp only; positivity, by simp only; linarith⟩, hy⟩ fun i hi => ?_).1
        ⟨_, h1, h3⟩
      obtain ⟨w, hw, h5, -⟩ := hdisc i _ (closedBall_subset_closedBall (by linarith [hρ i])
        (ball_subset_closedBall hi))
      exact h2 i w (by linarith) (φ.injective (h5.trans h3.symm))
    · obtain ⟨δ, hδ, h1⟩ := hS.vertical
      refine (h1 _ ?_).2 ⟨n, hn, rfl⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      exact hy.imp (fun h => h.le.trans hδ.1.le) fun h => by simp only; linarith [hδ.1]

/-- A tangle in normal position is carried onto a drawing. -/
theorem IsNormal.exists_isShownBy [Finite ι] (hJ : ∀ m, IsTurn m (s m) (J m))
    (h : IsNormal k J A (fun i => (X i).2) c) :
    ∃ (u : List (ShadedPlanar.Slice ι)) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (Θ : ℂ ≃ₜ ℂ),
      IsBoxDrawing X k u v ρ S ∧ (ShadedPlanar.discs u).Nodup ∧ (∀ i, i ∈ ShadedPlanar.discs u) ∧
        IsShownBy k J A (fun i => (X i).2) c v ρ S Θ :=
  let ⟨u, v, ρ, S, Θ, h1, h2, h3, h4, _⟩ := h.exists_isShownBy_lines hJ
  ⟨u, v, ρ, S, Θ, h1, h2, h3, h4⟩

end Checks.BoxTangle
