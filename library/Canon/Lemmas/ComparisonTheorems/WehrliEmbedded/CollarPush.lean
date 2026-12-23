/-
Pushing a set with a standard collar off the boundary of the solid cylinder.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Conical
import Mathlib.Topology.Homotopy.Basic

/-!
# Pushing a collar off the boundary

A set with a standard collar in the solid cylinder can be pushed off the boundary of the cylinder
inside itself, along its collar.

## Main results

* `ComparisonTheorems.WehrliEmbedded.HasCollar.exists_push`: the homotopy.
-/

open Set Metric BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- **Pushing a collar off the boundary.**  Let the set `A` have a standard collar.  The identity of
`A` is homotopic to a map into the smaller cylinder of the points at a distance at least `η` from
the side wall and from the two discs.  The homotopy fixes the points of the smaller cylinder, and it
brings no other point into the inside of the smaller cylinder. -/
theorem HasCollar.exists_push {P : Set ℂ} {ε η : ℝ} {A : Set (ℂ × ℝ)} (h : HasCollar P ε A)
    (hA : A ⊆ solidCylinder) (hη : 0 < η) (hηε : η ≤ ε) (hη2 : η < 1 / 2) :
    ∃ (r : C(A, A)) (H : (ContinuousMap.id A).Homotopy r),
      (∀ q, (r q : ℂ × ℝ) ∈ closedBall (0 : ℂ) (1 - η) ×ˢ Icc η (1 - η)) ∧
      (∀ s (q : A), (q : ℂ × ℝ) ∈ closedBall (0 : ℂ) (1 - η) ×ˢ Icc η (1 - η) → H (s, q) = q) ∧
      ∀ s (q : A), (q : ℂ × ℝ) ∉ ball (0 : ℂ) (1 - η) ×ˢ Ioo η (1 - η) →
        (H (s, q) : ℂ × ℝ) ∉ ball (0 : ℂ) (1 - η) ×ˢ Ioo η (1 - η) := by
  have hη1 : 0 < 1 - η := by linarith
  -- the factor for the radius and the new level
  let c : ℝ → ℂ → ℝ := fun s z => (1 - s) + s * ((1 - η) / max ‖z‖ (1 - η))
  let l : ℝ → ℝ → ℝ := fun s t => (1 - s) * t + s * max η (min t (1 - η))
  have hm : ∀ z : ℂ, 0 < max ‖z‖ (1 - η) := fun z => hη1.trans_le (le_max_right _ _)
  have hc0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < c s z := fun s hs z => by
    have h1 := div_pos hη1 (hm z)
    rcases hs.1.eq_or_lt with rfl | h2
    · simp [c]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h2 h1)
  have hc1 : ∀ s z, ‖z‖ ≤ 1 - η → c s z = 1 := fun s z hz => by
    simp only [c, max_eq_right hz, div_self hη1.ne']
    ring
  have hcn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 1 - η ≤ ‖z‖ → 1 - η ≤ ‖c s z • z‖ ∧ ‖c s z • z‖ ≤ ‖z‖ :=
    fun s hs z hz => by
      have h1 : ‖c s z • z‖ = (1 - s) * ‖z‖ + s * (1 - η) := by
        rw [norm_smul, Real.norm_of_nonneg (hc0 s hs z).le]
        simp only [c, max_eq_left hz]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ (hη1.trans_le hz).ne']
      rw [h1]
      constructor <;> nlinarith [hs.1, hs.2]
  have hl1 : ∀ s t, t ∈ Icc η (1 - η) → l s t = t := fun s t ht => by
    simp only [l, min_eq_left ht.2, max_eq_right ht.1]
    ring
  have hl0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η → l s t ∈ Icc 0 η :=
    fun s hs t ht h1 => by
      have h2 : l s t = (1 - s) * t + s * η := by
        simp only [l]
        rw [min_eq_left (by linarith), max_eq_left h1]
      rw [h2]
      constructor <;> nlinarith [hs.1, hs.2, ht.1]
  have hl2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 1 - η ≤ t → l s t ∈ Icc (1 - η) 1 :=
    fun s hs t ht h1 => by
      have h2 : l s t = (1 - s) * t + s * (1 - η) := by
        simp only [l]
        rw [min_eq_right h1, max_eq_right (by linarith)]
      rw [h2]
      constructor <;> nlinarith [hs.1, hs.2, ht.2]
  have hlI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, l s t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t ht => by
      rcases le_total t η with h1 | h1
      · exact Icc_subset_Icc_right (by linarith) (hl0 s hs t ht h1)
      rcases le_total (1 - η) t with h2 | h2
      · exact Icc_subset_Icc_left hη1.le (hl2 s hs t ht h2)
      · rwa [hl1 s t ⟨h1, h2⟩]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ A, (c s q.1 • q.1, l s q.2) ∈ A := fun s hs q hq => by
    have hz : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 (hA hq).1
    have ht := (hA hq).2
    rcases le_total ‖q.1‖ (1 - η) with h1 | h1
    · rw [hc1 s q.1 h1, one_smul]
      rcases le_total q.2 η with h2 | h2
      · have h3 := hl0 s hs q.2 ht h2
        rw [h.bottom _ _ hz h3.1 (h3.2.trans hηε), ← h.bottom _ _ hz ht.1 (h2.trans hηε)]
        exact hq
      rcases le_total (1 - η) q.2 with h3 | h3
      · have h4 := hl2 s hs q.2 ht h3
        rw [h.top _ _ hz (by linarith [h4.1]) h4.2, ← h.top _ _ hz (by linarith) ht.2]
        exact hq
      · rwa [hl1 s q.2 ⟨h2, h3⟩]
    · have h2 := hcn s hs q.1 h1
      have h3 := hlI s hs q.2 ht
      rw [h.wall _ _ (by linarith) (h2.2.trans hz) h3.1 h3.2,
        smul_div_norm_smul (hc0 s hs q.1), ← h.wall _ _ (by linarith) hz ht.1 ht.2]
      exact hq
  have hcont : Continuous fun x : unitInterval × A =>
      ((c x.1 x.2.1.1 • x.2.1.1, l x.1 x.2.1.2) : ℂ × ℝ) := by
    have h1 : ∀ x : unitInterval × A, max ‖x.2.1.1‖ (1 - η) ≠ 0 := fun x => (hm _).ne'
    have h2 : Continuous fun x : unitInterval × A => c x.1 x.2.1.1 := by
      simp only [c]
      exact (by fun_prop : Continuous fun x : unitInterval × A => 1 - (x.1 : ℝ)).add
        (Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) h1))
    exact (h2.smul (by fun_prop)).prodMk (by fun_prop)
  let F : C(unitInterval × A, A) :=
    ⟨fun x => ⟨_, hmem x.1 x.1.2 x.2 x.2.2⟩, hcont.subtype_mk _⟩
  refine ⟨F.comp ⟨fun q => (1, q), by fun_prop⟩, ⟨F, fun q => ?_, fun q => rfl⟩, fun q => ?_,
    fun s q hq => ?_, fun s q hq => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((1 - (0 : ℝ)) + 0 * ((1 - η) / max ‖q.1.1‖ (1 - η))) • q.1.1 = q.1.1
      rw [sub_zero, zero_mul, add_zero, one_smul]
    · show (1 - (0 : ℝ)) * q.1.2 + 0 * max η (min q.1.2 (1 - η)) = q.1.2
      ring
  · constructor
    · rw [mem_closedBall_zero_iff]
      show ‖c 1 q.1.1 • q.1.1‖ ≤ 1 - η
      rw [norm_smul, Real.norm_of_nonneg (hc0 1 ⟨zero_le_one, le_rfl⟩ _).le]
      show ((1 - 1) + 1 * ((1 - η) / max ‖q.1.1‖ (1 - η))) * ‖q.1.1‖ ≤ 1 - η
      rw [sub_self, zero_add, one_mul, div_mul_eq_mul_div, div_le_iff₀ (hm _)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hη1.le
    · show (1 - 1) * q.1.2 + 1 * max η (min q.1.2 (1 - η)) ∈ Icc η (1 - η)
      rw [sub_self, zero_mul, zero_add, one_mul]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · refine Subtype.ext (Prod.ext ?_ (hl1 s q.1.2 hq.2))
    show c s q.1.1 • q.1.1 = q.1.1
    rw [hc1 s _ (mem_closedBall_zero_iff.1 hq.1), one_smul]
  · rintro ⟨h1, h2⟩
    have h1 : ‖c s q.1.1 • q.1.1‖ < 1 - η := mem_ball_zero_iff.1 h1
    have h2 : l s q.1.2 ∈ Ioo η (1 - η) := h2
    refine hq ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩ <;> by_contra h3 <;> rw [not_lt] at h3
    · exact h1.not_ge (hcn s s.2 _ h3).1
    · exact h2.1.not_ge (hl0 s s.2 _ (hA q.2).2 h3).2
    · exact h2.2.not_ge (hl2 s s.2 _ (hA q.2).2 h3).1

end ComparisonTheorems.WehrliEmbedded
