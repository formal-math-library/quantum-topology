/-
Discs of a drawing are replaced.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Similar

/-!
# Discs of a drawing are replaced

A set of strings in the plane is changed in small discs about given points. There it is replaced by
given sets, made smaller.

## Main definitions

* `Checks.BoxTangle.IsReplaced`: discs of a set are replaced.

## Main results

* `Checks.BoxTangle.exists_isReplaced`: discs can be replaced if the sets agree outside.
* `Checks.BoxTangle.IsReplaced.isClosed`: closed sets stay closed.
* `Checks.BoxTangle.IsReplaced.leftCount_eq`: the number of points on the left.
-/

open Set Metric Filter Topology FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.BoxTangle

/-- A closed disc in coordinates about its centre. -/
theorem add_mul_mem_closedBall_iff {v u : ℂ} {ε r : ℝ} (hε : 0 < ε) :
    v + ε * u ∈ closedBall v r ↔ ε * ‖u‖ ≤ r := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hε.le]

/-- An open disc in coordinates about its centre. -/
theorem add_mul_mem_ball_iff {v u : ℂ} {ε : ℝ} (hε : 0 < ε) : v + ε * u ∈ ball v ε ↔ ‖u‖ < 1 := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hε.le, mul_lt_iff_lt_one_right hε]

/-- The points of a translate. -/
theorem mem_image_sub_iff {c w : ℂ} {S : Set ℂ} : w ∈ (fun z => z - c) '' S ↔ w + c ∈ S :=
  ⟨fun ⟨z, hz, h⟩ => by rwa [← h, sub_add_cancel], fun h => ⟨_, h, add_sub_cancel_right w c⟩⟩

variable {ι : Type} {v : ι → ℂ} {R : ι → ℝ} {ε : ℝ} {M : ι → Set ℂ} {S S' : Set ℂ}

/-- In the discs of radius `R i` about the points `v i` the set `S'` consists of the sets `M i`,
made smaller by `ε`. Outside the discs of radius `ε` it is the set `S`. -/
structure IsReplaced (v : ι → ℂ) (R : ι → ℝ) (ε : ℝ) (M : ι → Set ℂ) (S S' : Set ℂ) : Prop where
  pos : 0 < ε
  lt : ∀ i, ε < R i
  inside : ∀ i u, ε * ‖u‖ ≤ R i → (v i + ε * u ∈ S' ↔ u ∈ M i)
  outside : ∀ w, (∀ i, w ∉ ball (v i) ε) → (w ∈ S' ↔ w ∈ S)

/-- Discs can be replaced if the new sets agree with the old one outside the discs of radius `ε`. -/
theorem exists_isReplaced (hε : 0 < ε) (hR : ∀ i, ε < R i)
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (R i)) (closedBall (v j) (R j)))
    (hSM : ∀ i u, ε * ‖u‖ ≤ R i → 1 ≤ ‖u‖ → (v i + ε * u ∈ S ↔ u ∈ M i)) :
    ∃ S', IsReplaced v R ε M S S' := by
  have hsub : ∀ i, ball (v i) ε ⊆ closedBall (v i) (R i) := fun i =>
    (ball_subset_ball (hR i).le).trans ball_subset_closedBall
  refine ⟨{w | (∃ i u, ‖u‖ < 1 ∧ u ∈ M i ∧ w = v i + ε * u) ∨ (∀ i, w ∉ ball (v i) ε) ∧ w ∈ S}, hε,
    hR, fun i u hu => ⟨?_, fun h => ?_⟩, fun w hw => ⟨?_, fun h => .inr ⟨hw, h⟩⟩⟩
  · rintro (⟨j, z, hz, hzM, h⟩ | ⟨h, hS⟩)
    · obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) ((add_mul_mem_closedBall_iff hε).2 hu)
          (h ▸ hsub j ((add_mul_mem_ball_iff hε).2 hz))
      rwa [mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel h)]
    · exact (hSM i u hu (not_lt.1 fun h1 => h i ((add_mul_mem_ball_iff hε).2 h1))).1 hS
  · by_cases h1 : ‖u‖ < 1
    · exact .inl ⟨i, u, h1, h, rfl⟩
    · refine .inr ⟨fun j hj => ?_, (hSM i u hu (not_lt.1 h1)).2 h⟩
      by_cases hij : i = j
      · subst hij
        exact h1 ((add_mul_mem_ball_iff hε).1 hj)
      · exact disjoint_left.1 (hd hij) ((add_mul_mem_closedBall_iff hε).2 hu) (hsub j hj)
  · rintro (⟨i, u, hu, -, rfl⟩ | h)
    · exact absurd ((add_mul_mem_ball_iff hε).2 hu) (hw i)
    · exact h.2

namespace IsReplaced

/-- Discs are replaced in a translate. -/
theorem image_sub (h : IsReplaced v R ε M S S') (c : ℂ) :
    IsReplaced (fun i => v i - c) R ε M ((fun z => z - c) '' S) ((fun z => z - c) '' S') := by
  refine ⟨h.pos, h.lt, fun i u hu => ?_, fun w hw => ?_⟩
  · rw [mem_image_sub_iff, ← h.inside i u hu, add_right_comm, sub_add_cancel]
  · rw [mem_image_sub_iff, mem_image_sub_iff]
    refine h.outside _ fun i hi => hw i ?_
    rwa [mem_ball_iff_norm, sub_sub_eq_add_sub, ← mem_ball_iff_norm]

/-- Every point is seen from the centre of a disc, in its scale. -/
theorem exists_eq (h : IsReplaced v R ε M S S') (i : ι) (w : ℂ) : ∃ u : ℂ, w = v i + ε * u :=
  ⟨(ε⁻¹ : ℝ) * (w - v i), by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h.pos.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]⟩

/-- Near a point of a disc the new set is the given set, made smaller. -/
theorem eventually_inside (h : IsReplaced v R ε M S S') {i : ι} {u : ℂ} (hu : ε * ‖u‖ < R i) :
    ∀ᶠ w in 𝓝 (v i + ε * u), w ∈ S' ↔ w ∈ (fun z : ℂ => v i + ε * z) '' M i := by
  refine eventually_affine h.pos (v i) ?_
  filter_upwards [(continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds hu)]
    with z hz
  rw [affine_mem_image h.pos, h.inside i z (le_of_lt hz)]

/-- Near a point outside the discs nothing changes. -/
theorem eventually_outside [Finite ι] (h : IsReplaced v R ε M S S') {w : ℂ}
    (hw : ∀ i, w ∉ closedBall (v i) ε) : ∀ᶠ w' in 𝓝 w, w' ∈ S' ↔ w' ∈ S := by
  filter_upwards [eventually_all.2 fun i => isClosed_closedBall.isOpen_compl.mem_nhds (hw i)]
    with w' hw'
  exact h.outside w' fun i hi => hw' i (ball_subset_closedBall hi)

/-- When discs of a closed set are replaced by closed sets, the result is closed. -/
theorem isClosed [Finite ι] (h : IsReplaced v R ε M S S') (hS : IsClosed S)
    (hM : ∀ i, IsClosed (M i)) : IsClosed S' := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  by_cases hb : ∃ i, w ∈ closedBall (v i) ε
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨u, rfl⟩ := h.exists_eq i w
    have hi := ((add_mul_mem_closedBall_iff h.pos).1 hi).trans_lt (h.lt i)
    have h1 : ∀ᶠ z in 𝓝 u, z ∉ M i := (hM i).isOpen_compl.mem_nhds
      fun h1 => hw ((h.inside i u hi.le).2 h1)
    filter_upwards [h.eventually_inside hi, eventually_affine h.pos (v i)
      (P := fun w => w ∉ (fun z : ℂ => v i + ε * z) '' M i)
      (h1.mono fun z hz => by rwa [affine_mem_image h.pos])] with w h2 h3
    exact fun h4 => h3 (h2.1 h4)
  · have hb := not_exists.1 hb
    filter_upwards [h.eventually_outside hb, hS.isOpen_compl.mem_nhds fun h1 =>
      hw ((h.eventually_outside hb).self_of_nhds.2 h1)] with w' h1 h2
    exact fun h3 => h2 (h1.1 h3)

/-- The points on the left of a point in a disc lie in the new set of this disc or on the left of
the disc. -/
theorem leftCount_eq (h : IsReplaced v R ε M S S') {i : ι} {u : ℂ}
    (hv : ∀ j ≠ i, 2 * ε ≤ |(v j).im - (v i).im|) (hu : |u.im| < 1)
    (hM : ∀ w ∈ M i, w.im = u.im → w.re < u.re → ‖w‖ < 1)
    (hfin : {w ∈ M i | w.im = u.im ∧ w.re < u.re}.Finite)
    (hSfin : {x : ℝ | (⟨x, (v i + ε * u).im⟩ : ℂ) ∈ S}.Finite) :
    leftCount S' (v i + ε * u) =
      leftCount (S \ ball (v i) (R i)) (v i + ε * u) + leftCount (M i) u := by
  have hε := h.pos
  have him : ∀ w : ℂ, (v i + ε * w).im = (v i + ε * u).im ↔ w.im = u.im := fun w => by
    rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, add_right_inj,
      mul_right_inj' hε.ne']
  have hre : ∀ w : ℂ, (v i + ε * w).re < (v i + ε * u).re ↔ w.re < u.re := fun w => by
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      add_lt_add_iff_left, mul_lt_mul_iff_right₀ hε]
  have hout : ∀ w : ℂ, w.im = (v i + ε * u).im → w ∉ ball (v i) (R i) → (w ∈ S' ↔ w ∈ S) := by
    intro w hw hwi
    refine h.outside w fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      exact hwi (ball_subset_ball (h.lt j).le hj)
    · have h1 := (Complex.abs_im_le_norm (w - v j)).trans_lt (mem_ball_iff_norm.1 hj)
      have h2 : |w.im - (v i).im| < ε := by
        rw [hw, Complex.add_im, Complex.im_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos hε]
        exact mul_lt_of_lt_one_right hε hu
      rw [Complex.sub_im, abs_sub_comm] at h1
      linarith [hv j hji, abs_sub_le (v j).im w.im (v i).im]
  have hset : {w ∈ S' | w.im = (v i + ε * u).im ∧ w.re < (v i + ε * u).re} =
      {w ∈ S \ ball (v i) (R i) | w.im = (v i + ε * u).im ∧ w.re < (v i + ε * u).re} ∪
        (fun z : ℂ => v i + ε * z) '' {w ∈ M i | w.im = u.im ∧ w.re < u.re} := by
    ext w
    constructor
    · rintro ⟨hw, h1, h2⟩
      by_cases hwi : w ∈ ball (v i) (R i)
      · obtain ⟨z, rfl⟩ := h.exists_eq i w
        exact .inr ⟨z, ⟨(h.inside i z ((add_mul_mem_closedBall_iff hε).1
          (ball_subset_closedBall hwi))).1 hw, (him z).1 h1, (hre z).1 h2⟩, rfl⟩
      · exact .inl ⟨⟨(hout w h1 hwi).1 hw, hwi⟩, h1, h2⟩
    · rintro (⟨⟨hw, hwi⟩, h1, h2⟩ | ⟨z, ⟨hz, h1, h2⟩, rfl⟩)
      · exact ⟨(hout w h1 hwi).2 hw, h1, h2⟩
      · refine ⟨(h.inside i z ?_).2 hz, (him z).2 h1, (hre z).2 h2⟩
        exact (mul_le_of_le_one_right hε.le (hM z hz h1 h2).le).trans (h.lt i).le
  rw [leftCount, hset, ncard_union_eq ?_ ?_ (hfin.image _), ncard_image_of_injective]
  · rfl
  · exact fun z w hzw => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel hzw)
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨-, h1⟩, -⟩ ⟨z, ⟨hz, h2, h3⟩, rfl⟩
    exact h1 (ball_subset_ball (h.lt i).le ((add_mul_mem_ball_iff hε).2 (hM z hz h2 h3)))
  · refine (hSfin.image fun x => (⟨x, (v i + ε * u).im⟩ : ℂ)).subset ?_
    rintro w ⟨⟨hw, -⟩, h1, -⟩
    exact ⟨w.re, by rwa [← h1], by rw [← h1]⟩

end IsReplaced

end Checks.BoxTangle

end
