/-
A margin round the levels and the slices of the tower.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Domain
import Canon.Lemmas.Manifold3.SmoothHandlebody

/-!
# Margins of the tower

The sublevels of the height of the tower are compact for every level. So what the levels and the
slices of the tower satisfy exactly is satisfied with a margin: one radius serves for the
intervals round all levels and round all slices.

## Main results

* `FusionFieldTheory.Handles.Tower.isCompact_height_le`: the sublevels are compact.
* `FusionFieldTheory.Handles.Tower.exists_margin`: **the margin.**
-/

open Set Filter Surface.StandardModel
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- A centre lies inside the unit interval. -/
theorem abs_centre_lt_one (i : Fin g) : |centre g i| < 1 :=
  abs_lt.2
    ⟨lt_of_lt_of_le (neg_one_lt_centre_sub_radius i) (sub_le_self _ (radius_pos i).le),
      lt_of_le_of_lt (le_add_of_nonneg_right (radius_pos i).le) (centre_add_radius_lt_one i)⟩

/-- Far from the origin the profile is at most `1 - x² - y²`, up to a positive factor. -/
theorem profile_le_of_four_le {g : ℕ} {x y : ℝ} (h : 4 ≤ x ^ 2 + y ^ 2) :
    profile g x y ≤ (1 - x ^ 2 - y ^ 2) * (8 / 9) ^ g := by
  have hd : 1 - x ^ 2 - y ^ 2 ≤ 0 := by linarith
  refine mul_le_mul_of_nonpos_left ?_ hd
  calc (8 / 9 : ℝ) ^ g = ∏ _i : Fin g, (8 / 9 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => by norm_num) fun i _ => ?_
  have hc := abs_centre_lt_one i
  have hr : (1 / (3 * (g : ℝ))) ^ 2 ≤ (1 / 3) ^ 2 := by
    have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Fin.pos i)
    refine pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) ?_) 2
    linarith
  show (8 / 9 : ℝ) ≤ (x - centre g i) ^ 2 + y ^ 2 - (1 / (3 * (g : ℝ))) ^ 2
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 2 ≤ s ∧ s ^ 2 = x ^ 2 + y ^ 2 :=
    ⟨Real.sqrt (x ^ 2 + y ^ 2), by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact Real.sqrt_le_sqrt h, Real.sq_sqrt (by positivity)⟩
  have hx : |x| ≤ s := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) (by linarith)
  have hxc : x * centre g i ≤ s * |centre g i| :=
    (le_abs_self _).trans ((abs_mul x _).le.trans (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
  nlinarith [sq_abs (centre g i), abs_nonneg (centre g i), mul_self_nonneg (s - |centre g i| - 1)]

/-- The sublevels of the height are compact. -/
theorem isCompact_height_le {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) :
    IsCompact {q | height g lam q ≤ t} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_height hlam).continuous continuous_const) ?_
  set W : ℝ := |t| * (1 + ∑ i, lam i) with hW
  set k : ℝ := (8 / 9 : ℝ) ^ g with hk
  have hk0 : 0 < k := by positivity
  have hk1 : k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨R, hR⟩ := (Manifold3.isCompact_smoothHandlebody g).isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).image
    ((contDiff_planeProfile (g := g) (n := (0 : ℕ))).continuous.comp
      (Continuous.prodMk (f := fun q : EuclideanSpace ℝ (Fin 3) => q 0) (g := fun q => q 1)
        (by fun_prop) (by fun_prop)))).bddAbove
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt ((max M 0 + W) + (W / k + 4)), fun q hq => ?_⟩
  have hw : |t * weight g lam (q 0) (q 1)| ≤ W := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans (one_le_weight hlam _ _))]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
      (abs_nonneg t)
    exact mul_le_of_le_one_right (hlam i) (mul_le_one₀ (bump_le_one i _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  have hle : q 2 ^ 2 ≤ profile g (q 0) (q 1) + W := by
    have h : height g lam q ≤ t := hq
    rw [height, div_le_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _))] at h
    linarith [(abs_le.1 hw).2]
  have hW0 : 0 ≤ W := mul_nonneg (abs_nonneg _)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hlam i))
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hM0 := le_max_left M 0
  have hM1 := le_max_right M 0
  have hWk : 0 ≤ W / k := div_nonneg hW0 hk0.le
  rcases le_or_gt (q 0 ^ 2 + q 1 ^ 2) 4 with h4 | h4
  · have hball : (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall 0 2 := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp [Fin.sum_univ_three]
      linarith
    have hP : profile g (q 0) (q 1) ≤ M := hM ⟨_, hball, by simp [planeProfile]⟩
    linarith
  · have hP := profile_le_of_four_le (g := g) h4.le
    rw [← hk] at hP
    have h2 := sq_nonneg (q 2)
    have hqk : (q 0 ^ 2 + q 1 ^ 2 - 1) * k ≤ W := by linarith
    have hd : q 0 ^ 2 + q 1 ^ 2 - 1 ≤ W / k := (le_div_iff₀ hk0).2 hqk
    linarith [mul_nonneg (show (0 : ℝ) ≤ q 0 ^ 2 + q 1 ^ 2 - 1 by linarith) hk0.le]

/-- A continuous function that is positive on a compact set stays above a positive number there. -/
private theorem exists_pos_forall_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {φ : X → ℝ} (hφ : Continuous φ) (h : ∀ x ∈ K, 0 < φ x) : ∃ η > 0, ∀ x ∈ K, η < φ x :=
  let ⟨η, hη, hle⟩ := hK.exists_forall_le' hφ.continuousOn h
  ⟨η / 2, half_pos hη, fun x hx => (half_lt_self hη).trans_le (hle x hx)⟩

/-- **The margin of the tower.** There is a radius `η` below which the levels stay regular and the
ends of the slabs transversal, the slabs widened by `η` meet the sublevel `η` away from the axis
only, and this sublevel has `x` and `y` of size less than two. -/
theorem exists_margin {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) (c : Fin (g + 1) → ℝ)
    (hreg : ∀ k q, height g lam q = c k → fderiv ℝ (height g lam) q ≠ 0)
    (hslab : ∀ (i : Fin g) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - centre g i| ≤ halfWidth g →
      height g lam q ≤ 0 → halfWidth g < |q 1| ∧ |q 1| ≤ 1)
    (hslice : ∀ (i : Fin g) q, |q 0 - centre g i| = halfWidth g → height g lam q ∈ Icc (c 0) 0 →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ η, 0 < η ∧
      (∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
        fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (i : Fin g) q, |(|q 0 - centre g i|) - halfWidth g| ≤ η →
        height g lam q ∈ Icc (c 0 - η) η →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ (i : Fin g) q, |q 0 - centre g i| ≤ halfWidth g + η → height g lam q ≤ η →
        halfWidth g < |q 1|) ∧
      ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2 := by
  have hT : Continuous (height g lam) := (contDiff_height hlam).continuous
  have hdT : Continuous (fderiv ℝ (height g lam)) :=
    (contDiff_height hlam).continuous_fderiv (by simp)
  have hK := isCompact_height_le hlam 1
  -- levels
  obtain ⟨η₁, hη₁, h₁⟩ := exists_pos_forall_lt
    ((isCompact_univ (X := Fin (g + 1))).prod
      (hK.inter_right (isClosed_eq hdT continuous_const (g := fun _ => 0))))
    (φ := fun p : Fin (g + 1) × EuclideanSpace ℝ (Fin 3) => |height g lam p.2 - c p.1|)
    ((hT.comp continuous_snd).sub ((continuous_of_discreteTopology (f := c)).comp
      continuous_fst)).abs
    fun p hp => abs_pos.2 (sub_ne_zero.2 fun h => hreg _ _ h hp.2.2)
  -- slices
  have hpart : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (height g lam) q (EuclideanSpace.single j 1) := fun j =>
    hdT.clm_apply continuous_const
  have hx : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j => by fun_prop
  have hci : Continuous fun i : Fin g => centre g i := continuous_of_discreteTopology
  obtain ⟨η₂, hη₂, h₂⟩ := exists_pos_forall_lt
    ((isCompact_univ (X := Fin g)).prod
      (hK.inter_right ((isClosed_eq (hpart 1) continuous_const (g := fun _ => 0)).inter
        (isClosed_eq (hpart 2) continuous_const (g := fun _ => 0)))))
    (φ := fun p : Fin g × EuclideanSpace ℝ (Fin 3) =>
      max |(|p.2 0 - centre g p.1|) - halfWidth g|
        (max (c 0 - height g lam p.2) (height g lam p.2)))
    (((((hx 0).comp continuous_snd).sub (hci.comp continuous_fst)).abs.sub continuous_const).abs.max
      ((continuous_const.sub (hT.comp continuous_snd)).max (hT.comp continuous_snd)))
    fun p hp => by
      by_contra h
      rw [not_lt] at h
      obtain ⟨ha, hb⟩ := max_le_iff.1 h
      obtain ⟨hb, hc⟩ := max_le_iff.1 hb
      rcases hslice p.1 p.2 (sub_eq_zero.1 (abs_nonpos_iff.1 ha)) ⟨sub_nonpos.1 hb, hc⟩ with
        h' | h'
      exacts [h' hp.2.2.1, h' hp.2.2.2]
  -- the axis in the slabs
  obtain ⟨η₃, hη₃, h₃⟩ := exists_pos_forall_lt
    ((isCompact_univ (X := Fin g)).prod
      (hK.inter_right (isClosed_le (hx 1).abs continuous_const (g := fun _ => halfWidth g))))
    (φ := fun p : Fin g × EuclideanSpace ℝ (Fin 3) =>
      max (|p.2 0 - centre g p.1| - halfWidth g) (height g lam p.2))
    (((((hx 0).comp continuous_snd).sub (hci.comp continuous_fst)).abs.sub continuous_const).max
      (hT.comp continuous_snd))
    fun p hp => by
      by_contra h
      rw [not_lt] at h
      obtain ⟨ha, hb⟩ := max_le_iff.1 h
      exact absurd hp.2.2 (not_le.2 (hslab p.1 p.2 (sub_nonpos.1 ha) hb).1)
  -- the region
  obtain ⟨η₄, hη₄, h₄⟩ := exists_pos_forall_lt
    (hK.inter_right ((isClosed_le continuous_const (hx 0).abs (f := fun _ => (2 : ℝ))).union
      (isClosed_le continuous_const (hx 1).abs (f := fun _ => (2 : ℝ)))))
    (φ := height g lam) hT fun q hq => by
      by_contra h
      rw [not_lt] at h
      obtain ⟨hu, -⟩ := profile_nonneg_iff.1 (nonneg_of_height_le hlam le_rfl h).2
      rcases hq.2 with h' | h'
      · have h2 : (2 : ℝ) ≤ |q 0| := h'
        nlinarith [sq_abs (q 0), sq_nonneg (q 1), abs_nonneg (q 0)]
      · have h2 : (2 : ℝ) ≤ |q 1| := h'
        nlinarith [sq_abs (q 1), sq_nonneg (q 0), abs_nonneg (q 1)]
  refine ⟨min (min η₁ η₂) (min (min η₃ η₄) 1),
    lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₃ hη₄) one_pos), fun k q hq hk h => ?_,
    fun i q hi hq => ?_, fun i q hi hq => ?_, fun q hq => ?_⟩
  all_goals
    have e₁ : min (min η₁ η₂) (min (min η₃ η₄) 1) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
    have e₂ : min (min η₁ η₂) (min (min η₃ η₄) 1) ≤ η₂ :=
      (min_le_left _ _).trans (min_le_right _ _)
    have e₃ : min (min η₁ η₂) (min (min η₃ η₄) 1) ≤ η₃ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have e₄ : min (min η₁ η₂) (min (min η₃ η₄) 1) ≤ η₄ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have e₅ : min (min η₁ η₂) (min (min η₃ η₄) 1) ≤ 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
  · exact absurd (hk.trans e₁) (not_le.2 (h₁ (k, q) ⟨trivial, hq.trans e₅, h⟩))
  · by_contra h
    simp only [not_or, not_not] at h
    refine absurd (h₂ (i, q) ⟨trivial, hq.2.trans e₅, h⟩) (not_lt.2 (max_le (hi.trans e₂)
      (max_le ?_ (hq.2.trans e₂))))
    linarith [hq.1]
  · by_contra h
    rw [not_lt] at h
    exact absurd (h₃ (i, q) ⟨trivial, hq.trans e₅, h⟩)
      (not_lt.2 (max_le (by linarith) (hq.trans e₃)))
  · by_contra h
    rw [not_and_or, not_lt, not_lt] at h
    exact absurd (h₄ q ⟨hq.trans e₅, h⟩) (not_lt.2 (hq.trans e₄))

end FusionFieldTheory.Handles.Tower
