/-
The strands that a saddle joins.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Interchange
import Canon.Lemmas.BarNatan.DiskCob3.SaddleAt

/-!
# The strands that a saddle joins

Before and after a saddle the smoothing consists, in the disc of the saddle, of two opposite
strands.  After the saddle they join the four ends in the other way.

## Main definitions and results

* `BarNatan.DiskCob3.crossingBranch`: one of the two strands in the unit disc.
* `BarNatan.DiskCob3.SaddleAt.exists_strands`, `BarNatan.DiskCob3.SaddleAt.exists_ends`
-/

open Set Metric Topology Real

namespace BarNatan.DiskCob3

/-- One of the two strands, in the open unit disc, of the smoothed crossing. -/
def crossingBranch : Set ℂ := {z | crossingFun 1 z = 0 ∧ 0 < z.re ∧ ‖z‖ < 1}

theorem isPreconnected_crossingBranch : IsPreconnected crossingBranch := by
  let β : ℝ → ℝ := fun s => smoothTransition (1 - 2 * s)
  have hβ : Continuous β := smoothTransition.continuous.comp (by fun_prop)
  have hβ0 : ∀ s, 0 ≤ β s := fun s => smoothTransition.nonneg _
  have hf : Monotone fun s => s - β s := fun s t h =>
    sub_le_sub h (smoothTransition.monotone (by linarith))
  let J : Set ℝ := {s | 0 ≤ s - β s} ∩ Iio 1
  have hJ : IsPreconnected J :=
    ((ordConnected_Ici.preimage_mono hf).inter ordConnected_Iio).isPreconnected
  -- the two halves of the strand
  let γ : ℝ → ℝ → ℂ := fun σ s => √((s + β s) / 2) + σ * √((s - β s) / 2) * Complex.I
  have hγ : ∀ σ, Continuous (γ σ) := fun σ => by fun_prop
  have hre : ∀ σ s, (γ σ s).re = √((s + β s) / 2) := fun σ s => by simp [γ]
  have him : ∀ σ s, (γ σ s).im = σ * √((s - β s) / 2) := fun σ s => by simp [γ]
  have hcross : ∀ z : ℂ, crossingFun 1 z = 0 ↔ z.re ^ 2 - z.im ^ 2 = β (‖z‖ ^ 2) := fun z => by
    rw [crossingFun, one_mul, sub_eq_zero, pow_two z, Complex.mul_re, ← pow_two, ← pow_two]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
  have h1 : crossingBranch = γ 1 '' J ∪ γ (-1) '' J := by
    ext z
    constructor
    · rintro ⟨h, hz, hz1⟩
      rw [hcross] at h
      have hn := hnorm z
      have hx : z.re = √((‖z‖ ^ 2 + β (‖z‖ ^ 2)) / 2) := by
        rw [← h, hn, add_add_sub_cancel, add_self_div_two, sqrt_sq hz.le]
      have hy : |z.im| = √((‖z‖ ^ 2 - β (‖z‖ ^ 2)) / 2) := by
        rw [← h, hn, ← sqrt_sq_eq_abs]
        congr 1
        ring
      have hJz : ‖z‖ ^ 2 ∈ J := by
        refine ⟨?_, (sq_lt_one_iff₀ (norm_nonneg z)).2 hz1⟩
        change 0 ≤ ‖z‖ ^ 2 - β (‖z‖ ^ 2)
        rw [← h, hn]
        linarith [sq_nonneg z.im]
      rcases abs_choice z.im with h2 | h2
      · exact .inl ⟨_, hJz, Complex.ext ((hre _ _).trans hx.symm) (by rw [him, ← hy, h2, one_mul])⟩
      · exact .inr ⟨_, hJz, Complex.ext ((hre _ _).trans hx.symm) (by rw [him, ← hy, h2]; ring)⟩
    · have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ s ∈ J, γ σ s ∈ crossingBranch := fun σ hσ s hs => by
        have hs0 : 0 ≤ s - β s := hs.1
        have hx : (γ σ s).re ^ 2 = (s + β s) / 2 := by
          rw [hre, sq_sqrt (by linarith [hβ0 s])]
        have hy : (γ σ s).im ^ 2 = (s - β s) / 2 := by
          rw [him, mul_pow, hσ, one_mul, sq_sqrt (by linarith)]
        have hn : ‖γ σ s‖ ^ 2 = s := by
          rw [hnorm, hx, hy]
          ring
        refine ⟨by rw [hcross, hn, hx, hy]; ring, ?_, ?_⟩
        · rw [hre, sqrt_pos]
          rcases (show 0 ≤ s by linarith [hβ0 s]).eq_or_lt with rfl | h
          · norm_num [β] at hs0
          · linarith [hβ0 s]
        · rw [← sq_lt_one_iff₀ (norm_nonneg _), hn]
          exact hs.2
      rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact key 1 (by norm_num) s hs
      · exact key (-1) (by norm_num) s hs
  obtain ⟨s, hs, h0⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 2), s - β s = 0 :=
    intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by simp [β], by simp [β]⟩
  have hsJ : s ∈ J := ⟨h0.ge, hs.2.trans_lt (by norm_num)⟩
  rw [h1]
  refine IsPreconnected.union (γ 1 s) (mem_image_of_mem _ hsJ) ⟨s, hsJ, ?_⟩
    (hJ.image _ (hγ 1).continuousOn) (hJ.image _ (hγ (-1)).continuousOn)
  simp [γ, h0]

variable {c : ℝ} {u w : ℂ}

theorem norm_eq_one_of_sq_eq (hu : u ^ 2 = c) (hc : c ^ 2 = 1) : ‖u‖ = 1 := by
  have h : u ^ 4 = 1 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, ← Complex.ofReal_pow, hc, Complex.ofReal_one]
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg u) four_ne_zero, ← norm_pow, h, norm_one]

/-- The two smoothings of a crossing are carried to each other by a rotation. -/
theorem crossingFun_mul (hu : u ^ 2 = c) (hc : c ^ 2 = 1) (z : ℂ) :
    crossingFun c (u * z) = 0 ↔ crossingFun 1 z = 0 := by
  have h : crossingFun c (u * z) = c * crossingFun 1 z := by
    rw [crossingFun, crossingFun, mul_pow, hu, Complex.re_ofReal_mul, norm_mul,
      norm_eq_one_of_sq_eq hu hc, one_mul]
    ring
  rw [h, mul_eq_zero, or_iff_right]
  rintro rfl
  norm_num at hc

/-- The smoothed crossing consists of two opposite strands. -/
theorem exists_eq_mul_of_crossingFun_eq_zero (hc : c ^ 2 = 1) (hw : crossingFun c w = 0)
    (hw1 : ‖w‖ < 1) : ∃ u : ℂ, u ^ 2 = c ∧ ∃ z ∈ crossingBranch, w = u * z := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) two_pos
  have h1 := norm_eq_one_of_sq_eq hu hc
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)
  obtain ⟨z, rfl⟩ : ∃ z, w = u * z := ⟨w / u, (mul_div_cancel₀ w hu0).symm⟩
  rw [crossingFun_mul hu hc] at hw
  rw [norm_mul, h1, one_mul] at hw1
  have hz : z.re ≠ 0 := fun h0 => by
    rw [crossingFun, pow_two, Complex.mul_re, h0, one_mul, mul_zero, zero_sub] at hw
    have h2 := smoothTransition.nonneg (1 - 2 * ‖z‖ ^ 2)
    have h3 : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
    rw [Complex.ext (w := 0) h0 h3] at hw
    norm_num at hw
  rcases hz.lt_or_gt with h | h
  · refine ⟨-u, by rw [neg_sq, hu], -z, ⟨?_, by rwa [Complex.neg_re, neg_pos], by rwa [norm_neg]⟩,
      (neg_mul_neg u z).symm⟩
    rw [crossingFun, neg_sq, norm_neg]
    exact hw
  · exact ⟨u, hu, z, ⟨hw, h, hw1⟩, rfl⟩

variable {B : Set ℂ} {k : ℂ ≃ₜ ℂ}

/-- The strand `k (u A)` for the strand `A` of the smoothed crossing in the unit disc. -/
theorem image_branch_subset {T : DiskCob3 B} (hk : k '' closedBall 0 1 ⊆ ball 0 1)
    (hT : ∀ w, ‖w‖ ≤ 1 → (k w ∈ T.curve ↔ crossingFun c w = 0)) (hc : c ^ 2 = 1)
    (hu : u ^ 2 = c) : (fun z => k (u * z)) '' crossingBranch ⊆ T.curve ∩ ball 0 1 := by
  rintro _ ⟨z, ⟨hz, -, hz1⟩, rfl⟩
  have h1 : ‖u * z‖ ≤ 1 := by
    rw [norm_mul, norm_eq_one_of_sq_eq hu hc, one_mul]
    exact hz1.le
  exact ⟨(hT _ h1).2 ((crossingFun_mul hu hc z).2 hz),
    hk (mem_image_of_mem k (mem_closedBall_zero_iff.2 h1))⟩

theorem isPreconnected_image_branch (k : ℂ ≃ₜ ℂ) (u : ℂ) :
    IsPreconnected ((fun z => k (u * z)) '' crossingBranch) :=
  isPreconnected_crossingBranch.image _ (k.continuous.comp (continuous_const_mul u)).continuousOn

namespace SaddleAt

variable {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {a : ℝ} {v : ℂ}

/-- Before the saddle. -/
theorem apply_mem_curve_iff (h : SaddleAt S S' C k a) (hw : ‖w‖ ≤ 1) :
    k w ∈ S.curve ↔ crossingFun (-a) w = 0 := by
  obtain ⟨ε, hε, hC⟩ := h.isCobordism.exists_top
  rw [← hC (k w) 1 (by linarith) le_rfl, h.inside w 1 hw ⟨zero_le_one, le_rfl⟩,
    ramp_of_ge (by norm_num)]

/-- After the saddle. -/
theorem apply_mem_curve_iff' (h : SaddleAt S S' C k a) (hw : ‖w‖ ≤ 1) :
    k w ∈ S'.curve ↔ crossingFun a w = 0 := by
  obtain ⟨ε, hε, hC⟩ := h.isCobordism.exists_bottom
  rw [← hC (k w) 0 le_rfl hε, h.inside w 0 hw ⟨le_rfl, zero_le_one⟩, ramp_of_le (by norm_num)]

/-- A saddle is vertical off a disc a little smaller than its own. -/
theorem isVerticalOff (h : SaddleAt S S' C k a) :
    IsVerticalOff (k '' closedBall 0 (3 / 4)) C := by
  intro z hz s hs t ht hzs
  by_cases hzk : z ∈ k '' ball 0 1
  · obtain ⟨w, hw, rfl⟩ := hzk
    have hw1 := (mem_ball_zero_iff.1 hw).le
    have hw2 : 3 / 4 < ‖w‖ := by
      by_contra! h1
      exact hz (mem_image_of_mem k (mem_closedBall_zero_iff.2 h1))
    have h1 : ∀ c, crossingFun c w = (w ^ 2).re := fun c => by
      rw [crossingFun, smoothTransition.zero_of_nonpos (by nlinarith), mul_zero, sub_zero]
    rw [h.inside w s hw1 hs, h1] at hzs
    rw [h.inside w t hw1 ht, h1, hzs]
  · exact (h.outside z t hzk).2 ⟨((h.outside z s hzk).1 hzs).1, ht⟩

/-- The disc of a saddle meets the smoothing. -/
theorem exists_mem (h : SaddleAt S S' C k a) : ∃ w : ℂ, ‖w‖ < 1 ∧ k w ∈ S.curve := by
  have h1 : ‖(⟨2 / 3, 2 / 3⟩ : ℂ)‖ ^ 2 = 8 / 9 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have h2 : ‖(⟨2 / 3, 2 / 3⟩ : ℂ)‖ < 1 := by
    nlinarith [norm_nonneg (⟨2 / 3, 2 / 3⟩ : ℂ)]
  refine ⟨_, h2, (h.apply_mem_curve_iff h2.le).2 ?_⟩
  rw [crossingFun, h1, smoothTransition.zero_of_nonpos (by norm_num), mul_zero, sub_zero, pow_two,
    Complex.mul_re, sub_self]

/-- A saddle joins two strands, which are opposite to each other in its disc. -/
theorem exists_strands (h : SaddleAt S S' C k a) (hw : ‖w‖ < 1) (hwS : k w ∈ S.curve)
    (hv : ‖v‖ < 1) (hvS : k v ∈ S.curve) :
    ∃ A A' : Set ℂ, A ⊆ S.curve ∩ ball 0 1 ∧ A' ⊆ S.curve ∩ ball 0 1 ∧ IsPreconnected A ∧
      IsPreconnected A' ∧ k w ∈ A ∧ k (-w) ∈ A' ∧
        (k v ∈ A ∧ k (-v) ∈ A' ∨ k v ∈ A' ∧ k (-v) ∈ A) := by
  have ha : (-a) ^ 2 = 1 := (neg_sq a).trans h.sq_eq_one
  obtain ⟨u, hu, z, hz, rfl⟩ :=
    exists_eq_mul_of_crossingFun_eq_zero ha ((h.apply_mem_curve_iff hw.le).1 hwS) hw
  obtain ⟨u', hu', y, hy, rfl⟩ :=
    exists_eq_mul_of_crossingFun_eq_zero ha ((h.apply_mem_curve_iff hv.le).1 hvS) hv
  have hS := fun w hw => h.apply_mem_curve_iff (w := w) hw
  refine ⟨_, _, image_branch_subset h.image_subset hS ha hu,
    image_branch_subset h.image_subset hS ha ((neg_sq u).trans hu),
    isPreconnected_image_branch k u, isPreconnected_image_branch k (-u), ⟨z, hz, rfl⟩,
    ⟨z, hz, congrArg k (neg_mul u z)⟩, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hu'.trans hu.symm) with rfl | rfl
  · exact .inl ⟨⟨y, hy, rfl⟩, y, hy, congrArg k (neg_mul _ y)⟩
  · exact .inr ⟨⟨y, hy, rfl⟩, y, hy, congrArg k (by rw [neg_mul, neg_neg])⟩

/-- Near the boundary of the disc of a saddle there are points of the two strands that lie on one
strand after the saddle. -/
theorem exists_ends (h : SaddleAt S S' C k a) (hw : ‖w‖ < 1) (hwS : k w ∈ S.curve) :
    ∃ p q : ℂ, 3 / 4 < ‖p‖ ∧ ‖p‖ < 1 ∧ 3 / 4 < ‖q‖ ∧ ‖q‖ < 1 ∧
      (∃ A ⊆ S.curve ∩ ball 0 1, IsPreconnected A ∧ k w ∈ A ∧ k p ∈ A) ∧
      (∃ A ⊆ S.curve ∩ ball 0 1, IsPreconnected A ∧ k (-w) ∈ A ∧ k q ∈ A) ∧
      ∃ A ⊆ S'.curve ∩ ball 0 1, IsPreconnected A ∧ k p ∈ A ∧ k q ∈ A := by
  have ha : (-a) ^ 2 = 1 := (neg_sq a).trans h.sq_eq_one
  obtain ⟨u, hu, z, hz, rfl⟩ :=
    exists_eq_mul_of_crossingFun_eq_zero ha ((h.apply_mem_curve_iff hw.le).1 hwS) hw
  have hS := fun w hw => h.apply_mem_curve_iff (w := w) hw
  have hS' := fun w hw => h.apply_mem_curve_iff' (w := w) hw
  have hu' : (Complex.I * u) ^ 2 = a := by
    rw [mul_pow, Complex.I_sq, hu]
    simp
  have hr : ∀ z : ℂ, z.re = 3 / 5 → z.im ^ 2 = (3 / 5) ^ 2 →
      z ∈ crossingBranch ∧ 3 / 4 < ‖z‖ ∧ ‖z‖ < 1 := fun z h1 h2 => by
    have h3 : ‖z‖ ^ 2 = 18 / 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two, h1, h2]
      norm_num
    have h4 : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    refine ⟨⟨?_, h1 ▸ by norm_num, h4⟩, by nlinarith [norm_nonneg z], h4⟩
    rw [crossingFun, h3, smoothTransition.zero_of_nonpos (by norm_num), mul_zero, sub_zero, pow_two,
      Complex.mul_re, ← pow_two, ← pow_two, h1, h2, sub_self]
  obtain ⟨hr₁, h₁, h₁'⟩ := hr ⟨3 / 5, 3 / 5⟩ rfl rfl
  obtain ⟨hr₂, h₂, h₂'⟩ := hr ⟨3 / 5, -(3 / 5)⟩ rfl (neg_sq _)
  have hn : ∀ y : ℂ, ‖u * y‖ = ‖y‖ := fun y => by
    rw [norm_mul, norm_eq_one_of_sq_eq hu ha, one_mul]
  refine ⟨u * ⟨3 / 5, 3 / 5⟩, -u * ⟨3 / 5, -(3 / 5)⟩, ?_, ?_, ?_, ?_,
    ⟨_, image_branch_subset h.image_subset hS ha hu, isPreconnected_image_branch k u,
      ⟨z, hz, rfl⟩, ⟨_, hr₁, rfl⟩⟩,
    ⟨_, image_branch_subset h.image_subset hS ha ((neg_sq u).trans hu),
      isPreconnected_image_branch k (-u), ⟨z, hz, congrArg k (neg_mul u z)⟩, ⟨_, hr₂, rfl⟩⟩,
    _, image_branch_subset h.image_subset hS' h.sq_eq_one hu',
      isPreconnected_image_branch k (Complex.I * u), ⟨_, hr₂, congrArg k ?_⟩,
      ⟨_, hr₁, congrArg k ?_⟩⟩
  · rwa [hn]
  · rwa [hn]
  · rwa [neg_mul, norm_neg, hn]
  · rwa [neg_mul, norm_neg, hn]
  · rw [mul_comm Complex.I, mul_assoc]
    congr 1
    apply Complex.ext <;> simp
  · rw [mul_comm Complex.I, mul_assoc, neg_mul, ← mul_neg]
    congr 1
    apply Complex.ext <;> simp

end SaddleAt

end BarNatan.DiskCob3
