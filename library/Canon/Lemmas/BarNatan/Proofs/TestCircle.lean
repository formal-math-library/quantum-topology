/-
Comparing the strands of a smoothing by a small circle.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.SaddleFeet
import Canon.Lemmas.BarNatan.Proofs.CircleSaddle
import Canon.Lemmas.BarNatan.Proofs.Dots
import Canon.Lemmas.Jordan.AnnulusFilling

/-!
# The test circle

Let there be an endomorphism for each strand of each smoothing.  If it is natural, and the same for
two strands as soon as a saddle joins them, then it is the same for all strands of a smoothing: a
small circle may lie beside two strands, and saddles join it with both.

## Main results

* `BarNatan.DiskCob3l.eq_zero_of_saddle`
-/

open Set Metric Topology CategoryTheory Filter

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ}

/-- A disc in a connected open set leaves it connected. -/
theorem isPreconnected_sdiff_disc {U : Set ℂ} (hD : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = D)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hDU : D ⊆ U) : IsPreconnected (U \ D) := by
  obtain ⟨n, rfl⟩ := hD
  have h1 : Jordan.cell (n '' sphere 0 1) = n '' closedBall 0 1 := by
    rw [Jordan.cell_image, Jordan.cell_sphere one_pos]
  rw [← h1] at hDU ⊢
  exact ((Jordan.isJordanCurve_sphere one_pos).image n).isPreconnected_diff_cell hU hUc hDU

namespace AddsDisc

variable (h : AddsDisc S T D)

include h

theorem isPreconnected_frontier : IsPreconnected (frontier D) := by
  obtain ⟨n, rfl⟩ := h.isDisc
  rw [← n.image_frontier, frontier_closedBall _ one_ne_zero]
  exact (isPreconnected_sphere (by simp) 0 1).image n n.continuous.continuousOn

theorem subset_curve : S.curve ⊆ T.curve :=
  h.curve_eq ▸ subset_union_left

theorem frontier_subset_curve : frontier D ⊆ T.curve ∩ ball 0 1 :=
  subset_inter (h.curve_eq ▸ subset_union_right) (h.frontier_subset.trans h.subset)

end AddsDisc

end BarNatan.DiskCob3

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ} {g : ℂ ≃ₜ ℂ} {b z : ℂ}

/-- Births of circles beside a strand may be cancelled. -/
theorem birth_cancel (h : AddsDisc S T D) (hg : IsStrand S g) (hD : D ⊆ g '' ball 0 1)
    {X : DiskCob3l B} {y y' : X ⟶ (proj B).obj S}
    (e : y ≫ (proj B).map h.birth = y' ≫ (proj B).map h.birth) : y = y' := by
  have h1 := congrArg (· ≫ merge g h) e
  simpa only [Category.assoc, birth_merge h hg hD, Category.comp_id] using h1

/-- **The test circle**: a natural endomorphism for every strand which vanishes near the end `b` and
is the same for two strands as soon as a saddle joins them is zero. -/
theorem eq_zero_of_saddle (hb : b ∈ B) {Q : ∀ S : DiskCob3 B, ℂ → ((proj B).obj S ⟶ (proj B).obj S)}
    (h1 : ∀ (S : DiskCob3 B) (g : ℂ ≃ₜ ℂ), IsStrand S g → ∀ w ∈ ball (0 : ℂ) 1, w.im = 0 →
      Q S (g w) = Q S (g 0))
    (h2 : ∀ {S T : DiskCob3 B} {D : Set ℂ} (h : AddsDisc S T D), ∀ z ∈ S.curve, z ∈ ball (0 : ℂ) 1 →
      Q S z ≫ (proj B).map h.birth = (proj B).map h.birth ≫ Q T z)
    (h3 : ∀ {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ}, SaddleAt S S' C k a →
      ∀ w : ℂ, ‖w‖ < 1 → k w ∈ S.curve → Q S (k w) = Q S (k (-w)))
    (h4 : ∀ S, ∀ᶠ s : ℝ in 𝓝[<] 1, Q S (s • b) = 0) (hz : z ∈ S.curve)
    (hz1 : z ∈ ball (0 : ℂ) 1) : Q S z = 0 := by
  obtain ⟨r, hr, hr'⟩ := exists_ray S hb
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo r 1 := Ioo_mem_nhdsLT hr
  obtain ⟨s, hs, hs0⟩ := (h0.and (h4 S)).exists
  rw [← hs0]
  refine eq_of_isStrand isOpen_ball (convex_ball 0 1).isPreconnected Subset.rfl
    (fun g hg _ => h1 S g hg) (fun g g' hg hg' _ _ T D h hD hD' => ?_) hz hz1 (hr' s hs).1
    (hr' s hs).2
  have key : ∀ g, IsStrand S g → D ⊆ g '' ball 0 1 → ∃ x ∈ frontier D,
      Q S (g 0) ≫ (proj B).map h.birth = (proj B).map h.birth ≫ Q T x := by
    intro g hg hD
    obtain ⟨S', C, k, a, w, hC, hk, hw, hwS, hwD, -⟩ := h.exists_saddle hg hD
    obtain ⟨v, hv, e⟩ := hk (mem_image_of_mem k (mem_closedBall_zero_iff.2 hw.le))
    refine ⟨_, hwD, ?_⟩
    rw [← h3 hC w hw (h.subset_curve hwS), ← h2 h _ hwS (hC.image_subset (mem_image_of_mem k
      (mem_closedBall_zero_iff.2 hw.le))), ← e,
      h1 S g hg v hv ((hg.mem_iff v (ball_subset_closedBall hv)).1 (e ▸ hwS))]
  obtain ⟨x, hx, e⟩ := key g hg hD
  obtain ⟨y, hy, e'⟩ := key g' hg' hD'
  refine birth_cancel h hg hD ?_
  rw [e, e', eq_of_isPreconnected (h1 T) h.isPreconnected_frontier h.frontier_subset_curve hx hy]

end BarNatan.DiskCob3l

end
