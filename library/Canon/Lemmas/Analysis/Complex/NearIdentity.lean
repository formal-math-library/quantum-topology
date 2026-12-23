/-
Holomorphic maps near the identity of a disc.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Near the identity

A map holomorphic on a disc and uniformly near the identity there is injective on the concentric
disc of half the radius and takes every value of a smaller disc.

## Main results

* `Complex.exists_inverse_of_near_id`: the continuous inverse on the smaller disc.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace Complex

/-- **Near the identity.** A continuous inverse on the disc of a quarter of the radius. -/
theorem exists_inverse_of_near_id {φ : ℂ → ℂ} {r ε : ℝ} (hε : 0 < ε) (hεr : 8 * ε ≤ r)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hφc : ContinuousOn φ (closedBall 0 r))
    (hnear : ∀ z ∈ closedBall (0 : ℂ) r, ‖φ z - z‖ ≤ ε) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 (r / 4)) ∧
      ∀ z ∈ closedBall (0 : ℂ) (r / 4), g z ∈ closedBall (0 : ℂ) (r / 2) ∧ φ (g z) = z ∧
        ‖g z - z‖ ≤ ε := by
  have hr : 0 < r := by linarith
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hψ : DifferentiableOn ℂ (fun z => φ z - z) (ball 0 r) := hφ.sub differentiableOn_id
  -- the derivative is near one on the half disc
  have hder : ∀ z ∈ closedBall (0 : ℂ) (r / 2), ‖deriv (fun z => φ z - z) z‖ ≤ 1 / 2 := by
    intro z hz
    have hcl : closedBall z (r / 4) ⊆ ball (0 : ℂ) r := fun w hw => by
      rw [mem_closedBall] at hw hz
      exact mem_ball.2 ((dist_triangle w z 0).trans_lt (by linarith))
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < r / 4) ?_
      fun w hw => hnear w (ball_subset_closedBall (hcl (sphere_subset_closedBall hw)))).trans ?_
    · exact (hψ.mono ((closure_ball z (by linarith : r / 4 ≠ 0)).subset.trans hcl)).diffContOnCl
    · rw [div_le_iff₀ (by linarith : (0 : ℝ) < r / 4)]
      linarith
  have hlip : ∀ a ∈ closedBall (0 : ℂ) (r / 2), ∀ b ∈ closedBall (0 : ℂ) (r / 2),
      ‖(φ b - b) - (φ a - a)‖ ≤ 1 / 2 * ‖b - a‖ := fun a ha b hb =>
    (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hψ.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hder ha hb
  have hinj : InjOn φ (closedBall (0 : ℂ) (r / 2)) := fun a ha b hb h => by
    have := hlip a ha b hb
    rw [h, show φ b - b - (φ b - a) = -(b - a) by ring, norm_neg] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (b - a)]))).symm
  -- the smaller disc is covered
  have hcover : ball (0 : ℂ) (3 * r / 8) ⊆ φ '' ball 0 (r / 2) := by
    have hopen : IsOpen (φ '' ball (0 : ℂ) (r / 2)) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have ha' := hsub (ball_subset_closedBall ha)
      have hA : AnalyticAt ℂ φ a := hφ.analyticAt (isOpen_ball.mem_nhds ha')
      have hne : deriv φ a ≠ 0 := fun h0 => by
        have h1 := hder a (ball_subset_closedBall ha)
        rw [deriv_fun_sub hA.differentiableAt differentiableAt_fun_id, h0, deriv_id'', zero_sub,
          norm_neg, norm_one] at h1
        norm_num at h1
      rw [← hA.hasStrictDerivAt.map_nhds_eq hne]
      exact image_mem_map (isOpen_ball.mem_nhds ha)
    refine (convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset hopen ?_ ?_
    · refine ⟨φ 0, ?_, ⟨0, mem_ball_self (by linarith), rfl⟩⟩
      have := hnear 0 (mem_closedBall_self hr.le)
      rw [sub_zero] at this
      rw [mem_ball_zero_iff]
      linarith
    · rintro z ⟨hz, hzb⟩
      have hc : IsCompact (φ '' closedBall (0 : ℂ) (r / 2)) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          (hφc.mono (closedBall_subset_closedBall (by linarith)))
      obtain ⟨a, ha, rfl⟩ := hc.isClosed.closure_subset_iff.2
        (image_mono ball_subset_closedBall) hz
      refine ⟨a, ?_, rfl⟩
      have h1 := hnear a (closedBall_subset_closedBall (by linarith) ha)
      rw [mem_ball_zero_iff] at hzb ⊢
      linarith [norm_le_norm_add_norm_sub' a (φ a), norm_sub_rev a (φ a)]
  -- the inverse
  set g := Function.invFunOn φ (closedBall (0 : ℂ) (r / 2))
  have hsub' : closedBall (0 : ℂ) (r / 4) ⊆ ball 0 (3 * r / 8) :=
    closedBall_subset_ball (by linarith)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) (r / 4),
      g z ∈ closedBall (0 : ℂ) (r / 2) ∧ φ (g z) = z := fun z hz => by
    obtain ⟨a, ha, h⟩ := hcover (hsub' hz)
    exact Function.invFunOn_pos ⟨a, ball_subset_closedBall ha, h⟩
  refine ⟨g, ?_, fun z hz => ⟨(hmem z hz).1, (hmem z hz).2, ?_⟩⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨φ '' (closedBall (0 : ℂ) (r / 2) ∩ C),
      (((isCompact_closedBall _ _).inter_right hC).image_of_continuousOn
        (hφc.mono (inter_subset_left.trans (closedBall_subset_closedBall (by linarith))))).isClosed,
      ?_⟩
    ext z
    refine ⟨fun ⟨hz, hzb⟩ => ⟨⟨g z, ⟨(hmem z hzb).1, hz⟩, (hmem z hzb).2⟩, hzb⟩, ?_⟩
    rintro ⟨⟨a, ⟨ha, haC⟩, rfl⟩, hzb⟩
    refine ⟨?_, hzb⟩
    show g (φ a) ∈ C
    rwa [hinj (hmem _ hzb).1 ha (hmem _ hzb).2]
  · have := hnear _ (closedBall_subset_closedBall (by linarith) (hmem z hz).1)
    rwa [(hmem z hz).2, norm_sub_rev] at this

end Complex
