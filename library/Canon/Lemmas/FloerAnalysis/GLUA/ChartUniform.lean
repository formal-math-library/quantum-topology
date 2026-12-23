/-
A chart family along a strip is uniformly continuous in the fibre.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform estimates for a chart family

A chart family along a strip does not depend on the time beyond `R`, so on the strip and on a
closed ball inside its radius both the family and its inverse are uniformly continuous in the
fibre: close vectors have close images, and a point close to the image of a vector has a chart
value close to that vector.  The same holds for every family that takes all its values over a
compact set of base points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}

/-- The time cut to `[-R - 1, R + 1]`. -/
def clampPoint (R : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, max (-(R + 1)) (min q.2 (R + 1)))

theorem clampPoint_mem (hR : 0 ≤ R) {q : ℝ × ℝ} (hq : q ∈ strip) :
    clampPoint R q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1) :=
  ⟨hq.1, le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The times beyond which a chart family is static are cut to times of the same kind. -/
theorem clampPoint_cases (R : ℝ) (q : ℝ × ℝ) :
    clampPoint R q = q ∨ (R < q.2 ∧ R < (clampPoint R q).2) ∨
      (q.2 < -R ∧ (clampPoint R q).2 < -R) := by
  rcases lt_or_ge (R + 1) q.2 with h | h
  · exact Or.inr (Or.inl ⟨by linarith, by simp [clampPoint, min_eq_right h.le]⟩)
  rcases lt_or_ge q.2 (-(R + 1)) with h' | h'
  · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
    simp only [clampPoint]
    rw [min_eq_left h, max_eq_left h'.le]
    linarith
  · refine Or.inl (Prod.ext rfl ?_)
    simp only [clampPoint]
    rw [min_eq_left h, max_eq_right h']

/-- A chart family sees only the cut time: membership of the source and values are the same. -/
theorem chart_clampPoint (hC : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ}
    {v : Fin d → ℂ} (hv : (clampPoint R q, v) ∈ V) :
    (q, v) ∈ V ∧ Φ (q, v) = Φ (clampPoint R q, v) := by
  rcases clampPoint_cases R q with h | h | h
  · rw [h] at hv ⊢
    exact ⟨hv, rfl⟩
  · obtain ⟨hm, he⟩ := hC.static_pos (clampPoint R q, v) q.2 hv h.2 h.1
    exact ⟨hm, he.symm⟩
  · obtain ⟨hm, he⟩ := hC.static_neg (clampPoint R q, v) q.2 hv h.2 h.1
    exact ⟨hm, he.symm⟩

/-- The inverse of a chart family sees only the cut time. -/
theorem inverse_clampPoint (hC : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ} {z : X}
    (hz : (clampPoint R q, z) ∈ W) : (q, z) ∈ W ∧ Ψ (q, z) = Ψ (clampPoint R q, z) := by
  obtain ⟨hV, hΦ⟩ := hC.right_inv _ hz
  obtain ⟨hV', he⟩ := chart_clampPoint hC hV
  have h := hC.left_inv _ hV'
  rw [he, hΦ] at h
  exact h

/-- The compact part of the source that the estimates live on. -/
theorem clampPoint_prod_subset (hC : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ) :
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V :=
  fun _ hq => hC.subset_source ⟨⟨hq.1.1, mem_univ _⟩, closedBall_subset_ball hr hq.2⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A family that takes all its values over a compact set `K` is uniformly continuous in the
fibre on a closed ball. -/
theorem exists_dist_le_of_representatives {S K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hsub : K ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V) (hc : ContinuousOn Φ V)
    (hrep : ∀ p ∈ S, ∃ p' ∈ K, ∀ v, (p', v) ∈ V → Φ (p, v) = Φ (p', v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, dist v w < δ → dist (Φ (p, v)) (Φ (p, w)) ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (isCompact_closedBall 0 r)).uniformContinuousOn_of_continuous (hc.mono hsub)) ε hε
  refine ⟨δ, hδ, fun p hp v hv w hw hvw => ?_⟩
  obtain ⟨p', hp', heq⟩ := hrep p hp
  rw [heq v (hsub ⟨hp', hv⟩), heq w (hsub ⟨hp', hw⟩)]
  refine (H (p', v) ⟨hp', hv⟩ (p', w) ⟨hp', hw⟩ ?_).le
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hvw

omit [ChartedSpace (Fin d → ℂ) X] in
/-- For such a family and inverse a point close to the image of a vector lies in the target, with
chart value close to the vector. -/
theorem exists_dist_inverse_le_of_representatives {S K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hsub : K ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V) (hc : ContinuousOn Φ V)
    (hW : IsOpen W) (hcW : ContinuousOn Ψ W)
    (hl : ∀ q ∈ V, (q.1, Φ q) ∈ W ∧ Ψ (q.1, Φ q) = q.2)
    (hrep : ∀ p ∈ S, ∃ p' ∈ K, (∀ v, (p', v) ∈ V → Φ (p, v) = Φ (p', v)) ∧
      ∀ z, (p', z) ∈ W → (p, z) ∈ W ∧ Ψ (p, z) = Ψ (p', z)) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ p ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ z : X,
      dist z (Φ (p, v)) ≤ ε → (p, z) ∈ W ∧ dist (Ψ (p, z)) v ≤ m := by
  set L := (fun q => (q.1, Φ q)) '' (K ×ˢ closedBall (0 : Fin d → ℂ) r)
  have hL : IsCompact L := (hK.prod (isCompact_closedBall 0 r)).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk (hc.mono hsub))
  have hLW : L ⊆ W := image_subset_iff.2 fun q hq => (hl q (hsub hq)).1
  obtain ⟨ε₁, hε₁, hthick⟩ := hL.exists_thickening_subset_open hW hLW
  obtain ⟨ε₂, hε₂, hclose⟩ := Metric.mem_uniformity_dist.1
    (hL.uniformContinuousAt_of_continuousAt Ψ
      (fun q hq => hcW.continuousAt (hW.mem_nhds (hLW hq))) (Metric.dist_mem_uniformity hm))
  refine ⟨min ε₁ ε₂ / 2, by positivity, fun p hp v hv z hz => ?_⟩
  obtain ⟨p', hp', heq, hinv⟩ := hrep p hp
  have hV : (p', v) ∈ V := hsub ⟨hp', hv⟩
  rw [heq v hV] at hz
  have hmem : (p', Φ (p', v)) ∈ L := ⟨(p', v), ⟨hp', hv⟩, rfl⟩
  have hd : dist ((p', z) : (ℝ × ℝ) × X) (p', Φ (p', v)) < min ε₁ ε₂ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hz.trans_lt (half_lt_self (by positivity))
  obtain ⟨hpW, he⟩ := hinv z (hthick (mem_thickening_iff.2
    ⟨_, hmem, hd.trans_le (min_le_left _ _)⟩))
  refine ⟨hpW, ?_⟩
  have h : dist (Ψ (p', Φ (p', v))) (Ψ (p', z)) < m :=
    hclose (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _)) hmem
  rw [(hl _ hV).2] at h
  rw [he, dist_comm]
  exact h.le

/-- On the strip and a closed ball inside the radius, close vectors have close images. -/
theorem exists_dist_chart_le (hC : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, dist v w < δ → dist (Φ (q, v)) (Φ (q, w)) ≤ ε :=
  exists_dist_le_of_representatives (isCompact_Icc.prod isCompact_Icc)
    (clampPoint_prod_subset hC hr) hC.contMDiffOn.continuousOn
    (fun q hq => ⟨clampPoint R q, clampPoint_mem hC.time_nonneg hq,
      fun _ hv => (chart_clampPoint hC hv).2⟩) hε

/-- A point close to the image of a vector of a closed ball inside the radius lies in the target,
and its chart value is close to the vector. -/
theorem exists_dist_inverse_le (hC : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ) {m : ℝ}
    (hm : 0 < m) :
    ∃ ε > 0, ∀ q ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ z : X,
      dist z (Φ (q, v)) ≤ ε → (q, z) ∈ W ∧ dist (Ψ (q, z)) v ≤ m :=
  exists_dist_inverse_le_of_representatives (isCompact_Icc.prod isCompact_Icc)
    (clampPoint_prod_subset hC hr) hC.contMDiffOn.continuousOn hC.isOpen_target
    hC.contMDiffOn_inverse.continuousOn hC.left_inv
    (fun q hq => ⟨clampPoint R q, clampPoint_mem hC.time_nonneg hq,
      fun _ hv => (chart_clampPoint hC hv).2, fun _ hz => inverse_clampPoint hC hz⟩) hm

end FloerAnalysis.GLUA
