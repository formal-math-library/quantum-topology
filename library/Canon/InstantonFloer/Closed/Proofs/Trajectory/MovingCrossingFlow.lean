/-
Solutions along a path of frames with bounded velocity on a punctured interval.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationVelocity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTime

/-!
# Moving solutions with bounded velocity off a time

In the components of a fixed frame a solution along a path of frames and gradients solves
`B' = S (*F_B + G B)` with `S = frameStar`.  One with bounded velocity on an interval without a
time is bounded there and agrees near each time with a solution on the line.  In the components
of the frame of each time, moved by the root of the ratio of the volumes to the fields of one
frame `f`, the velocity evolves by the moving Hessian up to terms of order zero.

* `FarTopology.InstantonClosed.IsMovingCrossing`: such a solution.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_bounds`: its bounds.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_model`: the solution near a time.
* `FarTopology.InstantonClosed.crossingPath`: the velocity in the model of `f`.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A solution along a path of frames and gradients with bounded velocity on a punctured
interval. -/
structure IsMovingCrossing (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (G : ℝ → Form M → Form M) (B : ℝ → Form M) (a b t₀ : ℝ) : Prop where
  /-- The time is after the beginning. -/
  lt_left : a < t₀
  /-- And before the end. -/
  lt_right : t₀ < b
  /-- The solution is smooth off the time. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun p : ℝ × M => B p.1 i p.2) ((Ioo a b \ {t₀}) ×ˢ univ)
  /-- Its values are connections. -/
  isConnection : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (B t)
  /-- It solves the equation. -/
  flow : ∀ t ∈ Ioo a b \ {t₀},
    formVelocity B t = matForm (frameStar e (F t)) (starCurvature e (B t) + G t (B t))
  /-- Its velocity is bounded. -/
  exists_bound : ∃ V, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖formVelocity B t i x‖ ≤ V

/-- The components in the moving frame times the root of the ratio of its volume to that of
`f`. -/
def crossingMatrix (e f : OrientedFrame o) (F : ℝ → OrientedFrame o) (t : ℝ) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Cylinder.rootDensity f (F t) x • e.transition (F t) x

/-- The velocity in the moving frame, in the model of the frame `f`. -/
def crossingPath (e f : OrientedFrame o) (F : ℝ → OrientedFrame o) (B : ℝ → Form M) (t : ℝ) :
    Form M :=
  matForm (crossingMatrix e f F t) (formVelocity B t)

namespace IsMovingCrossing

variable {e : OrientedFrame o} {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
  {B : ℝ → Form M} {a b t₀ : ℝ} (hc : IsMovingCrossing e F G B a b t₀)

include hc

/-- **Near a time off the bad one** the solution agrees with a smooth path on the line, which
solves the equation on an interval around it. -/
theorem exists_model {t : ℝ} (ht : t ∈ Ioo a b \ {t₀}) :
    ∃ (B' : ℝ → Form M) (δ : ℝ), 0 < δ ∧ IsSmoothPath B' ∧ (∀ s, IsConnection (B' s)) ∧
      Icc (t - δ) (t + δ) ⊆ Ioo a b \ {t₀} ∧
      ∀ s ∈ Icc (t - δ) (t + δ), B' s = B s ∧ formVelocity B' s = formVelocity B s ∧
        formVelocity B' s = matForm (frameStar e (F s)) (starCurvature e (B' s) + G s (B' s)) := by
  have hS : IsOpen (Ioo a b \ {t₀}) := isOpen_Ioo.sdiff isClosed_singleton
  obtain ⟨B', hB', hB'c, heq⟩ := exists_smooth_model hS ht hc.contMDiffOn hc.isConnection
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hS.mem_nhds ht) (heq.and (eventually_formVelocity_iterate_eq heq 1)))
  have hI : Icc (t - ε / 2) (t + ε / 2) ⊆ Metric.ball t ε := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt (half_lt_self hε)
  refine ⟨B', ε / 2, half_pos hε, hB', hB'c, fun s hs => (hsub (hI hs)).1, fun s hs => ?_⟩
  obtain ⟨hsS, h0, h1⟩ := hsub (hI hs)
  rw [Function.iterate_one] at h1
  exact ⟨h0, h1, by rw [h1, h0]; exact hc.flow s hsS⟩

/-- Two times on one side have the segment between them in the punctured interval. -/
theorem uIcc_subset {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hst : 0 < (s - t₀) * (t - t₀)) : uIcc s t ⊆ Ioo a b \ {t₀} := fun x hx => by
  refine ⟨(ordConnected_Ioo.uIcc_subset hs ht) hx, fun h => ?_⟩
  rw [mem_singleton_iff] at h
  subst h
  rcases mem_uIcc.1 hx with h | h <;> nlinarith [h.1, h.2]

/-- The solution and its velocity are bounded. -/
theorem exists_bounds [CompactSpace M] : ∃ V R : ℝ, 0 ≤ V ∧ 0 ≤ R ∧
    ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖formVelocity B t i x‖ ≤ V ∧ ‖B t i x‖ ≤ R := by
  obtain ⟨V, hV⟩ := hc.exists_bound
  have hv : ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖formVelocity B t i x‖ ≤ |V| := fun t ht i x =>
    (hV t ht i x).trans (le_abs_self V)
  have hl : (a + t₀) / 2 ∈ Ioo a b \ {t₀} := ⟨⟨by linarith [hc.lt_left],
    by linarith [hc.lt_left, hc.lt_right]⟩, by simp; linarith [hc.lt_left]⟩
  have hr : (t₀ + b) / 2 ∈ Ioo a b \ {t₀} := ⟨⟨by linarith [hc.lt_left, hc.lt_right],
    by linarith [hc.lt_right]⟩, by simp; linarith [hc.lt_right]⟩
  choose Rl hRl using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((hc.isConnection _ hl) i).1.continuous.continuousOn
  choose Rr hRr using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((hc.isConnection _ hr) i).1.continuous.continuousOn
  have hab : 0 ≤ b - a := by linarith [hc.lt_left, hc.lt_right]
  refine ⟨|V|, ∑ i, (|Rl i| + |Rr i|) + |V| * (b - a), abs_nonneg V, by positivity,
    fun t ht i x => ⟨hv t ht i x, ?_⟩⟩
  obtain ⟨m, hm, hmt, hmR⟩ : ∃ m ∈ Ioo a b, 0 < (m - t₀) * (t - t₀) ∧
      ‖B m i x‖ ≤ |Rl i| + |Rr i| := by
    rcases lt_or_gt_of_ne (show t ≠ t₀ from ht.2) with h | h
    · exact ⟨_, hl.1, mul_pos_of_neg_of_neg (by linarith [hc.lt_left]) (sub_neg.2 h),
        ((hRl i x (mem_univ x)).trans (le_abs_self _)).trans
          (le_add_of_nonneg_right (abs_nonneg _))⟩
    · exact ⟨_, hr.1, mul_pos (by linarith [hc.lt_right]) (sub_pos.2 h),
        ((hRr i x (mem_univ x)).trans (le_abs_self _)).trans
          (le_add_of_nonneg_left (abs_nonneg _))⟩
  refine (norm_le_norm_add_norm_sub' (B t i x) (B m i x)).trans (add_le_add (hmR.trans
    (Finset.single_le_sum (f := fun i => |Rl i| + |Rr i|) (fun i _ => by positivity)
      (Finset.mem_univ i))) ?_)
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => B r i x)
    (fun r hr => ((hasDerivAt_iterate_on (e := e) (isOpen_Ioo.sdiff isClosed_singleton)
      hc.contMDiffOn hc.isConnection 0
      (hc.uIcc_subset hm ht.1 hmt hr)).2 [] i x).1.hasDerivWithinAt)
    (fun r hr => hv r (hc.uIcc_subset hm ht.1 hmt hr) i x) (convex_uIcc m t) left_mem_uIcc
    right_mem_uIcc).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg V))
  exact (abs_le.2 ⟨by linarith [ht.1.1, hm.2], by linarith [ht.1.2, hm.1]⟩ : |t - m| ≤ b - a)

end IsMovingCrossing

end FarTopology.InstantonClosed
