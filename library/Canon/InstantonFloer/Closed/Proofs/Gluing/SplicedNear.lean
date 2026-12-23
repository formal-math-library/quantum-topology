/-
Paths near two pieces in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingCurveTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# Paths near two pieces

Operators of paths are glued from those of two pieces where the paths come near each piece on its
side, up to any distance past the middle, in every order of the scale.  Spliced paths with a
common end do so, as both pieces approach that end exponentially in every order.

## Main definitions

* `FarTopology.InstantonClosed.IsNearPieces`: paths near two pieces.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_preglue_sub_le`: splicing in a normed space.
* `FarTopology.InstantonClosed.isNearPieces_preglue`: spliced paths.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **Splicing in a normed space.**  Two curves with a common limit, spliced at a large half
length, stay near each of them up to a bounded distance past the middle. -/
theorem eventually_norm_preglue_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : V} {A B : ℝ → V} (hA : Tendsto A atTop (𝓝 β)) (hB : Tendsto B atBot (𝓝 β)) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (∀ t ≤ ρ, ‖preglue β A B T t - A (t + T)‖ ≤ ε) ∧
      ∀ t, -ρ ≤ t → ‖preglue β A B T t - B (t - T)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hA.eventually (Metric.closedBall_mem_nhds β (half_pos hε)))
  obtain ⟨N', hN'⟩ := eventually_atBot.1
    (hB.eventually (Metric.closedBall_mem_nhds β (half_pos hε)))
  simp only [dist_eq_norm] at hN hN'
  filter_upwards [eventually_ge_atTop (max N (-N') + |ρ| + 1)] with T hT
  have hmid : ∀ t, t ∈ Icc (-|ρ| - 1) (|ρ| + 1) →
      ‖(A (t + T) - β) - (B (t - T) - β)‖ ≤ ε := fun t ht => by
    refine (norm_sub_le _ _).trans ((add_le_add (hN _ ?_) (hN' _ ?_)).trans_eq (add_halves ε))
    · linarith [ht.1, le_max_left N (-N')]
    · linarith [ht.2, le_max_right N (-N')]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [show preglue β A B T t - A (t + T) =
      -((1 - spliceCutOff t) • ((A (t + T) - β) - (B (t - T) - β))) by
        simp only [preglue]; module, norm_neg, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt t (-1) with h | h
    · simp [spliceCutOff_of_le h, hε.le]
    · exact (mul_le_mul (abs_le.2 ⟨by linarith [(spliceCutOff_mem t).2],
        by linarith [(spliceCutOff_mem t).1]⟩) (hmid t ⟨by linarith [abs_nonneg ρ],
          by linarith [le_abs_self ρ]⟩) (norm_nonneg _) one_pos.le).trans_eq (one_mul ε)
  · rw [show preglue β A B T t - B (t - T) =
      spliceCutOff t • ((A (t + T) - β) - (B (t - T) - β)) by
        simp only [preglue]; module, norm_smul, Real.norm_eq_abs]
    rcases le_or_gt 1 t with h | h
    · simp [spliceCutOff_of_ge h, hε.le]
    · exact (mul_le_mul (abs_le.2 ⟨by linarith [(spliceCutOff_mem t).1],
        (spliceCutOff_mem t).2⟩) (hmid t ⟨by linarith [le_abs_self ρ],
          by linarith [abs_nonneg ρ]⟩) (norm_nonneg _) one_pos.le).trans_eq (one_mul ε)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The paths `p x` come near `A` moved to the times `a x` and near `B` moved to the times `b x`,
each up to any distance past their middle and in every order. -/
def IsNearPieces (e : OrientedFrame o) {X : Type*} (l : Filter X) (a b : X → ℝ)
    (A B : ℝ → Form M) (p : X → ℝ → Form M) : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ x in l,
    (∀ t, t ≤ (a x + b x) / 2 + ρ → ∀ (hp : IsConnection (p x t))
        (hA : IsConnection (A (t - a x))),
      ‖(trivialScale e).embed n (formField e (p x t) hp) -
        (trivialScale e).embed n (formField e (A (t - a x)) hA)‖ ≤ ε) ∧
    ∀ t, (a x + b x) / 2 - ρ ≤ t → ∀ (hp : IsConnection (p x t))
        (hB : IsConnection (B (t - b x))),
      ‖(trivialScale e).embed n (formField e (p x t) hp) -
        (trivialScale e).embed n (formField e (B (t - b x)) hB)‖ ≤ ε

variable {e : OrientedFrame o} {α β γ : Form M} {A B : ℝ → Form M}

/-- **Spliced paths are near their pieces**, at any centre `c T` of the splicing. -/
theorem isNearPieces_preglue (hA : IsEndPath e α β A) (hB : IsEndPath e β γ B)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ) (c : ℝ) :
    IsNearPieces e atTop (fun T => -T - c * T) (fun T => T - c * T) A B
      fun T t => preglue β A B T (t + c * T) := by
  intro n ρ ε hε
  obtain ⟨C, δ, hδ, -, hlate, -⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hA hα hβ n
  obtain ⟨C', δ', hδ', hearly, -, -⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hB hβ hγ n
  simp only [connectionEmbed_trivial] at hlate hearly
  have hA' : Tendsto (fun t => (trivialScale e).embed n (formField e (A t) (hA.1 t))) atTop
      (𝓝 ((trivialScale e).embed n (formField e β hβ))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono hlate) <| by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have hB' : Tendsto (fun t => (trivialScale e).embed n (formField e (B t) (hB.1 t))) atBot
      (𝓝 ((trivialScale e).embed n (formField e β hβ))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_le_atBot 0).mono hearly) <| by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ')).const_mul C'
  filter_upwards [eventually_norm_preglue_sub_le hA' hB' ρ hε] with T hT
  have hmid : (-T - c * T + (T - c * T)) / 2 = -(c * T) := by ring
  have hemb : ∀ s (hp : IsConnection (preglue β A B T s)),
      (trivialScale e).embed n (formField e (preglue β A B T s) hp) =
        preglue ((trivialScale e).embed n (formField e β hβ))
          (fun r => (trivialScale e).embed n (formField e (A r) (hA.1 r)))
          (fun r => (trivialScale e).embed n (formField e (B r) (hB.1 r))) T s := fun s hp => by
    simpa only [connectionEmbed_trivial] using
      connectionEmbed_preglue (hA₀ := isConnection_trivial) (n := n) hβ hA.1 hB.1 hp
  refine ⟨fun t ht hp hc => ?_, fun t ht hp hc => ?_⟩
  · simpa only [hemb, show t + c * T + T = t - (-T - c * T) by ring] using
      hT.1 (t + c * T) (by linarith)
  · simpa only [hemb, show t + c * T - T = t - (T - c * T) by ring] using
      hT.2 (t + c * T) (by linarith)

end FarTopology.InstantonClosed

end
