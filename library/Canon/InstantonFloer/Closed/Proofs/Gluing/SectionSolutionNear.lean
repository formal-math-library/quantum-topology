/-
A small section solving the equation near a path gives a solution uniformly near the path.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathNonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear

/-!
# A solution near a path from a small section

Let a bounded path of connections with its ends have a decaying section which solves the equation
near it, with time component at most `ε` in the weighted supremum with its derivatives along the
fixed frame and with form at most `ε`.  Then the transform of the sum to the temporal gauge is a
solution to the transform of the end which differs from the path by at most a multiple of `ε`,
with a constant depending only on the weight and the bounds of the path and of the frames.

* `FarTopology.InstantonClosed.exists_isPathSolution_near_of_section`: the solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A small section that solves the equation near a path gives a solution near the path**, in
a path of frames which is the fixed frame outside a compact interval. -/
theorem exists_isPathSolution_near_of_section (e : OrientedFrame o) {δ : ℝ} (hδ : 0 < δ)
    (L Λ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (R : ℝ),
      (∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × M => e.transition (F p.1) p.2 a b) →
      (∀ t, R ≤ |t| → F t = e) → (∀ t a b x, |e.transition (F t) x a b| ≤ Λ) →
      (∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
        G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x) →
      ∀ α β : Form M, IsConnection α → IsConnection β → ∀ A : ℝ → Form M,
      (∀ t, IsConnection (A t)) → IsSmoothPath A →
      IsExpSmall e (Iic 0) (fun t => (0, A t - α)) →
      IsExpSmall e (Ici 0) (fun t => (0, A t - β)) → (∀ t i x, ‖A t i x‖ ≤ L) →
      ∀ v ∈ sections e, (∀ t a x, deriv (fun s => A s a x) t - pathField e F G t (A t) a x +
        (pathLinearization e F G A v t).2 a x - (pathRemainder e F G t (A t) (v t)).2 a x = 0) →
      ∀ ε ≤ 1, (∀ t x, ‖(v t).1 x‖ ≤ ε * Real.exp (-δ * |t|)) →
      (∀ t i x, ‖e.deriv i (v t).1 x‖ ≤ ε * Real.exp (-δ * |t|)) →
      (∀ t i x, ‖(v t).2 i x‖ ≤ ε) →
      ∃ g ∈ gaugeGroup M, ∃ B, IsPathSolution e F G α (gaugeTransform e g β) B ∧
        ∀ t i x, ‖B t i x - A t i x‖ ≤ C * ε := by
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  refine ⟨C * (2 + |L|) + 1, by positivity, fun F G R hF hFe hΛ hG α β hα hβ A hA hAs hAα hAβ
    hAL v hv heq ε hε hv1 hv1d hv2 => ?_⟩
  obtain ⟨u, g, hu, hug, hg, hud, h1, hsol⟩ := exists_isPathSolution_of_section hF
    (fun t ht => hFe t ((le_neg_of_le_neg ht).trans (neg_le_abs t)))
    (fun t ht => hFe t (ht.trans (le_abs_self t))) hG hα hβ hA hAs hAα hAβ hv heq
  refine ⟨g, hg, _, hsol, fun t i x => ?_⟩
  have hs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hre : ∀ t x, ((v t).1 x).re = 0 := fun t x => (hv.2.2.1 t x).1
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hs hv.2.1).1 hv.2.2.2
  have hd : ∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0) :=
    tendsto_deriv_of_temporalGauge hs hre hδ' (fun n => (hvb n).1) hud h1
  have hmove := hnear (fun t => (v t).1) u ε hs hu hre hug hud h1 hd hv1
    (fun a s y => hv1d s a y) (F t) (A t + (v t).2) t i x fun c => hΛ t i c x
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hv2 t i x)
  have hsum : ‖(A t + (v t).2) i x‖ ≤ |L| + 1 := (norm_add_le _ _).trans
    (add_le_add ((hAL t i x).trans (le_abs_self L)) ((hv2 t i x).trans hε))
  calc ‖gaugeTransform (F t) (u t) (A t + (v t).2) i x - A t i x‖
      ≤ ‖gaugeTransform (F t) (u t) (A t + (v t).2) i x - (A t + (v t).2) i x‖ +
          ‖(A t + (v t).2) i x - A t i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ε * (1 + (|L| + 1)) + ε := by
        refine add_le_add (hmove.trans ?_) ?_
        · gcongr
        · simpa using hv2 t i x
    _ = (C * (2 + |L|) + 1) * ε := by ring

end FarTopology.InstantonClosed

end
