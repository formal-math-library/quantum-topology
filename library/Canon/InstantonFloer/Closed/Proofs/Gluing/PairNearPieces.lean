/-
The glued trajectories of a pair come near the two trajectories in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointJets
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder

/-!
# Glued pairs near their pieces

The curvature and gradient term of the trajectories glued from a pair decays about the two
centres, so they are near the spliced paths with every derivative as soon as they are so in the
supremum.  Hence they come near the two trajectories at their centres in every order, and so do
they moved in time by any amounts.

## Main results

* `FarTopology.InstantonClosed.isNearPieces_gluedPair`: the trajectories near their pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α η γ : Form M} {L L' : ℝ → Form M}

/-- **Glued trajectories of a pair are near its pieces in every order**, at the centres `c T` and
`2 T + c T` after they are moved in time by `c T`. -/
theorem isNearPieces_gluedPair (hL : IsFlowLine P π α η L) (hL' : IsFlowLine P π η γ L')
    (hα : IsConnection α) (hη : η ∈ criticalSet P π) (hγ : IsConnection γ) {δ T₁ R : ℝ}
    (hδ : 0 < δ) {v : ℝ → PairPath M} {u : ℝ → ℝ → M → ℍ[ℝ]} {B : ℝ → ℝ → Form M}
    (hv : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
      ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|))
    (hB : ∀ T, T₁ ≤ T → (∃ β, IsFlowLine P π α β (B T)) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      ∀ t, B T t = gaugeTransform e (u T t) (preglue η L L' T (t - T) + (v T t).2))
    (hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x,
      ‖B T t i x - preglue η L L' T (t - T) i x‖ ≤ ε) (c : ℝ → ℝ) :
    IsNearPieces e atTop (fun T => c T) (fun T => 2 * T + c T) L L'
      fun T t => B T (t - c T) := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hA := (isFlowLine_constantData_iff hf hc _ _ L).2 hL
  obtain ⟨C, δ₁, L₀, hC, hδ₁, hsz, hmv⟩ :=
    exists_norm_moverForm_rightPreglue_le H hα hη hγ hA hL'
  obtain ⟨K, -, hcor⟩ := exists_norm_moverForm_corrected_le H C L₀ |R|
    (δ := min δ₁ δ) (le_min hδ₁.le hδ.le)
  have hmono : ∀ {k : ℝ}, min δ₁ δ ≤ k → ∀ r : ℝ,
      Real.exp (-k * |r|) ≤ Real.exp (-min δ₁ δ * |r|) := fun hk r =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg r))
  have h := (isNearPieces_of_moverForm (Z := B) (σ := -1) (L₀ := L₀ + 1) (C := K)
    (δ := min δ₁ δ) H hα hη.1 hγ (isEndPath_of_isFlowLine hL) (isEndPath_of_isFlowLine hL')
    (lt_min hδ₁ hδ) ?_ ?_ ?_
    (fun ε hε => (hnear ε hε).mono fun T hT t i x => by
      rw [neg_one_mul, ← sub_eq_add_neg]; exact hT t i x)).2.comp_sub tendsto_id c
  · convert h using 1 <;> funext T <;> simp; ring
  · filter_upwards [eventually_ge_atTop T₁] with T hT
    exact (hB T hT).1.imp fun β => (isFlowLine_constantData_iff hf hc α β _).2
  · filter_upwards [hnear 1 one_pos] with T hT t i x
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hsz T t i x) (hT t i x))
  · filter_upwards [eventually_ge_atTop (max T₁ 3)] with T hT t i x
    have hT₁ := (le_max_left _ _).trans hT
    rw [(hB T hT₁).2.2 t]
    rw [show gaugeTransform e (u T t) (preglue η L L' T (t - T) + (v T t).2) =
        gaugeTransform (H.frame t) (u T t) (preglue η L L' T (t - T) + (v T t).2) by rw [hf t]]
    refine hcor (2 * -1 * T) _ (fun s => (v T s).2) (u T)
      (fun s => isConnection_preglue hη.1 hL.1 hL'.1 T _)
      (fun s => (isSmoothPair_of_mem_sections (hv T hT₁).1 s).2.2)
      (hB T hT₁).2.1 (hsz T) (fun s j y => ?_) (fun s j y => ?_) t i x
    · refine (hmv T ((le_max_right _ _).trans hT) s j y).trans (mul_le_mul_of_nonneg_left
        ((add_le_add (hmono (min_le_left _ _) _) (hmono (min_le_left _ _) _)).trans_eq ?_) hC)
      ring_nf
    · obtain ⟨h1, h2⟩ := (hv T hT₁).2 s j y
      have hle : ∀ {z : ℝ}, z ≤ R * Real.exp (-δ * |s|) →
          z ≤ |R| * Real.exp (-min δ₁ δ * |s|) := fun hz => hz.trans
        (mul_le_mul (le_abs_self R) (hmono (min_le_right _ _) _) (Real.exp_pos _).le (abs_nonneg R))
      exact ⟨hle h1, fun k => hle (h2 k)⟩

end FarTopology.InstantonClosed

end
