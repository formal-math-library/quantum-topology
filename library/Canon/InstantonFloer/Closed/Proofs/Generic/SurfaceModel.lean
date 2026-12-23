/-
The point of the regularity model at a solution of a contraction with surfaces.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingGradientMaps
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityNear
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityZero
import Canon.InstantonFloer.Closed.Proofs.Generic.SurfaceModelData
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint

/-!
# The model at a solution of a contraction with surfaces

The gradients of contractions with surfaces are given by time maps of the parameter and the
sequence, rest outside an interval and are, with the curvature, orthogonal to the gauge orbits.
So below the rate at which the velocity of a solution decays the solution is read by a zero of the
moving model at its early end.

## Main results

* `FarTopology.InstantonClosed.isGaugeOrthogonal_twoGradient`: the orthogonality.
* `FarTopology.InstantonClosed.exists_surfacePoint`: the zero which reads a solution.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The curvature and the gradients of two perturbations in two frames are orthogonal to the gauge
orbit. -/
theorem isGaugeOrthogonal_twoGradient (P : PerturbationFamily e) (P' : PerturbationFamily e')
    (η : P.Element) (η' : P'.Element) {B : Form M} (hB : IsConnection B) :
    IsGaugeOrthogonal e B (starCurvature e B + (P.gradient η B +
      matForm (cofactorField e' e) (P'.gradient η' (matForm (e.transition e') B)))) := by
  have hB' := isConnection_matForm e e' hB
  have h' := (isGaugeOrthogonal_gradient P' η' hB').matForm_cofactor e' e
  rw [matForm_transition_symm] at h'
  have h1 := (isGaugeOrthogonal_gradient P η hB).add_smul hB h'
    (fun a => (P.isConnection_gradient η hB a).1.continuous)
    (fun a => (isConnection_matForm_cofactor e' e
      (P'.isConnection_gradient η' hB') a).1.continuous) 1
  rw [one_smul] at h1
  have h2 := (isGaugeOrthogonal_starCurvature P hB).add_smul hB h1
    (fun a => (isConnection_starCurvature hB a).1.continuous)
    (fun a => (isConnection_twoGradient P P' η η' hB a).1.continuous) 1
  rwa [one_smul] at h2

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ} {ρ₀ : ℝ → ℝ → P.Element}
  {F : ℝ → OrientedFrame o}

-- the fields on the completions unfold slowly
set_option maxHeartbeats 400000 in
/-- **A solution of a contraction with surfaces is a zero of the model at its early end**, for the
small positive weights. -/
theorem exists_surfacePoint (hT : 1 ≤ T) (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2)
    (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1) (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {r : ℝ} {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M}
    {A : ℝ → Form M} (hA : IsPathSolution e F (surfaceGradient H K T c₀ (r, a)) α β A)
    (hα : α ∈ criticalSet P π) (hβ : IsConnection β) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ →
      ∃ (m : MovingVelocityModel e F hF (surfaceGradient H K T c₀)
          (isConnection_surfaceGradient H K hT hρ₀ hc₀ hout).1 hα.1 ε (T + 1))
        (hC : IsEndPath e α β (densityComponents e F A)) (w : _),
        m.Reads (densityComponents e F A) hC.1 w ∧ m.map ((r, a), w) = 0 := by
  obtain ⟨hl, hr⟩ := constant_rays (by linarith : (0 : ℝ) ≤ T + 1) hFe
  have hFl : ∀ t, t ≤ -(T + 1) → F t = e := fun t ht =>
    hFe t (le_abs.2 (.inr (by linarith)))
  have hC : IsEndPath e α β (densityComponents e F A) :=
    IsEndPath.densityComponents hF hFe ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2⟩ hα.1 hβ
  obtain ⟨δ, hδ, hdec⟩ := exists_weighted_jetNorm_velocity_le hC
  obtain ⟨Q, -, hQ⟩ := exists_mul_norm_embed_le e
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  obtain ⟨hGc, hG⟩ := isConnection_surfaceGradient H K hT hρ₀ hc₀ hout
  obtain ⟨m⟩ := exists_movingVelocityModel (R := T + 1) (G := surfaceGradient H K T c₀) hF hl hr
    hGc (fun q s t hs ht => (hG q s (lt_abs.2 (.inr (by linarith)))).trans
      (hG q t (lt_abs.2 (.inr (by linarith)))).symm)
    (fun q s t hs ht => (hG q s (lt_abs.2 (.inl hs))).trans (hG q t (lt_abs.2 (.inl ht))).symm)
    (hasGradientMaps_surfaceGradient H K hT hρ₀ hc₀ hout) hα.1 hε0
  obtain ⟨U, -, hU⟩ := hdec ε hε0.le hεδ
  obtain ⟨w, hw⟩ := m.exists_reads_of_bounds hC hα.1 hβ hl hr
    fun j hj t => hQ _ (Real.exp_pos _).le fun i => hU j hj t i
  obtain ⟨c, c', -, -, -, -, hGe⟩ := exists_surfaceElements H K hT hρ₀ hc₀ hout
  have horth : ∀ t B, IsConnection B →
      IsGaugeOrthogonal e B (starCurvature e B + surfaceGradient H K T c₀ (r, a) t B) :=
    fun t B hB => hGe (r, a) t B hB ▸ isGaugeOrthogonal_twoGradient P P' _ _ hB
  have hzero := MovingVelocityModel.Reads.map_eq_zero (P := P) (π := π) (m := m) (q := (r, a))
    (A := A) hFl hr (fun t ht => hG _ t (lt_abs.2 (.inr (by linarith)))) horth hA hα hβ
    (by rw [sub_self]; exact (covariant_zero e α).2.2) hC hw
  exact ⟨m, hC, w, hw, hzero⟩

end FarTopology.InstantonClosed

end
