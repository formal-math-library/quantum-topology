/-
Outer limits of solutions along converging paths of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientPathFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Continuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FieldPathContinuations
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WindowBubbleLimit

/-!
# Outer limits along converging paths of frames

Solutions for a path of perturbations at rest outside an interval, along paths of frames at
converging parameters and of bounded drop, have a subsequence converging outside an interval to a
solution at the limit parameter, with bounded velocity on windows if it loses less than one.

* `FarTopology.InstantonClosed.hasUniformJetBounds_frames`: the jet bounds.
* `FarTopology.InstantonClosed.exists_outerLimit_of_frames`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {R s₀ : ℝ} {F : ℝ → ℝ → OrientedFrame o}
  {ρ : ℝ → P.Element}

/-- **Solutions along converging paths of frames have uniform jet bounds.** -/
theorem hasUniformJetBounds_frames (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 s₀)) :
    HasUniformJetBounds e fun n => componentsField e (F (r n)) fun t => P.gradient (π + ρ t) := by
  obtain ⟨N, hN⟩ := exists_isMovingGradient_coefficient π hρ hρ0 P
  exact hasUniformJetBounds_componentsField hF hr.isCompact_insert_range hR
    (fun s _ => Cylinder.frame_eq_clamp_of_rest hR
      (fun t ht => by rw [hFe s t (le_abs.2 (Or.inr (by linarith))),
        hFe s (-R) (by rw [abs_neg]; exact le_abs_self R)])
      fun t ht => by rw [hFe s t (le_abs.2 (Or.inl ht)), hFe s R (le_abs_self R)]) P P N
    (fun n => mem_insert_of_mem _ (mem_range_self n)) fun _ => hN

/-- **Solutions of bounded drop at converging parameters converge outside an interval**, along a
subsequence, to a solution at the limit parameter between critical points. -/
theorem exists_outerLimit_of_frames (hπ : IsAdmissible P π) (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
    (hB : ∀ n, IsPathSolution e (F (r n)) (fun t => P.gradient (π + ρ t)) (α n) (β n) (B n))
    (hr : Tendsto r atTop (𝓝 s₀)) (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n))
    (hE : ∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) :
    ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M)
      (hw : IsPathSolution e (F s₀) (fun t => P.gradient (π + ρ t)) p q w) (R' L : ℝ),
      StrictMono χ ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
      IsOuterLimit P π P π (fun n => B (χ n)) (fun n => (hB (χ n)).1) w hw.1 R' L ∧
      (L < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
        ‖formVelocity (fixedComponents e (F (r (χ n))) (B (χ n))) t i x‖ ≤ V) := by
  obtain ⟨L, hL0, hL⟩ := exists_isBoundedGradient_coefficient π hρ hρ0
  obtain ⟨N, hN⟩ := exists_isElementPath_coefficient π hρ hρ0
  have hG : IsGradientFamily P π R fun (_ : ℝ) t => P.gradient (π + ρ t) :=
    isGradientFamily_coefficient π hρ hρ0
  have hfr : ∀ s t, (t < -R ∨ R < t) → F s t = e := fun s t ht => hFe s t <| by
    rcases ht with h | h
    exacts [le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inl h.le)]
  have hdata : ∀ t A, IsConnection A → P.gradient (π + ρ t) A = P.gradient (π + ρ t) A +
      matForm (cofactorField e e) (P.gradient 0 (matForm (e.transition e) A)) := fun t A _ => by
    rw [show P.gradient 0 (matForm (e.transition e) A) = 0 from gradient_zero_element _ _]
    funext i x
    simp [matForm]
  refine exists_windowLimit (G := fun (_ : ℝ) t => P.gradient (π + ρ t)) (q := fun _ => 0) hF hr
    (fun _ => hL) hR hFe hG.outside hG (hasJetBounds P π) (exists_gap_of_isGeneric P π hπ.2)
    tendsto_const_nhds ?_ hL0 (hasUniformJetBounds_frames hR hF hFe hρ hρ0 hr) (fun φ hφ => ?_)
    hB hα hβ hE
  · exact isFlowField_componentsField (P' := P) (isSmoothFramePath_member hF s₀)
      (hFe s₀ R (le_abs_self R)) (contDiff_const.add hρ) contDiff_const hdata
  · refine hasContinuationsAlong_frameFamily (P' := P) (c := -R) (d := R) (e₁ := e) (N := N) hF
      (hr.comp hφ.tendsto_atTop).isCompact_insert_range
      (fun s _ t ht => hfr s t (Or.inl ht)) (fun s _ t ht => hfr s t (Or.inr ht))
      (fun n => mem_insert_of_mem _ (mem_range_self n)) (hr.comp hφ.tendsto_atTop)
      (contDiff_const.add hρ) contDiff_const hdata
      (ηs := fun _ t => π + ρ t) (ηs' := fun _ _ => 0) (fun _ => hdata) (fun _ t => ?_)
      (fun _ s t => ?_) (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds
    · rw [norm_zero, add_zero]
      exact hN.bound t
    · rw [sub_zero, norm_zero, add_zero]
      exact hN.lipschitz s t

end FarTopology.InstantonClosed

end
