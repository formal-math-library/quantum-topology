/-
Decay of sequences of solutions along a regular contraction at fixed frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionEndsDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine

/-!
# Decay along a regular contraction at fixed frames

Let moving trajectories have value at least one and solutions along a regular contraction at fixed
frames at least minus one.  An exceptional solution has value minus one and a point of a
parametrised moduli space value at most zero.  So sequences of exceptional solutions decay about
one centre along subsequences, and sequences of points about at most two.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_decay_segment`: the points of a moduli space.
* `FarTopology.InstantonClosed.exists_subseq_decay_exceptional_segment`: exceptional solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

include hF in
omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The constant family of paths of frames is smooth. -/
private theorem contMDiff_transition_const (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.2) p.2 i j := by
  have hq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
    ContMDiff.prodMk (f := fun p : (ℝ × ℝ) × M => p.1.2) (g := Prod.snd)
      (contDiff_snd.comp_contMDiff contMDiff_fst) contMDiff_snd
  have hc := (hF i j).comp hq
  simp only [Function.comp_def] at hc
  exact hc

include hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg hrest hleast

/-- **Points of a moduli space of a regular contraction decay along subsequences** about at most
two centres: the decay of `ContractionEnds`. -/
theorem exists_subseq_decay_segment (u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))) :=
  exists_subseq_decay_parametrisedModuli H K (contMDiff_transition_const hF) hT
    (fun _ t ht => hFe t ht) hρ hc hρout hπ hinv hone hleast
    (fun _ hr _ hg _ hA hline => pathValue_nonpos_of_line hF hT hρ hc hρout hFe hA hδ hM hπ.1
      hadd ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hreg hrest hr hline) u

/-- **Exceptional solutions of a regular contraction decay along subsequences** about one
centre. -/
theorem exists_subseq_decay_exceptional_segment {p : ℕ → ℝ × (ℝ → Form M)}
    (hp : ∀ n, p n ∈ exceptionalSolutions H K T c (fun _ => F) d a z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (p (φ n)).2 t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := by
  refine exists_subseq_decay_exceptional H K (contMDiff_transition_const hF) hT
    (fun _ t ht => hFe t ht) hρ hc hρout hπ hinv hone hleast (fun q hq g hg hA => ?_) hp
  obtain ⟨hr, _, -, -, hker⟩ := hq
  exact ((mem_Ioo_and_pathValue_eq_neg_one hF hT hρ hc hρout hFe hA hδ hM hπ.1 hadd
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hreg hrest hr hker).2).le

end FarTopology.InstantonClosed

end
