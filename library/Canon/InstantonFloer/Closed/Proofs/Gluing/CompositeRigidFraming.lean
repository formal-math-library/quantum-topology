/-
Rigid solutions of long composites have value zero and framings without unknowns.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeCount
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue

/-!
# Rigid solutions of long composites

Rigid solutions of composite data decaying away from the two interpolations converge, along
subsequences, to a solution of the first data followed by one of the reversed data.  As the values
of the two pieces are not negative, for large lengths neither is that of a rigid solution.  It is
not positive either, so it is zero, and the solution has a framing without unknowns and equations.

* `FarTopology.InstantonClosed.eventually_pathValue_nonneg_composite`: no negative value.
* `FarTopology.InstantonClosed.eventually_exists_isPathFraming_composite`: the framings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (d : OrientationData P π) {f f' : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
    0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
  (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
    0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
  {a z : IrreducibleCriticalClass P π}
  (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
    ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))

include hinv hnonneg hnonneg' hdec

/-- **Rigid solutions of long composites have no negative value**, where the values of the two
data are not negative. -/
theorem eventually_pathValue_nonneg_composite :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            0 ≤ pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) := by
  obtain ⟨δ, hδ, C, hC⟩ := hdec
  by_contra hbad
  obtain ⟨T, hT, hb⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hbad).and_eventually (hC.and (eventually_ge_atTop (1 : ℝ))))
  simp only [not_forall, not_le, exists_prop] at hb
  choose hb hd hT1 using hb
  choose F hl hr g hg u hu hker hneg using hb
  obtain ⟨φ, L, L', η, γ, -, hη, hγ, hL, hL', hlim, -⟩ :=
    exists_subseq_composite_of_decay H K (T := T) (F := fun n _ => F n) (c := fun _ => 0)
      (α := d.rep a) (β := fun n => gaugeTransform e (g n) (d.rep z)) (A := u) hT1 hT hl hr
      (fun _ => rfl) (isConnection_rep d a)
      (fun n => by rw [funext (contractionGradient_zero H K (c := 0) rfl)]; exact hu n) hδ
      fun n => hd n _ (hl n) (hr n) _ ⟨g n, hg n, hu n, hker n⟩
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x,
      ‖gaugeTransform e (g (φ n)) (d.rep z) i x - γ i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim i) ε hε]
      with n hn i x
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le
  have hz := isConnection_rep d z
  have hpt : GaugeSpace.point (e := e) γ hγ = GaugeSpace.point (d.rep z) hz :=
    eq_of_forall_dist_le fun ε hε => by
      obtain ⟨n, hn⟩ := (hnear ε hε).exists
      rw [← GaugeSpace.point_gaugeTransform hz (hg (φ n)), dist_comm]
      exact GaugeSpace.dist_point_le _ hγ hε.le hn
  obtain ⟨k, hk, rfl⟩ := exists_gauge_of_point_eq hz hγ hpt.symm
  obtain ⟨r, hr', heq⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨n, hn⟩ := (hnear r hr').exists
  have hv := hneg (φ n)
  rw [pathValue, heq _ (rep_mem_criticalSet d z) _ (hg _) _ hk hn, hinv _ (hg _) _ hz] at hv
  have hηc := right_mem_criticalSet_of_isFlowLine H hη hL
  have h₁ := hnonneg _ (rep_mem_criticalSet d a) _ hηc L hL
  have h₂ := hnonneg' _ hηc _ (gaugeTransform_mem_criticalSet P π hk (rep_mem_criticalSet d z))
    L' hL'
  rw [hinv _ hk _ hz] at h₂
  linarith

/-- **Rigid solutions of long composites have framings without unknowns and equations.** -/
theorem eventually_exists_isPathFraming_composite
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {δ : ℝ}
    (hδ : IsShift P π δ)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
            IsPathFraming e (fun t => pathOperatorAt e F (concatGradient H K T) t (u t)) bA := by
  filter_upwards [eventually_pathValue_nonneg_composite H K d hinv hnonneg hnonneg' hdec,
    eventually_ge_atTop (1 : ℝ)] with T hnn hT F hl hr u ⟨g, hg, hu, hker⟩
  obtain ⟨η, η', hG, hη, hη', hηπ, hη0⟩ := exists_twoGradient_composite H K hT
  exact exists_isPathFraming_of_twoGradient_value_nonneg
    (isSmoothFamily_compositeFrame H K hl hr hT) (a := T + 1) (by linarith)
    (fun t ht => compositeFrame_eq H K hl hr ht) hδ hM hπ hadd hG hη hη' hηπ hη0
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩ hu hker (hnn F hl hr g hg u hu hker)

end FarTopology.InstantonClosed

end
