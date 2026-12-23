/-
Solutions near a rigid solution at nearby parameters have no kernel.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed

/-!
# The kernel near a rigid solution

Along a rigid solution of good data every bounded right hand side of the moving equation has one
bounded solution.  In a family of paths of frames at rest outside an interval this persists at
nearby parameters along connections near the solution in supremum, where the fields of a kernel
section are then a bounded solution of the homogeneous equation and so vanish.

## Main results

* `FarTopology.InstantonClosed.exists_movingPath_existsUnique`: unique solvability.
* `FarTopology.InstantonClosed.exists_radius_eventually_kernel_eq_zero`: no kernel nearby.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- An onto equation without bounded solutions of the homogeneous one is uniquely solvable. -/
theorem existsUnique_isWeakPath_of_bot_top {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
    {B : ℝ → H →L[ℝ] H} (hbot : pathSolutions i A B = ⊥) (htop : pathRightHandSides i A B = ⊤)
    (f : ℝ →ᵇ H) : ∃! v : ℝ →ᵇ H, IsWeakPath i A B f v := by
  obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 (Submodule.eq_top_iff'.1 htop f)
  refine ⟨v, hv, fun w hw => sub_eq_zero.1 ?_⟩
  have h : w - v ∈ pathSolutions i A B := by
    have h' := (weakGraph i A B).sub_mem (mem_weakGraph.2 hw) (mem_weakGraph.2 hv)
    rw [Prod.mk_sub_mk, sub_self] at h'
    exact h'
  rwa [hbot, Submodule.mem_bot] at h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {f : Form M → ℝ} {δ R : ℝ} {ρ : ℝ → P.Element}
  (hR : 0 ≤ R) (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsSmall P π)
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0) {d : OrientationData P π}
  {b c : IrreducibleCriticalClass P π} {u₀ : ℝ → Form M}

include hR hδ hM hπ hadd hρ hρ0

/-- **Along a rigid solution of good data every bounded right hand side has one bounded
solution.** -/
theorem exists_movingPath_existsUnique {F : ℝ → OrientedFrame o}
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    (hFe : ∀ t, R ≤ |t| → F t = e) (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hu₀ : u₀ ∈ rigidSolutions F (fun t => P.gradient (π + ρ t)) d b c)
    (hu₀c : ∀ t, IsConnection (u₀ t)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P F hF (fun t => π + ρ t)
        (fun _ => (0 : P.Element)) t (hu₀c t)) B ∧
      ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B g v := by
  obtain ⟨g, hg, hsol, hker⟩ := hu₀
  have hc := gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d c)
  obtain ⟨B, C, κ, μp, μm, -, hB, -, -, -, -, hbot, htop⟩ := exists_movingPath_solvable hF hR hFe
    hδ hM hπ hadd (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) (isBddSmooth_add_of_support π hρ hρ0)
    (fun j => isBddSmooth_const (0 : P.Element) j) (fun t ht => by simp [hρ0 t ht.le])
    (fun _ _ => rfl) ⟨mem_criticalSet_rep d b, isIrreducible_rep d b⟩
    ⟨hc, isIrreducible_gaugeTransform (isIrreducible_rep d c) hg⟩ hsol hker
    (hgood.nonneg _ (mem_criticalSet_rep d b) _ hc u₀ hsol)
  exact ⟨B, hB, existsUnique_isWeakPath_of_bot_top hbot htop⟩

variable {F : ℝ → ℝ → OrientedFrame o} {s₀ : ℝ}
  (hF : ∀ i j, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
  (hFe : ∀ s t, R ≤ |t| → F s t = e)
  (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t))
  (hu₀ : u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (π + ρ t)) d b c)

include hF hFe hgood hu₀

/-- **Solutions near a rigid solution of good data have no kernel at nearby parameters.** -/
theorem exists_radius_eventually_kernel_eq_zero :
    ∃ r > 0, ∀ᶠ s in 𝓝 s₀, ∀ g ∈ gaugeGroup M, ∀ u,
      IsPathSolution e (F s) (fun t => P.gradient (π + ρ t)) (d.rep b)
        (gaugeTransform e g (d.rep c)) u →
      (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) →
        ∀ v ∈ sections e,
          pathLinearization e (F s) (fun t => P.gradient (π + ρ t)) u v = 0 → v = 0 := by
  have hFs := isSmoothFamily_transition_family F hF
  obtain ⟨g₀, hg₀, hsol₀, -⟩ := id hu₀
  obtain ⟨B₀, hB₀, h₀⟩ := exists_movingPath_existsUnique hR hδ hM hπ hadd hρ hρ0 (hFs s₀)
    (hFe s₀) hgood hu₀ hsol₀.1
  obtain ⟨Ab, -, hAb⟩ := exists_bound_isEndPath
    ⟨hsol₀.1, hsol₀.2.1, hsol₀.2.2.2.1, hsol₀.2.2.2.2⟩ (mem_criticalSet_rep d b).1
    (isConnection_gaugeTransform e hg₀ (mem_criticalSet_rep d c).1)
  obtain ⟨N, hN⟩ := (isBddSmooth_add_of_support π hρ hρ0 0).exists_bound
  by_contra hne
  push Not at hne
  have hev : ∀ n : ℕ, ∃ s, dist s s₀ < 1 / (n + 1 : ℝ) ∧ ∃ g ∈ gaugeGroup M, ∃ u,
      IsPathSolution e (F s) (fun t => P.gradient (π + ρ t)) (d.rep b)
        (gaugeTransform e g (d.rep c)) u ∧
      (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ 1 / (n + 1 : ℝ)) ∧ ∃ v ∈ sections e,
        pathLinearization e (F s) (fun t => P.gradient (π + ρ t)) u v = 0 ∧ v ≠ 0 := fun n =>
    ((hne (1 / (n + 1 : ℝ)) (by positivity)).and_eventually
      (Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists.imp
        fun s hs => ⟨hs.2, hs.1⟩
  choose s hs g hg u hsol hn v hv hDv hv0 using hev
  have hη := isBddSmooth_add_of_support π hρ hρ0
  have hpath : ∀ n, ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P (F (s n)) (hFs (s n))
        (fun t => π + ρ t) (fun _ => (0 : P.Element)) t ((hsol n).1 t)) B := fun n => by
    obtain ⟨B, C, κ, -, hB, -⟩ := exists_movingPath P P (F (s n)) (hFs (s n)) (fun t => π + ρ t)
      (fun _ => (0 : P.Element)) hR (hFe (s n)) hη (fun j => isBddSmooth_const (0 : P.Element) j)
      (π := π) (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) (mem_criticalSet_rep d b).1
      (isConnection_gaugeTransform e (hg n) (mem_criticalSet_rep d c).1) (hsol n)
    exact ⟨B, hB⟩
  choose B hB using hpath
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hst : Tendsto s atTop (𝓝 s₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le) h0)
  have hl : ∀ r t, t ≤ -R → F r t = F r (-R) := fun r t ht => by
    rw [hFe r (-R) (by rw [abs_neg]; exact le_abs_self R),
      hFe r t (le_abs.2 (Or.inr (by linarith)))]
  have hr : ∀ r t, R ≤ t → F r t = F r R := fun r t ht => by
    rw [hFe r R (le_abs_self R), hFe r t (le_abs.2 (Or.inl ht))]
  have hBt : Tendsto B atTop (𝓝 B₀) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr₀, hnear⟩ := eventually_norm_movingPath_sub_le P P F hF hl hr (N := N + 0)
      (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
      (fun t => add_le_add (hN t) norm_zero.le) hsol₀.1 (fun t i x => (hAb t i x).1) hB₀
      (half_pos hε)
    filter_upwards [hst.eventually hnear, h0.eventually (Iic_mem_nhds hr₀)] with n hsn hnr
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hsn (u n) (hsol n).1 (fun t i x => (hn n t i x).trans hnr) (B n) (hB n))
      (half_lt_self hε)
  obtain ⟨K, -, hsolve⟩ := exists_solutionOperators_frameFamily F hF (R := R)
    (fun r t ht => by rw [hFe r t (ht.trans (le_abs_self t)), hFe s₀ R (le_abs_self R)])
    (fun r t ht => by
      rw [hFe r t (le_abs.2 (Or.inr (by linarith))),
        hFe s₀ (-R) (by rw [abs_neg]; exact le_abs_self R)])
    hst h₀ hBt
  obtain ⟨n, G, -, hiff⟩ := hsolve.exists
  set vs : smoothPaths M := ⟨v n, ⟨⟨(hv n).1, (hv n).2.1⟩, (hv n).2.2.1⟩⟩
  obtain ⟨x, hx, hweak, -⟩ := (isMovingOperator_pathLinearization P P (F (s n)) (hFs (s n))
    (fun t => π + ρ t) (fun _ => (0 : P.Element))
    (G := fun t => P.gradient (π + ρ t)) (fun t X _ => gradient_eq_twoGradient (π + ρ t) X)
    (hsol n).1).exists_isStrongPath_of_sections (hFs (s n)) hR (hl (s n)) (hr (s n)) (hB n) (u := vs) (hv n)
      (hDv n)
  have hx0 : x = 0 := ((hiff 0 x).1 hweak).trans (map_zero G)
  exact hv0 n (congrArg Subtype.val ((injective_pathPairFields (e := e) (F := F (s n)))
    (a₁ := vs) (a₂ := 0) (funext fun t => Completion.coe_injective _
      ((hx t).symm.trans (by simp [hx0, Completion.coe_zero])))))

end FarTopology.InstantonClosed

end
