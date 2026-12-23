/-
Paths near a rigid solution have framings without unknowns at nearby parameters.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermNear
import Canon.InstantonFloer.Closed.Proofs.Generic.IrreducibleOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPathSpeed

/-!
# Framings near a rigid solution

In a family of paths of frames at rest outside an interval let every bounded right hand side of the
equation along a path with ends at one member have one bounded solution.  Along paths with ends
near it in supremum at nearby members the terms are uniformly near, so this persists, and between
non-degenerate ends the operators have framings without unknowns and equations.  Rigid solutions
of good data are such paths.

## Main results

* `FarTopology.InstantonClosed.exists_radius_eventually_isPathFraming`: near a solvable path.
* `FarTopology.InstantonClosed.exists_radius_eventually_isPathFraming_rigid`: near a rigid
  solution.
-/

open Set Filter Module Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {R : ℝ} {F : ℝ → ℝ → OrientedFrame o}
  (hR : 0 ≤ R)
  (hF : ∀ i j, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
  (hFe : ∀ s t, R ≤ |t| → F s t = e)
  (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)

include hR hF hFe hnd

/-- **Near a path with uniquely solvable equation** at nearby parameters every path with the same
early end and a critical late end has a framing without unknowns and equations. -/
theorem exists_radius_eventually_isPathFraming {P' : PerturbationFamily e'} {η : ℝ → P.Element}
    {η' : ℝ → P'.Element} (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, R < |t| → η t = π) (hπ' : ∀ t, R < |t| → η' t = 0) {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β : Form M} (hα : α ∈ criticalSet P π) (hαi : IsIrreducible e α) (hβ : IsConnection β)
    (hβi : IsIrreducible e β) {A₀ : ℝ → Form M} (hA₀ : IsEndPath e α β A₀) {s₀ : ℝ}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (F s₀)
      (isSmoothFamily_transition_family F hF s₀) η η' t (hA₀.1 t)) B₀)
    (h₀ : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e (F s₀)) B₀ f v) :
    ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e α q A →
      (∀ t i y, ‖A t i y - A₀ t i y‖ ≤ ε) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧
          IsPathFraming e (fun t => pathOperatorAt e (F s) G t (A t)) c := by
  have hl : ∀ s t, t ≤ -R → F s t = F s (-R) := fun s t ht => by
    rw [hFe s (-R) (by rw [abs_neg]; exact le_abs_self R),
      hFe s t (le_abs.2 (Or.inr (by linarith)))]
  have hr : ∀ s t, R ≤ t → F s t = F s R := fun s t ht => by
    rw [hFe s R (le_abs_self R), hFe s t (le_abs.2 (Or.inl ht))]
  obtain ⟨N, hN⟩ := (hη 0).exists_bound
  obtain ⟨N', hN'⟩ := (hη' 0).exists_bound
  obtain ⟨Ab, -, hAb⟩ := exists_bound_isEndPath hA₀ hα.1 hβ
  obtain ⟨r, hr₀, hirr⟩ := exists_radius_isIrreducible hβ hβi
  by_contra hne
  push Not at hne
  have hev : ∀ n : ℕ, ∃ s, dist s s₀ < 1 / (n + 1 : ℝ) ∧ ∃ q ∈ criticalSet P π, ∃ A,
      IsEndPath e α q A ∧
      (∀ t i y, ‖A t i y - A₀ t i y‖ ≤ min (1 / (n + 1 : ℝ)) (r / 12)) ∧
      ∀ c : Border (PairPath M) (PairPath M), c.m = 0 → c.n = 0 →
        ¬ IsPathFraming e (fun t => pathOperatorAt e (F s) G t (A t)) c := fun n =>
    ((hne _ (lt_min (by positivity) (by positivity))).and_eventually
      (Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists.imp
        fun s hs => ⟨hs.2, hs.1⟩
  choose s hs q hq A hA hn hbad using hev
  have hpath := fun n => exists_movingPath_of_ends P P' (F (s n))
    (isSmoothFamily_transition_family F hF (s n)) η η' hR (hFe (s n)) hη hη' hπ hπ' hα.1 (hq n).1
    (hA n).1 (hA n).2.1 (hA n).2.2.1 (hA n).2.2.2
  choose B C κ hκ hB hm hp htm htp using hpath
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hst : Tendsto s atTop (𝓝 s₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le) h0)
  have hBt : Tendsto B atTop (𝓝 B₀) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨ρ, hρ, hnear⟩ := eventually_norm_movingPath_sub_le P P' F hF hl hr
      (fun t => add_le_add (hN t) (hN' t)) hA₀.1 (fun t i x => (hAb t i x).1) hB₀ (half_pos hε)
    filter_upwards [hst.eventually hnear, h0.eventually (Iic_mem_nhds hρ)] with n hsn hnr
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hsn (A n) (hA n).1
      (fun t i x => ((hn n t i x).trans (min_le_left _ _)).trans hnr) (B n) (hB n))
      (half_lt_self hε)
  obtain ⟨K, -, hsolve⟩ := exists_solutionOperators_frameFamily F hF (R := R)
    (fun s t ht => by rw [hFe s t (ht.trans (le_abs_self t)), hFe s₀ R (le_abs_self R)])
    (fun s t ht => by
      rw [hFe s t (le_abs.2 (Or.inr (by linarith))),
        hFe s₀ (-R) (by rw [abs_neg]; exact le_abs_self R)])
    hst h₀ hBt
  obtain ⟨n, K', -, hiff⟩ := hsolve.exists
  have hqi : IsIrreducible e (q n) := hirr (q n) (hq n).1 <| by
    refine lt_of_le_of_lt (GaugeSpace.dist_point_le (hq n).1 hβ (by positivity) fun i x => ?_)
      (show 3 * (r / 4) < r by linarith)
    obtain ⟨t, h₁, h₂⟩ := ((eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop (hA n).2.2.2 (show 0 < r / 12 by positivity)).and
      (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hA₀.2.2.2 (show 0 < r / 12 by positivity))).exists
    have e1 := norm_sub_le_norm_sub_add_norm_sub (q n i x) (A n t i x) (β i x)
    have e2 := norm_sub_le_norm_sub_add_norm_sub (A n t i x) (A₀ t i x) (β i x)
    have e3 := (hn n t i x).trans (min_le_right _ _)
    linarith [h₁ i x, h₂ i x, norm_sub_rev (q n i x) (A n t i x)]
  have hD := isMovingOperator_pathLinearization P P' (F (s n))
    (isSmoothFamily_transition_family F hF (s n)) η η' hG (hA n).1
  rw [← pathOperator_pathOperatorAt_zero] at hD
  obtain ⟨c, hcm, hcn, hc⟩ := exists_level_zero_isPathFraming_of_unique
    (isSmoothFamily_transition_family F hF (s n)) hR
    (fun t ht => hFe (s n) t (le_abs.2 (Or.inr (by linarith))))
    (fun t ht => hFe (s n) t (le_abs.2 (Or.inl ht))) hα.1 (hq n).1
    (injective_hessianEnd_of_isNondegenerate hα.1 hαi (hnd α hα hαi))
    (injective_hessianEnd_of_isNondegenerate (hq n).1 hqi (hnd _ (hq n) hqi)) hD (hB n) (hκ n)
    (hm n) (hp n) fun f => ⟨K' f, (hiff f _).2 rfl, fun v hv => (hiff f v).1 hv⟩
  exact hbad n c hcm hcn hc

/-- **Near a rigid solution of good data** at nearby parameters paths with the same early end have
framings without unknowns and equations. -/
theorem exists_radius_eventually_isPathFraming_rigid
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ : ℝ} (hδ : IsShift P π δ)
    (hπ : IsSmall P π) {f : Form M → ℝ}
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0) {s₀ : ℝ}
    {d : OrientationData P π}
    (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t))
    {a b : IrreducibleCriticalClass P π} {u₀ : ℝ → Form M}
    (hu₀ : u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (π + ρ t)) d a b) :
    ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e (d.rep a) q A →
      (∀ t i y, ‖A t i y - u₀ t i y‖ ≤ ε) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e
          (fun t => pathOperatorAt e (F s) (fun r => P.gradient (π + ρ r)) t (A t)) c := by
  obtain ⟨g, hg, hsol, -⟩ := id hu₀
  obtain ⟨B₀, hB₀, h₀⟩ := exists_movingPath_existsUnique hR hδ hM hπ hadd hρ hρ0
    (isSmoothFamily_transition_family F hF s₀) (hFe s₀) hgood hu₀ hsol.1
  exact exists_radius_eventually_isPathFraming hR hF hFe hnd (η := fun t => π + ρ t)
    (η' := fun _ => (0 : P.Element)) (isBddSmooth_add_of_support π hρ hρ0)
    (fun j => isBddSmooth_const (0 : P.Element) j) (fun t ht => by simp [hρ0 t ht.le])
    (fun _ _ => rfl) (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) (rep_mem_criticalSet d a)
    (isIrreducible_rep d a) (isConnection_gaugeTransform e hg (rep_mem_criticalSet d b).1)
    (isIrreducible_gaugeTransform (isIrreducible_rep d b) hg)
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ hB₀ h₀

end FarTopology.InstantonClosed

end
