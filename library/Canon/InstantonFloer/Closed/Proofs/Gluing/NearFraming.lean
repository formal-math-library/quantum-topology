/-
Moving equations with unique bounded solutions have framings without unknowns and equations.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.GradientTermPath
import Canon.InstantonFloer.Closed.Proofs.Cylinder.LinearReading
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SolutionPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay

/-!
# Framings near nondegenerate data

Where every bounded right hand side of a moving equation has one bounded solution and the Hessians
of the ends are injective, its operator is bijective on the sections of the orientations, so an
empty border frames it.  The equation at a connection with injective Hessian is uniquely solvable,
and stays so along paths near it in supremum.

## Main results

* `FarTopology.InstantonClosed.exists_level_zero_isPathFraming_of_unique`: the empty framing.
* `FarTopology.InstantonClosed.exists_radius_isPathFraming_constant`: paths near a nondegenerate
  point.
* `FarTopology.InstantonClosed.exists_radius_isPathFraming_rep`: paths near the end of a rigid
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
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The empty framing**: a moving equation between ends with injective Hessians with one bounded
solution for every bounded right hand side has a framing without unknowns and equations. -/
theorem exists_level_zero_isPathFraming_of_unique {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ} (ha : 0 ≤ a)
    (hFl : ∀ t, t ≤ -a → F t = e) (hFr : ∀ t, a ≤ t → F t = e) {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {L : ℝ → Pair M → Pair M}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0))
    (hK : IsZeroOrderPath isConnection_trivial K B) {C κ : ℝ} (hκ : 0 < κ)
    (hm : ∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t))
    (huniq : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B f v) :
    ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e L b := by
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by rw [hFl t ht, hFl _ le_rfl]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by rw [hFr t ht, hFr _ le_rfl]
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinjβ (endTerm_coe hβ)
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα hinjα (endTerm_coe hα)
  have hgp' := isEndGap_movingHessian e e isConnection_trivial (hFr a le_rfl) hgp
  have hgm' := isEndGap_movingHessian e e isConnection_trivial (hFl (-a) le_rfl) hgm
  rw [movedTerm_self (endTerm_coe hβ)] at hgp'
  rw [movedTerm_self (endTerm_coe hα)] at hgm'
  have hzero : IsWeakPath toCompletion (movingHessian e F) B 0
      ⇑(0 : ℝ →ᵇ Completion (PairFields e)) := fun φ t => by
    simpa using hasDerivAt_const (𝕜 := ℝ) t (0 : ℝ)
  refine exists_isPathFraming_of_rightHandSides_eq_top hF hl hr h₀ hK hκ hp hm hgp' hgm'
    (eq_top_iff.2 fun f _ => mem_pathRightHandSides.2 (huniq f).exists) fun u hu h => ?_
  have hsm : u ∈ smoothPaths M := ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩
  obtain ⟨x, hx, hweak, -⟩ := h₀.exists_isStrongPath_of_sections hF ha hl hr hK
    (u := ⟨u, hsm⟩) hu h
  have hx0 : x = 0 := (huniq 0).unique hweak hzero
  have := injective_pathPairFields (e := e) (F := F) (a₁ := (⟨u, hsm⟩ : smoothPaths M))
    (a₂ := 0) (funext fun t => Completion.coe_injective _ (by
      rw [← hx t, hx0]
      simp [Completion.coe_zero]))
  exact congrArg Subtype.val this

/-- **Near a connection with injective Hessian** every path with ends has a framing of the Hessians
along it without unknowns and equations. -/
theorem exists_radius_isPathFraming_constant {β : Form M} (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) :
    ∃ η > 0, ∀ p q A, IsConnection p → IsConnection q → IsEndPath e p q A →
      (∀ t i x, ‖A t i x - β i x‖ ≤ η) →
        ∃ b, b.m = 0 ∧ b.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) b := by
  set B₀ := endTerm P π hβ with hB₀
  obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  have hH : movingHessian e (fun _ => e) =
      fun _ : ℝ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) :=
    funext fun t => movingHessian_const e t
  obtain ⟨G, hG⟩ := hg.exists_end 0 (by simpa using hg.pos)
  rw [zero_smul, add_zero] at hG
  set B₀' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) :=
    BoundedContinuousFunction.const ℝ B₀
  have hG' : ∀ f v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e fun _ => e) B₀' f v ↔ v = G f := fun f v => by
    rw [hH]
    exact ⟨fun h => (hG.apply_eq h).symm, fun h => h ▸ hG.isWeak f⟩
  obtain ⟨L, hL0, hL⟩ := exists_norm_endTerm_sub_le P π
  have hd : 0 < 2 * (L * (‖G‖ + 1) + 1) := by positivity
  refine ⟨1 / (2 * (L * (‖G‖ + 1) + 1)), div_pos one_pos hd, fun p q A hpc hqc hA hnear => ?_⟩
  set η := 1 / (2 * (L * (‖G‖ + 1) + 1))
  have hη : 0 < η := div_pos one_pos hd
  have hLη : L * η * ‖G‖ ≤ 1 / 2 := by
    rw [show L * η * ‖G‖ = L * ‖G‖ / (2 * (L * (‖G‖ + 1) + 1)) by simp only [η]; ring,
      div_le_iff₀ hd]
    nlinarith
  have hsolve : ∀ {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      ‖B - B₀'‖ * ‖G‖ ≤ 1 / 2 → ∀ f : ℝ →ᵇ Completion (PairFields e),
        ∃! v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (movingHessian e fun _ => e) B f v := fun h f => by
    obtain ⟨G', -, hG''⟩ := exists_solutionOperator_of_near hG' h
    exact ⟨G' f, (hG'' f _).2 rfl, fun v hv => (hG'' f v).1 hv⟩
  -- the connections at which the equation stays uniquely solvable
  have hcons : ∀ {c : Form M} (hc : IsConnection c), (∀ i x, ‖c i x - β i x‖ ≤ η) →
      ‖endTerm P π hc - B₀‖ ≤ L * η := fun hc h => hL hβ hc η hη h
  have hinjc : ∀ {c : Form M} (hc : IsConnection c), (∀ i x, ‖c i x - β i x‖ ≤ η) →
      Function.Injective (hessianEnd P π hc) := fun {c} hc h =>
    (injective_iff_map_eq_zero _).2 fun u hu => by
      have hu0 := hsolve
        (B := BoundedContinuousFunction.const ℝ (endTerm P π hc))
        ((mul_le_mul_of_nonneg_right ((BoundedContinuousFunction.norm_le
          (by positivity)).2 fun _ => hcons hc h) (norm_nonneg G)).trans hLη) 0
      have h1 := hu0.unique
        (y₁ := BoundedContinuousFunction.const ℝ (u : Completion (PairFields e)))
        (y₂ := 0) (fun φ t => ?_) (fun φ t => by simpa using hasDerivAt_const (𝕜 := ℝ) t (0 : ℝ))
      · exact Completion.coe_injective _ (DFunLike.congr_fun h1 0)
      · refine (hasDerivAt_const t (⟪(u : Completion (PairFields e)), toCompletion φ⟫ : ℝ))
          |>.congr_deriv ?_
        simp [hH, hu, isSymmetric_extendedHessianEnd isConnection_trivial u φ]
  have hlim : ∀ {c : Form M} {l : Filter ℝ} [l.NeBot] {S : Set ℝ}, S ∈ l →
      Tendsto abs l atTop → IsExpSmall e S (fun t => ((0 : M → ℍ[ℝ]), A t - c)) →
      ∀ i x, ‖c i x - β i x‖ ≤ η := fun {c l} _ {S} hS hl hs i x =>
    le_of_forall_pos_le_add fun δ hδ => by
      obtain ⟨t, ht⟩ := (eventually_norm_sub_le_of_isExpSmall hS hl hs hδ).exists
      have h1 := norm_sub_le_norm_sub_add_norm_sub (c i x) (A t i x) (β i x)
      have h2 := ht i x
      rw [norm_sub_rev] at h2
      linarith [hnear t i x]
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_ends (P := P) (π := π)
    isConnection_trivial hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hpc hqc
  obtain ⟨B, hB, hD⟩ := exists_isZeroOrderPath_linearized P π hA.1 hdiff
  have hBt : ∀ t, B t = endTerm P π (hA.1 t) := fun t =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (B t).continuous
      (endTerm P π (hA.1 t)).continuous fun u => by
        rw [hB.apply_coe, endTerm_coe, LinearMap.sub_apply])
  have hop : linearizedOperator P π A = pathOperator (fun t => hessian P π (A t)) fun _ => 0 :=
    funext fun u => funext fun t => by
      simp [linearizedOperator, pathOperator, deformedOperator, sub_eq_add_neg]
  have h₀ := isMovingOperator_const hD
  rw [hop] at h₀
  have hconv : ∀ t {c : Form M} (hc : IsConnection c) (R : ℝ), 0 ≤ R → (∀ u : PairFields e,
      ‖hessianEnd P π (hA.1 t) u - hessianEnd P π hc u‖ ≤ R * ‖u‖) →
        ‖B t - endTerm P π hc‖ ≤ R := fun t c hc R hR hle => norm_le_of_forall_coe hR fun u => by
    rw [sub_apply, hB.apply_coe, endTerm_coe, ← Completion.coe_sub, Completion.norm_coe,
      LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hle u
  refine exists_level_zero_isPathFraming_of_unique (F := fun _ => e)
    (fun i j => (contMDiff_transition e e i j).comp contMDiff_snd) le_rfl (fun _ _ => rfl)
    (fun _ _ => rfl) hpc hqc
    (hinjc hpc (hlim (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA.2.2.1))
    (hinjc hqc (hlim (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2)) h₀ hB hκ
    (fun t ht => hconv t hpc _ (by positivity) (hm t ht))
    (fun t ht => hconv t hqc _ (by positivity) (hp t ht))
    (hsolve ((mul_le_mul_of_nonneg_right
      ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_) (norm_nonneg G)).trans hLη))
  show ‖B t - B₀‖ ≤ L * η
  rw [hBt]
  exact hcons (hA.1 t) (hnear t)

/-- **Near the ends of rigid solutions**: at non-degenerate irreducible points, paths with ends
near a transform of a representative have framings without unknowns and equations. -/
theorem exists_radius_isPathFraming_rep (d : OrientationData P π)
    (hnd : ∀ c ∈ criticalSet P π, IsIrreducible e c → IsNondegenerate P π c)
    (b : IrreducibleCriticalClass P π) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    ∃ η > 0, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A, IsEndPath e p q A →
      (∀ t i y, ‖A t i y - gaugeTransform e g (d.rep b) i y‖ ≤ η) →
        ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (A t)) c := by
  have hβ := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d b)
  have hβi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hg
  obtain ⟨η, hη, h⟩ := exists_radius_isPathFraming_constant hβ.1
    (injective_hessianEnd_of_isNondegenerate hβ.1 hβi (hnd _ hβ hβi))
  exact ⟨η, hη, fun p hp q hq A hA hnear => h p q A hp.1 hq.1 hA hnear⟩

end FarTopology.InstantonClosed

end
