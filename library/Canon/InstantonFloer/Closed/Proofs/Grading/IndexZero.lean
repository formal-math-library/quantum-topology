/-
Solutions of index zero of interpolating data keep the grading.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FlowLineRegular
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameEnds
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexZeroEnds
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompressed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingAdditivity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.InstantonFloer.Closed.Continuation

/-!
# Solutions of index zero keep the grading

A regular solution of interpolating data without kernel has index zero.  Only the frame of its
operator moves, and a small shift keeps the moving operator at the trivial connection invertible,
so the index is the sum of the indices from each end to the shift, which are the gradings.

## Main results

* `FarTopology.InstantonClosed.exists_pathIndex_eq_add`: the index is the sum over the two ends.
* `FarTopology.InstantonClosed.pathIndex_eq_flow_sub`: the index is a difference of flows.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A family at rest outside the times in `[0, 1]` has the index of its two ends, if its sum with
`c` has no kernel at these times. -/
theorem pathIndex_eq_add_of_rest {S K : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {i : S →ₗ[ℝ] K}
    {A : ℝ → S →ₗ[ℝ] K} (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
    (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ K) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    (hl : ∀ t ≤ 0, A t = A 0) (hr : ∀ t, 1 ≤ t → A t = A 1) {c : ℝ}
    (hker : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ, A σ φ + c • i φ = 0 → i φ = 0)
    {B B₁ B₂ : ℝ →ᵇ (K →L[ℝ] K)} {Bp Bm : K →L[ℝ] K} {Gp Gm : (ℝ →ᵇ K) →L[ℝ] (ℝ →ᵇ K)}
    (hp : IsEndOperator i (A 1) Bp Gp) (hm : IsEndOperator i (A 0) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    (h₁m : Tendsto B₁ atBot (𝓝 Bm))
    (h₁p : Tendsto B₁ atTop (𝓝 (c • ContinuousLinearMap.id ℝ K)))
    (h₂m : Tendsto B₂ atBot (𝓝 (c • ContinuousLinearMap.id ℝ K)))
    (h₂p : Tendsto B₂ atTop (𝓝 Bp)) :
    pathIndex i A B = Cylinder.index i (A 0) B₁ + Cylinder.index i (A 1) B₂ := by
  have hθ : A = fun t => A (max 0 (min 1 t)) := funext fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), hl t h]
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, hr t h1]
    · rw [min_eq_right h1, max_eq_right h]
  conv_lhs => rw [hθ]
  refine pathIndex_eq_add hsymm hrel heig (θ := fun t => max 0 (min 1 t)) (lo := 0) (hi := 1)
    (a := 1) (by fun_prop) (fun t ht => ?_) (fun t ht => ?_)
    (fun σ hσ φ hφ => hker σ hσ φ (by simpa using hφ)) hp hm hBp hBm h₁m h₁p h₂m h₂p
  · rw [min_eq_right (show t ≤ 1 by linarith), max_eq_left (show t ≤ 0 by linarith)]
  · rw [min_eq_left ht, max_eq_right zero_le_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [ConnectedSpace M] in
/-- The Green operator of a non-degenerate end. -/
theorem exists_isEndOperator_hessian {f : OrientedFrame o} {Q : PerturbationFamily f}
    {ρ : Q.Element} {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd Q ρ hc))
    {Bc : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    (hBc : ∀ u : PairFields f, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd Q ρ hc u :
      PairFields f) : Completion (PairFields f))) :
    ∃ G, IsEndOperator toCompletion
      (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) hA₀)) Bc G := by
  obtain ⟨B', hB', hBs, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_endBasis_hessian Q ρ hA₀ hc hinj
  obtain rfl : B' = Bc := ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe B'.continuous Bc.continuous fun u => (hB' u).trans (hBc u).symm)
  simpa using exists_isEndOperator_shift hb hAe (fun φ ψ => by
    simp [Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ]) hBs hfin (c := 0) hne

variable (H : Homotopy P π P' π')

/-- **The index of the moving equation is the sum over its ends** for every small shift. -/
theorem exists_pathIndex_eq_add (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α β : Form M}
    (hα : IsConnection α) (hαi : Function.Injective (hessianEnd P π hα)) (hβ : IsConnection β)
    (hβi : Function.Injective (hessianEnd P' π' hβ))
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u =
      ((extendedHessianEnd isConnection_trivial u - hessianEnd P π hα u : PairFields e) :
        Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u =
      ((extendedHessianEnd isConnection_trivial u - hessianEnd P' π' hβ u : PairFields e') :
        Completion (PairFields e'))) :
    ∃ c₀ > 0, ∀ c ∈ Ioc (0 : ℝ) c₀,
      ∀ B B₁ B₂ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Tendsto B atBot (𝓝 Bm) →
        Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)) →
        Tendsto B₁ atBot (𝓝 Bm) →
        Tendsto B₁ atTop (𝓝 (c • ContinuousLinearMap.id ℝ _)) →
        Tendsto B₂ atBot (𝓝 (c • ContinuousLinearMap.id ℝ _)) →
        Tendsto B₂ atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)) →
        pathIndex toCompletion (movingHessian e H.frame) B =
          Cylinder.index toCompletion (-(toCompletion (S := PairFields e) ∘ₗ
              extendedHessianEnd (e := e) isConnection_trivial)) B₁ +
            Cylinder.index toCompletion (movingHessian e H.frame 1) B₂ := by
  have hF : ∀ a b, IsSmoothFamily fun t x => e.transition (H.frame t) x a b := H.smooth_frame
  obtain ⟨c₀, hc₀, hgap⟩ := exists_gap_frameHessian hM H.frame hF
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨c₀, hc₀, fun c hc B B₁ B₂ hm hp h₁m h₁p h₂m h₂p => ?_⟩
  have hA0 : movingHessian e H.frame 0 =
      -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
    rw [movingHessian, H.frame_left 0 le_rfl, frameHessian_self]
  obtain ⟨Gm, hGm⟩ := exists_isEndOperator_hessian isConnection_trivial hα hαi hBm
  rw [← hA0] at hGm ⊢
  obtain ⟨G', hG'⟩ := exists_isEndOperator_hessian isConnection_trivial hβ hβi hBp
  obtain ⟨Gp, hGp⟩ :=
    exists_isEndOperator_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hG'
  refine pathIndex_eq_add_of_rest (inner_movingHessian H.frame)
    (eventually_norm_movingHessian_sub_le H.frame hF)
    (exists_eigenBasis_movingHessian H.frame)
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_right t ht, H.frame_right 1 le_rfl])
    (fun σ hσ φ hφ => ?_) hGp hGm hp hm h₁m h₁p h₂m h₂p
  have h0 : (Cylinder.frameHessian e (H.frame σ) - c • LinearMap.id : End ℝ (PairFields e)) φ =
      0 := by
    refine Completion.coe_injective (PairFields e) ?_
    simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply] at hφ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
      Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
    exact neg_add_eq_zero.1 hφ
  rw [hgap σ hσ c hc.1.ne' (by rw [abs_of_pos hc.1]; exact hc.2)
    (h0.trans (map_zero _).symm), map_zero]

/-- **The index between two ends** is the flow from the trivial connection to the first less the
flow to the second. -/
theorem pathIndex_eq_flow_sub (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π')
    {α β : Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα.1.1 u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ.1.1 u : PairFields e') : Completion (PairFields e')))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)))
    {γ γ' : ℝ → Form M} (hγ : IsPath 0 α γ) (hγ' : IsPath 0 β γ') {δ δ' : ℝ}
    (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ') {n n' : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n)
    (hn' : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P' π' δ' (γ' s)) 0 1 n') :
    pathIndex toCompletion (movingHessian e H.frame) B = n - n' := by
  have hinj : ∀ {f : OrientedFrame o} {Q : PerturbationFamily f} {ρ : Q.Element} {d : ℝ}
      {a : Form M} (ha : IsConnection a), IsShift Q ρ d → a ∈ criticalSet Q ρ ∧ IsIrreducible f a →
      Function.Injective (hessianEnd Q ρ ha) := fun {f Q ρ d a} ha hd h => by
    simpa using injective_hessianEnd_sub Q ρ ha hd h (c := 0) (left_mem_Icc.2 hd.1.le)
  obtain ⟨c₀, hc₀, hadd⟩ := exists_pathIndex_eq_add H hM hα.1.1 (hinj hα.1.1 hδ hα) hβ.1.1
    (hinj hβ.1.1 hδ' hβ) hBm hBp
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  obtain ⟨c₂, hc₂, hr⟩ := exists_shift_gap P' π' hπ' hδ'
  set c := min c₀ (min c₁ c₂)
  have hc : 0 < c := lt_min hc₀ (lt_min hc₁ hc₂)
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨hcs', hgap'⟩ := hr c ⟨hc, (min_le_right _ _).trans (min_le_right _ _)⟩
  set C : Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
    c • ContinuousLinearMap.id ℝ _
  have hA0 : movingHessian e H.frame 0 =
      -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
    rw [movingHessian, H.frame_left 0 le_rfl, frameHessian_self]
  have h1 := index_eq_flow P π e (F := H.frame) (H.frame_left 0 le_rfl) hα hcs hgap
    (B := stepPath Bm C) (fun v => by rw [frameFields_self, frameFields_self, hBm])
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hγ hδ hn
  have h2 := index_eq_neg_flow P' π' e (F := H.frame) (H.frame_right 1 le_rfl) hβ hcs'
    hgap' (B := stepPath C (movedTerm e e' isConnection_trivial Bp))
    (fun v => by rw [movedTerm_trivial_coe, hBp, completionCongr_coe])
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hγ' hδ' hn'
  have h := hadd c ⟨hc, min_le_left _ _⟩ B (stepPath Bm C)
    (stepPath C (movedTerm e e' isConnection_trivial Bp)) hm hp (tendsto_stepPath _ _).1
    (tendsto_stepPath _ _).2 (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
  rw [← hA0] at h
  rw [h, h1, h2, sub_eq_add_neg]

end FarTopology.InstantonClosed
