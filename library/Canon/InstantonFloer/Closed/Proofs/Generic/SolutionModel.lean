/-
The point of the regularity model at a solution of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingGradientMaps
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityNear
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityRegular
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityZero
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionModelData
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOpen
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRays

/-!
# The model at a solution of interpolating data

The data with the paths of sequences added keep the frames, rest outside the times in `[0, 1]`
and are given by time maps, so the moving model at the early end of a solution exists with every
positive weight.  The components of the fields of a solution with the root of the density have
ends and a velocity which decays at some rate, so below that rate the solution is read by a zero
of the map.

## Main results

* `FarTopology.InstantonClosed.exists_solutionPoint`: the zero which reads a solution.
* `FarTopology.InstantonClosed.isRegularSolution_of_range`: where the derivative reaches all forms
  the solution is regular.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable [ConnectedSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **A solution is a zero of the model at its early end**, for the small positive weights. -/
theorem exists_solutionPoint (H : Homotopy P π P' π') {a : lp (fun _ : ℕ => P.Element) 1}
    {α β : Form M} {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A)
    (hα : α ∈ criticalSet P π) (hβ : IsConnection β) :
    ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
      ∃ (m : MovingVelocityModel e H.frame H.smooth_frame
          (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient)
          (fun q t _ hb => isConnection_baseGradient (withPath H q) t hb) hα.1 r 1)
        (hC : IsEndPath e α (fun i x => rootDensity e e' x • β i x)
          (densityComponents e H.frame A)) (w : _),
        m.Reads (densityComponents e H.frame A) hC.1 w ∧ m.map (a, w) = 0 := by
  have hl : ∀ t : ℝ, t ≤ -1 → H.frame t = e := fun t ht => H.frame_left t (by linarith)
  have hr : ∀ t : ℝ, 1 ≤ t → H.frame t = e' := H.frame_right
  have hrest : (∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1)) ∧
      ∀ t : ℝ, 1 ≤ t → H.frame t = H.frame 1 :=
    ⟨fun t ht => (hl t ht).trans (hl _ le_rfl).symm, fun t ht => (hr t ht).trans (hr 1 le_rfl).symm⟩
  have hC : IsEndPath e α (fun i x => rootDensity e e' x • β i x)
      (densityComponents e H.frame A) :=
    (endPaths_of_frameRests H.smooth_frame H.frame_left H.frame_right hα.1 hβ
      ((isPathSolution_homotopy (withPath H a) α β A).2 hA)).2
  obtain ⟨δ, hδ, hdec⟩ := exists_weighted_jetNorm_velocity_le hC
  obtain ⟨Q, -, hQ⟩ := exists_mul_norm_embed_le e
  refine ⟨δ, hδ, fun r hr0 hrδ => ?_⟩
  have hG : ∀ (q : lp (fun _ : ℕ => P.Element) 1) t, t ≤ 0 →
      (withPath H q).baseGradient t = P.gradient π := fun q t ht => by
    funext B i x
    have hc := coeff_eq_zero_of_notMem_Ioo (withPath H q) (t := t) fun h => not_le.2 h.1 ht
    simp [Homotopy.baseGradient, Real.smoothTransition.zero_of_nonpos ht, hc]
  obtain ⟨m⟩ := exists_movingVelocityModel (R := (1 : ℝ))
    (G := fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient) H.smooth_frame
    hrest.1 hrest.2 (fun q t _ hb => isConnection_baseGradient (withPath H q) t hb)
    (fun q s t hs ht => (hG q s (by linarith)).trans (hG q t (by linarith)).symm)
    (fun q s t hs ht => ((baseGradient_eq_of_rays (withPath H q)).1 s hs.le).trans
      ((baseGradient_eq_of_rays (withPath H q)).1 t ht.le).symm)
    (hasGradientMaps_withPath H) hα.1 hr0
  obtain ⟨U, -, hU⟩ := hdec r hr0.le hrδ
  obtain ⟨w, hw⟩ := m.exists_reads_of_bounds hC hα.1 (isConnection_rootDensity_smul e' hβ)
    hrest.1 hrest.2 fun j hj t => hQ _ (Real.exp_pos _).le fun i => hU j hj t i
  obtain ⟨L, -, hL⟩ := exists_isBoundedGradient (withPath H a)
  have hsol : IsPathSolution e H.frame (withPath H a).baseGradient α β A := hA
  have hslice : covAdjoint e α (α - α) = 0 := by
    rw [sub_self]
    funext x
    simp [covAdjoint, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact Finset.sum_eq_zero fun _ _ => add_zero 0
  have horth : ∀ t B, IsConnection B →
      IsGaugeOrthogonal e B (starCurvature e B + (withPath H a).baseGradient t B) := hL.orth
  have hzero := MovingVelocityModel.Reads.map_eq_zero (P := P) (π := π) (m := m) (q := a) (A := A)
    hl hrest.2 (fun t ht => hG a t (by linarith)) horth hsol hα
    (isConnection_rootDensity_smul e' hβ) hslice hC hw
  exact ⟨m, hC, w, hw, hzero⟩

/-- In the forms the damping is not seen: the derivative of the field in the position is minus the
damped term. -/
theorem orderForms_fderiv_field_damped (H : Homotopy P π P' π')
    {α : Form M} {hα : IsConnection α} {r R : ℝ}
    {hG : ∀ (q : lp (fun _ : ℕ => P.Element) 1) t b, IsConnection b →
      IsConnection ((withPath H q).baseGradient t b)}
    (m : MovingVelocityModel e H.frame H.smooth_frame
      (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient) hG hα r R)
    (hR : 1 ≤ R) {a : lp (fun _ : ℕ => P.Element) 1} (d : ℝ → ℝ) (t : ℝ) {A : ℝ → Form M}
    (hA : IsConnection (A t)) (v : PairFields e) :
    orderForms e (le_refl 2) (fderiv ℝ m.field
        (t, (a, (trivialScale e).embed 2 (formField e (densityComponents e H.frame A t)
          (isConnection_rootDensity_smul (e := e) (H.frame t) hA))))
        (0, (0, (trivialScale e).embed 2 v))) =
      (trivialScale e).embed 2 (-formPart (dampedTerm (withPath H a) d t hA v)) :=
  (orderForms_fderiv_field_solution H m hR t hA v).trans (congrArg _ (congrArg Neg.neg (by
    simp [dampedTerm, functionEnd, formPart_formPart])))

/-- **Where the derivative of the model in the unknown reaches all forms the solution which it
reads is regular.** -/
theorem isRegularSolution_of_range (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (H : Homotopy P π P' π') {a : lp (fun _ : ℕ => P.Element) 1} {α β α₀ : Form M}
    {A : ℝ → Form M} (hA : (withPath H a).IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    {hα₀ : IsConnection α₀} {r : ℝ} (hr0 : 0 < r)
    (m : MovingVelocityModel e H.frame H.smooth_frame
      (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient)
      (fun q t _ hb => isConnection_baseGradient (withPath H q) t hb) hα₀ r 1)
    {w : Completion (PairFields e) × velocityPairs e H.frame m.primitive}
    (hw : m.Reads (densityComponents e H.frame A)
      (fun t => isConnection_rootDensity_smul (e := e) (H.frame t) (hA.1 t)) w)
    (hrange : ∀ f : FieldPaths e, ∃ d : Completion (PairFields e) ×
      velocityPairs e H.frame m.primitive,
      (∀ t, orderForms e (le_refl 2) ((fderiv ℝ m.map (a, w) (0, d)).1 t) =
        orderForms e (le_refl 2) (f t)) ∧
      orderForms e (le_refl 2) (fderiv ℝ m.map (a, w) (0, d)).2 = 0) :
    IsRegularSolution (withPath H a) A := by
  obtain ⟨d, d', Bp, Bm, B, B', K', κ, C, μp, μm, hκ, hgp, hgm, hB, hp, hm, hd, hd'c, hrate, hdb,
    hD, hK', hadj, hBp, hBm⟩ := exists_solutionDampedData H hA hα hβ hαn hβn
  have hrest := frame_rays_of_one_le (H := H) (le_refl (1 : ℝ))
  have hzero : ∀ s ∈ (⊥ : Submodule ℝ (smoothPaths M)), (s : PairPath M) ∈ sections e :=
    fun s hs => by
      rw [(Submodule.mem_bot ℝ).1 hs]
      exact (Set.ext_iff.1 coe_sectionsSubmodule _).1 (sectionsSubmodule e).zero_mem
  have htop := MovingVelocityModel.sup_fieldDirections_eq_top_of_range (m := m) (q := a) hw
    zero_le_one hrest.1 hrest.2 hB
    (fun t v => orderForms_fderiv_field_damped H m le_rfl d t (hA.1 t) v)
    (Q := ⊥) (σ := 0) (fun dq _ => hzero 0 (Submodule.zero_mem _))
    (fun dq hdq t => by
      rw [(Submodule.mem_bot ℝ).1 hdq]
      simp [Prod.mk_zero_zero])
    (H.frame_left (-1) (by norm_num)) hr0
    (fun f => (hrange f).imp' (fun _ => (0 : lp (fun _ : ℕ => P.Element) 1)) fun d hd =>
      ⟨Submodule.zero_mem _, d, hd⟩)
    hκ hgp hgm hp hm hM (hasChainRule_baseGradient (withPath H a))
    (fun g hg t _ hb => baseGradient_gaugeTransform (withPath H a) hg t hb)
    ((isPathSolution_homotopy (withPath H a) α β A).2 hA) hd hd'c hrate hdb hD hK' hadj hBp hBm
  rw [Submodule.map_bot] at htop
  intro c hc
  obtain ⟨s, hs, u, hu, h⟩ := (sup_fieldDirections_eq_top_iff H.smooth_frame zero_le_one
    hrest.1 hrest.2 hκ hgp hgm hB hp hm hM (hasChainRule_baseGradient (withPath H a))
    (fun g hg t _ hb => baseGradient_gaugeTransform (withPath H a) hg t hb)
    ((isPathSolution_homotopy (withPath H a) α β A).2 hA) hd hd'c hrate hdb hD hK' hadj hBp hBm
    hzero).1 htop c hc
  refine ⟨u, hu, fun t => ?_⟩
  have h' := h t
  rw [(Submodule.mem_bot ℝ).1 hs] at h'
  rw [← h', ← pathLinearization_homotopy]
  exact (add_zero _).symm

end FarTopology.InstantonClosed

end
