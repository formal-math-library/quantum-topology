/-
The regularity model at an irreducible solution of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionFill
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionModel

/-!
# The regularity model at an irreducible solution

Let all critical points of both perturbations be non-degenerate.  At a solution irreducible at all
times the moved gradients of the sequences separate the paths of forms orthogonal to the range of
the damped equation, so the linearised equation with these directions has weighted solutions and
fills the moving model.  Near classes are read by near zeros, and where the derivative at one
reaches all forms the solution which it reads is regular.  So the model is a regularity model,
with all sequences as directions.

## Main results

* `FarTopology.InstantonClosed.hasRegularityModel_solutionPiece`: the model.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The linearised equation with the directions has weighted solutions**, and without them at a
regular solution, for one positive weight. -/
theorem exists_weightedSolutions_solution (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (P : PerturbationSpace e) {π : P.toPerturbationFamily.Element}
    (H : Homotopy P.toPerturbationFamily π P' π')
    {a : lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1} {α β : Form M} {A : ℝ → Form M}
    (hA : (withPath H a).IsFlowLine α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hαn : IsNondegenerate P.toPerturbationFamily π α) (hβn : IsNondegenerate P' π' β)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hirr : IsIrreducible (H.frame t₀) (A t₀))
    {σ : lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1 →ₗ[ℝ] smoothPaths M}
    (hσ : ∀ q, (σ q : PairPath M) ∈ sections e ∧
      (∀ t, t ∉ Icc (0 : ℝ) 1 → (σ q : PairPath M) t = 0) ∧
        ∀ t, (σ q : PairPath M) t = (0, -matForm (cofactorField e (H.frame t))
          (P.gradient (coefficientPath P.toPerturbationFamily q t)
            (matForm ((H.frame t).transition e) (A t))))) :
    ∃ s > 0, ∀ Q : Submodule ℝ (lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1),
      (Q = ⊤ ∨ IsRegularSolution (withPath H a) A) → ∀ g : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (g : PairPath M) t) →
        ∃ v ∈ Q.map σ, ∃ u : smoothPaths M,
          IsBddPairPath e (fun t => Real.exp (weightExponent (-s) s t) • (u : PairPath M) t) ∧
            ∀ t, (pathLinearization e H.frame (withPath H a).baseGradient A u t).2 +
              ((v : PairPath M) t).2 = ((g : PairPath M) t).2 := by
  obtain ⟨d, d', Bp, Bm, B, B', K', κ, C, μp, μm, hκ, hgp, hgm, hB, hp, hm, hd, hd'c, hrate, hdb,
    hD, hK', hadj, hBp, hBm⟩ := exists_solutionDampedData H hA hα hβ hαn hβn
  obtain ⟨hl, hr⟩ := frame_rays_of_one_le (H := H) (le_refl (1 : ℝ))
  have hμ : 0 < min μp μm := lt_min hgp.pos hgm.pos
  refine ⟨min μp μm / 2, half_pos hμ, fun Q hQ g hg => ?_⟩
  have hS : ∀ v ∈ Q.map σ, ((v : smoothPaths M) : PairPath M) ∈ sections e := by
    rintro _ ⟨q, -, rfl⟩
    exact (hσ q).1
  refine exists_weighted_add_direction_eq H.smooth_frame zero_le_one hl hr hκ hgp hgm hB hp hm hD
    (half_pos hμ) (by linarith [min_le_left μp μm]) (by linarith [min_le_right μp μm])
    (fun v hv => ?_) ?_ hg
  · obtain ⟨q, -, rfl⟩ := hv
    exact isBddPairPath_exp_smul_of_rest H.smooth_frame hl hr (hσ q).1
      (fun t ht => (hσ q).2.1 t fun h => by linarith [abs_of_nonneg h.1, h.2]) _
  rcases hQ with rfl | hreg
  · refine sup_fieldDirections_eq_top H.smooth_frame zero_le_one hl hr hκ hgp hgm hB hp hm hM
      (hasChainRule_baseGradient (withPath H a))
      (fun g hg t _ hb => baseGradient_gaugeTransform (withPath H a) hg t hb)
      ((isPathSolution_homotopy (withPath H a) α β A).2 hA) hd hd'c hrate hdb hD hK' hadj hBp hBm
      hS fun v hv hv1 horth hdir => ?_
    exact eq_zero_of_orthogonal_solutionDirections H hA ht₀ hirr (fun q t => (hσ q).2.2 t) hv hv1
      horth fun k ρ => hdir _ (Submodule.mem_map_of_mem Submodule.mem_top)
  · refine (sup_fieldDirections_eq_top_iff H.smooth_frame zero_le_one hl hr hκ hgp hgm hB hp hm hM
      (hasChainRule_baseGradient (withPath H a))
      (fun g hg t _ hb => baseGradient_gaugeTransform (withPath H a) hg t hb)
      ((isPathSolution_homotopy (withPath H a) α β A).2 hA) hd hd'c hrate hdb hD hK' hadj hBp hBm
      hS).2 fun c hc => ?_
    obtain ⟨u, hu, h⟩ := hreg c hc
    refine ⟨0, Submodule.zero_mem _, u, hu, fun t => ?_⟩
    rw [← h t, ← pathLinearization_homotopy (withPath H a) A]
    exact add_zero _

omit [ConnectedSpace M] in
/-- An injective shifted Hessian is onto. -/
theorem surjective_shiftedHessianEnd_of_injective {P : PerturbationFamily e} {π : P.Element}
    {c : Form M} (hc : IsConnection c) {p : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc p 0)) :
    Function.Surjective (shiftedHessianEnd P π hc p 0) := fun f => by
  obtain ⟨u, hu, -⟩ := (solvableOperator_shiftedHessianEnd (P := P) (π := π) hc p 0)
    |>.exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [hinj (hz.trans (by rw [zero_smul, map_zero])), inner_zero_right]
  exact ⟨u, by simpa using hu⟩

omit [ConnectedSpace M] in
/-- Values modulo the free rows without parameters reach all forms. -/
theorem exists_range_of_sub_mem_freeRows {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X × Z →L[ℝ] FieldPaths e × Completion (PairFields e))
    (h : ∀ l, ∃ dq ∈ (⊥ : Submodule ℝ X), ∃ d, l - D (dq, d) ∈ freeRows e) (f : FieldPaths e) :
    ∃ d, (∀ t, orderForms e (le_refl 2) ((D (0, d)).1 t) = orderForms e (le_refl 2) (f t)) ∧
      orderForms e (le_refl 2) (D (0, d)).2 = 0 := by
  obtain ⟨dq, hdq, d, hd⟩ := h (f, 0)
  obtain rfl : dq = 0 := (Submodule.mem_bot ℝ).1 hdq
  exact ⟨d, MovingVelocityModel.orderForms_of_sub_mem_freeRows hd⟩

/-- **Near solutions are read by near zeros which decide their regularity.** -/
theorem exists_solutionSection (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {P : PerturbationFamily e} {π : P.Element}
    (hπ : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    (hπ' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β) (H : Homotopy P π P' π') {k : ℕ}
    {a : lp (fun _ : ℕ => P.Element) 1} {α β : Form M} {A : ℝ → Form M}
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π') (hA : A ∈ solutionPiece H k a)
    (hflow : (withPath H a).IsFlowLine α β A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : MovingVelocityModel e H.frame H.smooth_frame
        (fun q : lp (fun _ : ℕ => P.Element) 1 => (withPath H q).baseGradient)
        (fun q t _ hb => isConnection_baseGradient (withPath H q) t hb) hα.1 r 1)
      (hC : ∀ t, IsConnection (densityComponents e H.frame A t)) w, m.Reads _ hC w →
      ∀ O ∈ 𝓝 (a, w), ∃ N ∈ 𝓝 (trajectoryClass e A), ∀ᶠ q in 𝓝 a, ∀ v ∈ solutionPiece H k q,
        trajectoryClass e v ∈ N → ∃ w', (q, w') ∈ O ∧ m.map (q, w') = 0 ∧
          ((∀ l, ∃ dq ∈ (⊥ : Submodule ℝ (lp (fun _ : ℕ => P.Element) 1)), ∃ d,
            l - fderiv ℝ m.map (q, w') (dq, d) ∈ freeRows e) →
              IsRegularSolution (withPath H q) v) := by
  have hrest := frame_rays_of_one_le (H := H) (le_refl (1 : ℝ))
  refine (exists_nhds_solutionClass_reads (R := 1) (hF := H.smooth_frame) (hα := hα.1)
    (hG := fun q t _ hb => isConnection_baseGradient (withPath H q) t hb)
    (hasUniformSolutionJetBounds H) hα hβ hA hrest.1 hrest.2 hflow).imp fun r₀ hr₀ => ⟨hr₀.1, fun r hr0 hlt m hC w hw O hO => ?_⟩
  refine (hr₀.2 r hr0 hlt m hC w hw O hO).imp fun N hN => ⟨hN.1, ?_⟩
  filter_upwards [hN.2] with q hq v hv hvN
  refine (hq v hv hvN).elim fun g h => h.2.elim fun α' h' => h'.2.elim fun β' h'' =>
    h''.2.2.2.elim fun hC' h₃ => h₃.elim fun w' hw₃ => ?_
  have hg := h.1
  have hα' := h'.1
  have hβ' := h''.1
  have hflow' := h''.2.1
  have hslice := h''.2.2.1
  have hwO := hw₃.1
  have hw' := hw₃.2
  have hend : IsEndPath e α' (fun i x => rootDensity e e' x • β' i x)
      (densityComponents e H.frame fun s => gaugeTransform (H.frame s) g (v s)) :=
    (endPaths_of_frameRests H.smooth_frame H.frame_left H.frame_right hα'.1 hβ'.1
      ((isPathSolution_homotopy (withPath H q) α' β' _).2 hflow')).2
  refine ⟨w', hwO, ?_, fun h => ?_⟩
  · obtain ⟨L, -, hL⟩ := exists_isBoundedGradient (withPath H q)
    exact MovingVelocityModel.Reads.map_eq_zero (P := P) (π := π) (m := m) (q := q)
      (fun t ht => H.frame_left t (by linarith)) hrest.2
      (fun t ht => baseGradient_of_neg (withPath H q) (by linarith)) hL.orth
      ((isPathSolution_homotopy (withPath H q) α' β' _).2 hflow') hα'
      (isConnection_rootDensity_smul e' hβ'.1) hslice hend hw'
  · have hreg := isRegularSolution_gaugeTransform (withPath H q) (star_mem_gaugeGroup hg) hflow'.1
      (isRegularSolution_of_range hM H hflow' hα'.1 hβ'.1 (hπ α' hα') (hπ' β' hβ') hr0 m hw'
        (exists_range_of_sub_mem_freeRows (fderiv ℝ m.map (q, w')) h))
    simpa only [show (withPath H q).frame = H.frame from rfl,
      gaugeTransform_star_gaugeTransform hg] using hreg

/-- **The regularity model at an irreducible solution** between non-degenerate critical points,
with all sequences as directions. -/
theorem hasRegularityModel_solutionPiece (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (P : PerturbationSpace e) {π : P.toPerturbationFamily.Element}
    (hπ : ∀ α ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π α)
    (hπ' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β)
    (H : Homotopy P.toPerturbationFamily π P' π') {k : ℕ}
    {a : lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1} {A : ℝ → Form M}
    (hA : A ∈ solutionPiece H k a) (hirr : ∀ t, IsIrreducible (H.frame t) (A t)) :
    HasRegularityModel (solutionPiece H k) (fun a A => IsRegularSolution (withPath H a) A)
      (trajectoryClass e) univ a A := by
  obtain ⟨α, hα, β, hβ, hflow, -⟩ := id hA
  have := P.toPerturbationFamily.completeSpace_element
  have hαn := hπ α hα
  have hβn := hπ' β hβ
  obtain ⟨σ, hσ⟩ := exists_solutionDirections H hflow hα.1 hβ.1
  obtain ⟨s, hs, hsol⟩ := exists_weightedSolutions_solution hM P H hflow hα.1 hβ.1 hαn hβn
    (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ (hirr _) hσ
  obtain ⟨δ₁, hδ₁, hpoint⟩ := exists_solutionPoint H hflow hα hβ.1
  obtain ⟨δ₂, hδ₂, hvel⟩ := MovingVelocityModel.exists_tendsto_pairVelocity
    (X := lp (fun _ : ℕ => P.toPerturbationFamily.Element) 1) (F := H.frame)
    (hF := H.smooth_frame) (G := fun q => (withPath H q).baseGradient)
    (hG := fun q t _ hb => isConnection_baseGradient (withPath H q) t hb) (hα := hα.1) (R := 1)
    (endPaths_of_frameRests H.smooth_frame H.frame_left H.frame_right hα.1 hβ.1
      ((isPathSolution_homotopy (withPath H a) α β A).2 hflow)).2 hα.1
    (isConnection_rootDensity_smul e' hβ.1)
  obtain ⟨r₀, hr₀, hsec⟩ := exists_solutionSection hM hπ hπ' H hα hβ hA hflow
  obtain ⟨μ, hμ, hinjα⟩ := exists_injective_shiftedHessianEnd hα.1 hαn
  obtain ⟨ν, hν, hinjβ⟩ := exists_injective_shiftedHessianEnd hβ.1 hβn
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧
      r < min δ₁ (min δ₂ (min r₀ (min s (min (μ / 2) ν)))) := exists_between (by positivity)
  simp only [lt_min_iff] at hr'
  obtain ⟨hlt₁, hlt₂, hlt₃, hlts, hltμ, hltν⟩ := hr'
  obtain ⟨m, hC, w, hw, hzero⟩ := hpoint r hr hlt₁.le
  have h₂ := hinjα (2 * r) 0 (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
    (by rwa [abs_zero])
  have hm := hinjα r (-r) hr.ne' (by rw [abs_of_pos hr]; linarith)
    (by rw [abs_neg, abs_of_pos hr]; linarith)
  have hp := hinjβ (-r) r (neg_ne_zero.2 hr.ne') (by rwa [abs_neg, abs_of_pos hr])
    (by rwa [abs_of_pos hr])
  have hsurj := surjective_shiftedHessianEnd_of_injective hβ.1
    (hinjβ (ν / 2) 0 (half_pos hν).ne' (by rw [abs_of_pos (half_pos hν)]; linarith)
      (by rwa [abs_zero]))
  have hfred := hw.isFredholm_fderiv_solution hflow hβ.1 hαn hr h₂ hm hβn hp hC rfl
  have := hfred.finite_ker
  have := hfred.finite_coker
  refine m.hasRegularityModel_of_moving hzero hfred.isClosed_range ?_ ?_
    (fun O hO => hsec r hr hlt₃ m hC.1 w hw O hO)
  · exact fun W hW hrange hfree => hw.eq_top_of_solutionDirections hflow hβ.1 hαn hr h₂ hm hβn hp
      hC rfl (hvel r hr hlt₂ m w hw) hsurj (fun q => (hσ q).2) hlts.le
      (hsol _ (.inl Submodule.span_univ)) hW hrange hfree
  · exact fun hreg W hW hrange hfree => hw.eq_top_of_solutionDirections hflow hβ.1 hαn hr h₂ hm
      hβn hp hC rfl (hvel r hr hlt₂ m w hw) hsurj (fun q => (hσ q).2) hlts.le
      (hsol ⊥ (.inr hreg)) hW hrange hfree

end FarTopology.InstantonClosed

end
