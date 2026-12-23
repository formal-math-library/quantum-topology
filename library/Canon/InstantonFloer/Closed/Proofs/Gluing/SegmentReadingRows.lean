/-
The adjoint rows of a reading at a point of a moduli space along a segment.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNeighbourhood
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidFraming

/-!
# The adjoint rows of a reading

Let the moving equation with a column be onto and have one line of bounded solutions with the
parameter, and let a multiple `b` of the parameter plus the pairing with a path of forms of
compact support be nonzero on it.  Then for every forcing and every number the adjoint equation,
forced also by a multiple of the path of forms, has a decaying solution of bounded integral whose
pairing with the column is that multiple times `b` less the number.  At a point of a moduli space
along a regular segment this holds for every positive reading.

## Main results

* `FarTopology.InstantonClosed.exists_formForcing`: the path of forms as a forcing.
* `FarTopology.InstantonClosed.exists_parameterRows`: the adjoint solutions.
* `FarTopology.InstantonClosed.exists_segmentReadingRows`: those of a positive reading.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Column

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e)

include hF ha hFe

/-- **A path of forms of compact support as a reversed forcing**: smooth fields of compact support
without functions whose mean with a field times the root is that of the forms. -/
theorem exists_formForcing {h : ℝ → Form M} (hhm : IsSmoothPath h) (hh : ∀ t, IsConnection (h t))
    {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0) :
    ∃ (g : ℝ → PairFields e) (R : ℝ),
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g ∧
      (∀ t, R ≤ |t| → g t = 0) ∧ (∀ t, funProj (g (-t)) = 0) ∧
      ∀ t (p : PairFields e), ⟪scaleFields e (rootMap e (F t)) p, g (-t)⟫ =
        ⟪(toFormFields e (h t) (hh t) : PairFields e), p⟫ := by
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hF i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, rest_right hFe (-t) (by linarith)]
  have hr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => rest_left ha hFe (-t) (by linarith)
  obtain ⟨-, hr₂, -, Bi, -, hBi⟩ := exists_isZeroOrderPath_rootDensity (e := e) hF' hl' hr'
  set u : PairPath M := fun t => ((0 : M → ℍ[ℝ]), h (-t))
  have hu₁ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => (u p.1).2 i p.2 := fun i => by
    exact ((hhm i).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hus : u ∈ sections e := by
    refine ⟨contMDiff_const, hu₁, fun t x => ⟨rfl, fun i => (hh (-t) i).2 x⟩, ?_⟩
    refine isExpSmall_of_eqOn (v := 0) ⟨contMDiff_const, hu₁⟩ (O := {t | L < |t|})
      (isOpen_lt continuous_const continuous_abs) (isCompact_Icc (a := -L) (b := L))
      (fun t _ => (lt_or_ge L |t|).imp id abs_le.1)
      (fun t ht => Prod.ext rfl (hhs (-t) (by rw [abs_neg]; exact ht))) ?_
    obtain ⟨δ, hδ, h0⟩ := ((Set.ext_iff.1 coe_sectionsSubmodule _).1
      ((sectionsSubmodule e).zero_mem)).2.2.2
    exact ⟨δ, hδ, fun j w => (h0 j w).imp fun _ hC t _ => hC t (mem_univ t)⟩
  have hu := isBddPairPath_of_mem_sections hus
  have huf : ∀ t, hu.fieldPath t = (toFormFields e (h (-t)) (hh (-t)) : PairFields e) := fun t =>
    toPair_injective (by rw [hu.toPair_fieldPath, toPair_toFormFields])
  refine ⟨_, |L| + 1, hBi.isBddFieldPath isConnection_trivial
    (IsBddPairPath.isBddFieldPath_fieldPath isConnection_trivial hu), fun t ht => ?_, fun t => ?_,
    fun t p => ?_⟩
  · have h0 : hu.fieldPath t = 0 := toPair_injective (by
      rw [hu.toPair_fieldPath, map_zero]
      exact Prod.ext rfl (hhs (-t) (by rw [abs_neg]; linarith [le_abs_self L])))
    rw [h0, map_zero]
  · refine Subtype.ext <| toPair_injective <| Prod.ext (funext fun x => ?_) ?_
    · rw [toPair_funProj]
      have h0 : (hu.fieldPath (-t) x : PairValue) 0 = 0 := by
        rw [← pairVec_toPair, hu.toPair_fieldPath]
        rfl
      show ((((rootDensity e (F' (-t)) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
        (hu.fieldPath (-t) x) : imaginaryValues) : PairValue) 0 = _
      simp [h0]
    · rw [toPair_funProj]
      simp
  · rw [inner_scaleFields, huf, real_inner_comm]
    refine congrArg (fun q => ⟪q, p⟫) (FrameFields.ext' <| funext fun x => ?_)
    simp [F', (rootDensity_pos e (F t) x).ne']

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  {G : ℝ → Form M → Form M} {α β : Form M} {Z : ℝ → Form M}
  (hZ : IsPathSolution e F G α β Z) {K K' : ℝ → End ℝ (PairFields e)}
  (hop : IsMovingOperator e F K (pathLinearization e F G Z))
  {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hK' : IsZeroOrderPath isConnection_trivial K' B')
  (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hsp : ContinuousLinearMap.adjoint Bp = Bp) (hsm : ContinuousLinearMap.adjoint Bm = Bm)
  (hgp : IsEndGap toCompletion (Cylinder.movingHessian e F a) Bp μp)
  (hgm : IsEndGap toCompletion (Cylinder.movingHessian e F (-a)) Bm μm)
  {col : smoothPaths M} (hcs : (col : PairPath M) ∈ sections e)
  {col₀ : ℝ →ᵇ Completion (PairFields e)}
  (hcol₀ : ∀ t, col₀ t = (pathPairFields e F col t : Completion (PairFields e)))
  (htop : pathRightHandSides toCompletion (Cylinder.movingHessian e F) B ⊔ ℝ ∙ col₀ = ⊤)
  {τ₀ : ℝ} {k : smoothPaths M} (hks : (k : PairPath M) ∈ sections e)
  (hk : ∀ t, pathLinearization e F G Z k t + τ₀ • (col : PairPath M) t = 0)
  (huniq : ∀ τ : ℝ, ∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
    (∀ t, pathLinearization e F G Z u t + τ • (col : PairPath M) t = 0) →
      ∃ r : ℝ, τ = r * τ₀ ∧ u = r • k)
  {h : ℝ → Form M} (hhm : IsSmoothPath h) (hh : ∀ t, IsConnection (h t))
  {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0) {b : ℝ}
  (hne : b * τ₀ + ∫ t, l2Inner e ((k : PairPath M) t).2 (h t) ≠ 0)
  {K₂ : ℝ} (hD : IsSliceData e F G K₂)

include hM hZ hop hK hK' hadj hκ hKp hKm hsp hsm hgp hgm hcs hcol₀ htop hks hk huniq hhm hhs hne

set_option maxHeartbeats 450000 in
/-- **The adjoint solutions with a reading.** -/
theorem exists_parameterRows {v : ℝ → formFields e}
    (hv : ∀ t, (col : PairPath M) t = -toPair (v t : PairFields e)) :
    ∃ c, 0 ≤ c ∧ ∀ (g : ℝ → PairFields e) (f : ℝ → formFields e),
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g →
      ∀ R : ℝ, (∀ t, R ≤ |t| → g t = 0) → (∀ t, funProj (-g (-t)) = 0) →
      (∀ t (x : formFields e), ⟪scaleFields e (rootMap e (F t)) x.1, -g (-t)⟫ = -⟪f t, x⟫) →
      ∀ σ G₀ : ℝ, ∫ t, ‖g t‖ ≤ G₀ →
        ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ℝ),
          Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
            -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
          (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
                (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + f t -
                  m • toFormFields e (h t) (hh t),
              x⟫ + ⟪formProj (hu.fieldPath t),
                movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
          (∫ t, ⟪formProj (hu.fieldPath t), v t⟫) = m * b - σ ∧
          ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤ c * (G₀ + |σ|) := by
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  let F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hF i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    show F (-t) = F (-(-a))
    rw [neg_neg, hr (-t) (by linarith)]
  have hr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hl (-t) (by linarith)
  have hgp' : IsEndGap toCompletion (Cylinder.movingHessian e F' a) Bm μm := hgm
  have hgm' : IsEndGap toCompletion (Cylinder.movingHessian e F' (-a)) Bp μp := by
    have h : Cylinder.movingHessian e F' (-a) = Cylinder.movingHessian e F a := by
      simp only [Cylinder.movingHessian, F', neg_neg]
    rwa [h]
  have hDp : ∀ t, 0 ≤ t → ‖B' t - Bm‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsm (hadj t), show -κ * t = κ * -t by ring]
    exact hKm (-t) (by linarith)
  have hDm : ∀ t, t ≤ 0 → ‖B' t - Bp‖ ≤ C * Real.exp (κ * t) := fun t ht => by
    rw [norm_sub_eq_of_adjoint hsp (hadj t), show κ * t = -κ * -t by ring]
    exact hKp (-t) (by linarith)
  have hrel := eventually_norm_movingHessian_sub_le (e := e) F hF
  -- compactly supported paths of fields as bounded paths
  have hbdd : ∀ {g : ℝ → PairFields e},
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g →
      ∀ {R : ℝ}, (∀ t, R ≤ |t| → g t = 0) → ∃ g₁ : ℝ →ᵇ Completion (PairFields e),
        (∀ t, g₁ t = (g (-t) : Completion (PairFields e))) ∧ Integrable g₁ :=
      fun {g} hg {R} hgs => by
    have hg₀ : Continuous fun t => (g t : Completion (PairFields e)) := by
      simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).continuous
    obtain ⟨D, hD⟩ : ∃ D, ∀ t, ‖(g t : Completion (PairFields e))‖ ≤ D := by
      simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).exists_bound
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hg₀.comp continuous_neg) D
      fun t => hD (-t), fun _ => rfl, ?_⟩
    refine (hg₀.comp continuous_neg).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := -|R|) (b := |R|)) fun t ht => ?_)
    show (g (-t) : Completion (PairFields e)) = 0
    rw [hgs (-t) (by
      rw [abs_neg]
      exact (le_abs_self R).trans (not_le.1 fun h => ht (abs_le.1 h)).le), Completion.coe_zero]
  obtain ⟨gh, Rh, hgh, hghs, hgh0, hghp⟩ := exists_formForcing hF ha hFe hhm hh hhs
  obtain ⟨q, hq, hqi⟩ := hbdd hgh hghs
  -- the bordered equation
  obtain ⟨k₀, hk₀w, hk₀⟩ := exists_isWeakPath_of_section hF ha hl hr hK hop hcol₀ hks hk
  have hqk : ∀ t, ⟪q t, k₀ t⟫ = l2Inner e ((k : PairPath M) t).2 (h t) := fun t => by
    have hfield : pathPairFields e F k t = scaleFields e (rootMap e (F t)) (smoothField e k t) :=
      FrameFields.ext' <| funext fun x => by rw [pathPairFields_apply]; rfl
    rw [hq, ← hk₀, Completion.inner_coe, hfield, real_inner_comm, hghp, l2Inner_comm]
    refine (inner_formField (hh t) _).trans ?_
    rw [toPair_smoothField]
  have hne' : b * τ₀ + ∫ t, ⟪q t, k₀ t⟫ ≠ 0 := by simpa only [hqk] using hne
  have hsurj : ∀ f : ℝ →ᵇ Completion (PairFields e),
      ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - τ • col₀) v := fun f => by
    obtain ⟨g, hg, c, hc, hgc⟩ := Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top : f ∈ _)
    obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hg
    refine ⟨τ, x, ?_⟩
    rwa [← hgc, add_sub_cancel_right]
  obtain ⟨c, hc, hlow, hex⟩ := exists_bound_of_column_line (continuous_apply_of_relative
    (eventually_norm_movingHessian_sub_le (e := e) F hF)) hqi hsurj hk₀w
    (fun τ x hx => by
      obtain ⟨u, ⟨hu, hDu⟩, hux⟩ := exists_section_of_isWeakPath_column hF ha hl hr hκ hgp hgm hK
        hKp hKm hop hcol₀ hcs hx
      obtain ⟨r, hτ, rfl⟩ := huniq τ u hu hDu
      exact ⟨r, hτ, BoundedContinuousFunction.ext fun t => by
        rw [← hux t, map_smul, Pi.smul_apply, Completion.coe_smul, hk₀ t]
        rfl⟩) hne'
  obtain ⟨w₀, w₁, hw₀, -, hden⟩ := exists_density_mem_Icc hF hFe hD
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  simp only [zero_smul, add_zero] at hGp hGm
  obtain ⟨cg, hcg, hgap⟩ := exists_gap_frameHessian hM F hF (isCompact_Icc (a := -a) (b := a))
  refine ⟨√w₁ * c, by positivity, fun g f hg R hgs hgf hgi σ G₀ hG₀ => ?_⟩
  obtain ⟨g₁, hg₁, hg₁i⟩ := hbdd hg hgs
  have hg₁n : ∫ t, ‖g₁ t‖ ≤ G₀ := by
    refine le_of_eq_of_le ((integral_neg_eq_self (fun t => ‖g₁ t‖) volume).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))) hG₀
    show ‖g₁ (-t)‖ = _
    rw [hg₁, neg_neg, Completion.norm_coe]
  have hg' : ∀ m : ℝ, IsBddFieldPath
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => g t - m • gh t := fun m =>
    fun n j => by
      simp only [map_sub, map_smul]
      exact (hg n j).sub ((hgh n j).map (m • ContinuousLinearMap.id ℝ _))
  have hgs' : ∀ (m t : ℝ), max R Rh ≤ |t| → g t - m • gh t = 0 := fun m t ht => by
    rw [hgs t ((le_max_left _ _).trans ht), hghs t ((le_max_right _ _).trans ht), smul_zero,
      sub_zero]
  have hw' : ∀ m : ℝ, (fun t => g₁ (-t) - m • q (-t)) =
      fun t => ((g t - m • gh t : PairFields e) : Completion (PairFields e)) := fun m => by
    funext t
    rw [hg₁, hq, neg_neg, Completion.coe_sub, Completion.coe_smul]
  obtain ⟨m, z, -, hz, hσ, hzR⟩ := exists_adjoint_of_parameter
    (A := Cylinder.movingHessian e F) (a := a) (c₁ := cg) (σ := σ) (inner_movingHessian F) hrel
    (exists_eigenBasis_movingHessian F)
    (tendsto_of_exp_rates hκ hKp hKm).1 (tendsto_of_exp_rates hκ hKp hKm).2
    (D' := B') (tendsto_of_exp_rates hκ hDp hDm).1 (tendsto_of_exp_rates hκ hDp hDm).2 ha
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hl t ht))
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hr t ht))
    (fun t ht φ hφ =>
      toCompletion_eq_zero_of_movingHessian (hgap t ht cg hcg.ne' (abs_of_pos hcg).le) hφ)
    hGp hGm hadj
    (fun w hw => isStrongPath_of_isWeakPath_frames hF ha hl hr hκ hgp hgm hK hKp hKm hw)
    (fun w hw => isStrongPath_of_isWeakPath_frames hF' ha hl' hr' hκ hgp' hgm' hK' hDp hDm hw)
    hqi hg₁i hlow hex hg₁n fun m z hz => by
      obtain ⟨r, p, hr₀, -, hpx, hdec, hd⟩ := exists_strongFields_of_isWeakPath hF' ha hl' hr' hK'
        hκ hDp hDm hgp' hgm' (hg' m) (hgs' m) (x := z) (by rw [hw' m] at hz; exact hz)
      refine ⟨r, hr₀, hdec, p, hpx, fun t => (hd t).congr_deriv ?_⟩
      rw [congrFun (hw' m) t]
      simp only [← hpx, hK'.apply_coe, Cylinder.movingHessian, LinearMap.neg_apply,
        LinearMap.comp_apply, toCompletion_apply, Completion.coe_add, Completion.coe_sub, F']
      abel
  rw [hw' m] at hz
  obtain ⟨r, p, hr₀, hpb, hpx, -, hd⟩ := exists_strongFields_of_isWeakPath hF' ha hl' hr' hK' hκ
    hDp hDm hgp' hgm' (hg' m) (hgs' m) (x := z) hz
  have hpd := fun t => hasDerivAt_reversed hK' (g := fun s => g s - m • gh s) (hd (-t)) hpx
  obtain ⟨cq, u, hc', hu, hus, hcw, hfe, hfu⟩ := exists_reversedPairs hD hl hr hr₀ hpb
  have hgf' : ∀ t, funProj (-(g (-t) - m • gh (-t))) = 0 := fun t => by
    have h := hgf t
    simp only [map_neg, neg_eq_zero] at h
    simp [h, hgh0 t]
  have hrow := fun t => testRows_of_adjointPath hD hop (fun t p => hK.apply_coe t p) hadj hpd hc'
    hcw hu hfe hfu hgf' (hZ := hZ.1) t
  refine ⟨u, hu, m, tendsto_norm_fieldPath_of_mem_sections hu hus,
    tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
    fun t φ => (hrow t).1 φ, fun t x => ?_, ?_, fun R' hR' => ?_⟩
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    have h2 := (hrow t).2 x
    have h3 := hgi t x
    rw [inner_neg_right] at h3
    rw [inner_neg_right, inner_sub_right, real_inner_smul_right, hghp, ← Submodule.coe_inner,
      neg_sub] at h2
    linarith
  · have hpt : ∀ t, ⟪col₀ t, z (-t)⟫ = -⟪formProj (hu.fieldPath t), v t⟫ := fun t => by
      rw [hcol₀, ← hpx, Completion.inner_coe]
      exact inner_pathPairFields_column (hv t) (hcw t) (hfe t)
    simp only [hpt, integral_neg] at hσ
    linarith
  · have hpc : Continuous fun t => ‖(p (-t) : Completion (PairFields e))‖ :=
      (continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt).norm
    simp only [Completion.norm_coe] at hpc
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm.intervalIntegrable _ _)
      ((hpc.const_mul _).intervalIntegrable _ _) fun t _ =>
        norm_formProj_le_of_scaled hD (fun x => (hden t x).2) (hcw t) (hfe t)).trans ?_
    rw [intervalIntegral.integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [← hpx, Completion.norm_coe] using hzR R' hR') (Real.sqrt_nonneg _)

end Column

section Segment

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρ hc hρout hFe hδ hM hπ hadd hreg hrest hgood

set_option maxHeartbeats 450000 in
/-- **The adjoint rows of a positive reading** at a point of a moduli space along a regular
segment. -/
theorem exists_segmentReadingRows (y : parametrisedModuli H K T c (fun _ => F) d a z) (τ : ℝ)
    (k : PairPath M) (hk : IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ k)
    (Q : PerturbationFamily e) (σ : ℝ × ℝ → Q.Element)
    (hGσ : ∀ r t B, IsConnection B →
      contractionGradient H K T c r t B = Q.gradient (σ (r, t)) B)
    (η : ℝ → Q.Element) (hη : ∀ t, HasDerivAt (fun r => σ (r, t)) (η t) y.1.1) {K₀ : ℝ}
    (hD : IsSliceData e F (fun t => Q.gradient (σ (y.1.1, t))) K₀) {β : Form M}
    (hZ : IsPathSolution e F (fun t => Q.gradient (σ (y.1.1, t))) (d.rep a) β (pathForm y.1.2))
    (b : ℝ) (h : ℝ → Form M) (hhm : IsSmoothPath h) (hh : ∀ t, IsConnection (h t))
    (hhs : ∃ L, ∀ t, L < |t| → h t = 0)
    (hpos : 0 < b * τ + ∫ t, l2Inner e (k t).2 (h t)) :
    ∃ c₁ c₀, 0 ≤ c₁ ∧ 0 ≤ c₀ ∧
    (∀ (χ : ℝ → ℝ) (v : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ χ →
      (∀ t, t ∉ Icc l r → χ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + χ t • v -
                ∑ i, q i • toFormFields e (h t) (hh t),
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in -(T + 1)..T + 1,
          ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) = ∑ i, q i * b ∧
        ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
          c₁ * ∫ t in l..r, ‖χ t • v‖) ∧
    ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) -
              ∑ i, q i • toFormFields e (h t) (hh t),
          x⟫ + ⟪formProj (hu.fieldPath t),
            movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∫ t in -(T + 1)..T + 1,
        ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) - ∑ i, q i * b = 1 ∧
      ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤ c₀ := by
  obtain ⟨L, hhs⟩ := hhs
  obtain ⟨hr, B, g, hg, hsol, hline, hBy⟩ := y.2
  obtain rfl : pathForm y.1.2 = B := funext fun t => funext fun i => funext fun x => hBy t x i
  set r₀ := y.1.1
  set A := pathForm y.1.2
  set β' := gaugeTransform e g (d.rep z)
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hβ : β' ∈ criticalSet P π ∧ IsIrreducible e β' :=
    ⟨gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hg⟩
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hfar, -⟩ := exists_twoGradient_contraction H K hT hρ hc hρout
  have hT2 : (0 : ℝ) ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hΦa : ∀ r t, T + 2 ≤ |t| → Φ (r, t) = π := fun r t ht => (hfar r t (by linarith)).1
  have hΦ'a : ∀ r t, T + 2 ≤ |t| → Φ' (r, t) = 0 := fun r t ht => (hfar r t (by linarith)).2
  -- the column and the field of the change
  have hbd : IsBddPairPath e fun t => (0, A t) := by
    simpa using isBddPairPath_sub_of_ends hsol.1 hsol.2.1 hsol.2.2.2.1 hsol.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs := parameterColumn_twoSegment_mem_sections hF hΦ hΦa hΦ' hΦ'a hG hT2 hFe' r₀ hsol.1 hbd
  let col : smoothPaths M := ⟨_, ⟨⟨hcs.1, hcs.2.1⟩, hcs.2.2.1⟩⟩
  have hcolv : ∀ t, (col : PairPath M) t =
      -toPair (segmentColumn (F := F) hZ.1 η t : PairFields e) := fun t =>
    congrArg Neg.neg (Prod.ext (mem_formFields.1 (segmentColumn (F := F) hZ.1 η t).2).symm
      (funext fun i => funext fun x =>
        deriv_pathField_segment (F := F) (σ := fun r t => σ (r, t)) hGσ hZ.1 (hη t) i x))
  have hv0 : ∀ t, T + 1 < |t| → segmentColumn (F := F) hZ.1 η t = 0 := fun t ht => by
    have h1 : (col : PairPath M) t = 0 := by
      refine neg_eq_zero.2 (Prod.ext rfl
        ((deriv_pathField_twoSegment hΦ hΦ' hG t r₀ (hsol.1 t)).trans ?_))
      have h1 : deriv (fun q => Φ (q, t)) r₀ = 0 := by
        simp [fun q => (hfar q t ht).1]
      have h2 : deriv (fun q => Φ' (q, t)) r₀ = 0 := by
        simp [fun q => (hfar q t ht).2]
      rw [h1, h2]
      funext i x
      simp [matForm, PerturbationFamily.gradient,
        show ((0 : P.Element).1 : ℕ → ℝ) = 0 from rfl,
        show ((0 : P'.Element).1 : ℕ → ℝ) = 0 from rfl]
    exact Subtype.ext (toPair_injective (by
      simpa [h1] using (hcolv t).symm))
  -- the linearisation in the given family
  have hop : IsMovingOperator e F (fun t => movingPathTerm P P' F hF (fun t => Φ (r₀, t))
      (fun t => Φ' (r₀, t)) t (hsol.1 t))
      (pathLinearization e F (fun t => Q.gradient (σ (r₀, t))) A) :=
    isMovingOperator_pathLinearization P P' F hF (fun t => Φ (r₀, t)) (fun t => Φ' (r₀, t))
      (fun t X hX => (hGσ r₀ t X hX).symm.trans (hG r₀ t X hX)) hsol.1
  have heq : ∀ (τ' : ℝ) (u : smoothPaths M), (u : PairPath M) ∈ sections e →
      (parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r₀ A τ' u = 0 ↔
        ∀ t, pathLinearization e F (fun t => Q.gradient (σ (r₀, t))) A u t +
          τ' • (col : PairPath M) t = 0) := fun τ' u hu => by
    rw [parametrisedLinearization_eq_add, pathLinearization_congr_gradient (hGσ r₀) hsol.1 hu,
      funext_iff]
    rfl
  -- the line of the tangent
  obtain ⟨τ₁, v₁, hv₁, hne₁, hz₁, hl⟩ := hline
  obtain ⟨s, hs₀, hs₁⟩ := hl τ k hk.1 hk.2.1
  have hs : s ≠ 0 := fun h0 => by
    subst h0
    simp [hs₀, hs₁, l2Inner] at hpos
  let k' : smoothPaths M := ⟨k, ⟨⟨hk.1.1, hk.1.2.1⟩, hk.1.2.2.1⟩⟩
  have huniq : ∀ τ' : ℝ, ∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
      (∀ t, pathLinearization e F (fun t => Q.gradient (σ (r₀, t))) A u t +
        τ' • (col : PairPath M) t = 0) → ∃ q : ℝ, τ' = q * τ ∧ u = q • k' := fun τ' u hu h => by
    obtain ⟨q, hq₀, hq₁⟩ := hl τ' u hu ((heq τ' u hu).2 h)
    refine ⟨q / s, by rw [hq₀, hs₀]; field_simp, Subtype.ext ?_⟩
    show (u : PairPath M) = (q / s) • k
    rw [hq₁, hs₁, smul_smul, div_mul_cancel₀ _ hs]
  -- the bordered equation is onto
  obtain ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hcol₀, htop⟩ :
      ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (col₀ : ℝ →ᵇ Completion (PairFields e)) (C κ μp μm : ℝ),
        0 < κ ∧ IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' F hF
          (fun t => Φ (r₀, t)) (fun t => Φ' (r₀, t)) t (hsol.1 t)) B₀ ∧
        (∀ t, 0 ≤ t → ‖B₀ t - endTerm P π hβ.1.1‖ ≤ C * Real.exp (-κ * t)) ∧
        (∀ t, t ≤ 0 → ‖B₀ t - endTerm P π hα.1.1‖ ≤ C * Real.exp (κ * t)) ∧
        IsEndGap toCompletion (Cylinder.movingHessian e F (T + 2)) (endTerm P π hβ.1.1) μp ∧
        IsEndGap toCompletion (Cylinder.movingHessian e F (-(T + 2))) (endTerm P π hα.1.1) μm ∧
        (∀ t, col₀ t = (pathPairFields e F col t : Completion (PairFields e))) ∧
        pathRightHandSides toCompletion (Cylinder.movingHessian e F) B₀ ⊔ ℝ ∙ col₀ = ⊤ := by
    by_cases hmid : r₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    · obtain ⟨B₀, col₀, C, κ, μp, μm, h1, h2, h3, h4, h5, h6, -, -, h9, h10⟩ :=
        exists_twoSegmentTerm hF hΦ hΦa hΦ' hΦ'a hG hT2 hFe' hδ hα hβ hM hsol
          (fun w hw => by
            obtain ⟨τ', u, hu, hu'⟩ :=
              (isRegularPair_contraction hF hρ hc hρout hFe hsol hα hβ hreg hmid) w hw
            exact ⟨τ', u, hu, hu'⟩)
          (c := col) rfl
      exact ⟨B₀, col₀, C, κ, μp, μm, h1, h2, h3, h4, h5, h6, h9, h10⟩
    have hslice : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : ℝ × ℝ → X) (p : X),
        ContDiff ℝ ∞ Ψ → (∀ r t, T + 2 ≤ |t| → Ψ (r, t) = p) →
          ∀ j, IsBddSmooth j fun t => Ψ (r₀, t) := fun {X} _ _ Ψ p hΨ hp j => by
      simpa using isBddSmooth_add_of_support p ((hΨ.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        (r₀, t))).sub contDiff_const) (a := T + 2) (fun t ht => sub_eq_zero.2 (hp r₀ t ht)) j
    obtain ⟨h0, hker⟩ := hgood r₀ hr hmid g hg A hsol
      (pathValue_nonpos_of_line hF hT hρ hc hρout hFe hsol hδ hM hπ hadd hα hβ hreg hrest hr
        ⟨τ₁, v₁, hv₁, hne₁, hz₁, hl⟩)
    obtain ⟨B₀, C, κ, μp, μm, h1, h2, h3, h4, h5, h6, -, h8⟩ :=
      exists_movingPath_solvable hF hT2 hFe' hδ hM hπ hadd (η := fun t => Φ (r₀, t))
        (η' := fun t => Φ' (r₀, t)) (hG r₀)
        (hslice Φ π hΦ hΦa) (hslice Φ' 0 hΦ' hΦ'a)
        (fun t ht => hΦa r₀ t ht.le) (fun t ht => hΦ'a r₀ t ht.le) hα hβ hsol hker h0.ge
    have hcol : col = 0 := Subtype.ext
      ((parameterColumn_contraction_mem_sections hF hT hρ hc hρout hFe hsol hα.1.1 hβ.1.1).2
        hmid (hrest r₀ hr hmid))
    exact ⟨B₀, 0, C, κ, μp, μm, h1, h2, h4, h3, h5, h6, fun t => by
      rw [hcol, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
        show pathPairFields e F (0 : smoothPaths M) t = 0 from
          FrameFields.ext' <| funext fun x => by simp, Completion.coe_zero],
      by rw [h8, top_sup_eq]⟩
  obtain ⟨K', B', hK', hadj⟩ := exists_movingPath_adjoint P P' F hF (fun t => Φ (r₀, t))
    (fun t => Φ' (r₀, t)) hFe' hsol.1 hB₀
  obtain ⟨C₁, hC₁, hrows⟩ := exists_parameterRows hF hT2 hFe' hM hZ hop hB₀ hK' hadj hκ hKp hKm
    (adjoint_endTerm hβ.1.1) (adjoint_endTerm hα.1.1) hgp hgm hcs hcol₀ htop (k := k') hk.1
    ((heq τ k' hk.1).1 hk.2.1) huniq hhm hh hhs hpos.ne' hD hcolv
  have hint : ∀ w : ℝ → formFields e, (∫ t, ⟪w t, segmentColumn (F := F) hZ.1 η t⟫) =
      ∫ t in -(T + 1)..T + 1, ⟪w t, segmentColumn (F := F) hZ.1 η t⟫ := fun w =>
    integral_eq_intervalIntegral_of_forall (by linarith) fun t ht => by
      rw [hv0 t (not_le.1 fun h => ht (abs_le.1 h)), inner_zero_right]
  obtain ⟨w₀, w₁, hw₀, -, hden⟩ := exists_density_mem_Icc hF hFe' hD
  refine ⟨C₁ / √w₀, C₁, by positivity, hC₁, fun χ v l r hlr hχ hχs => ?_, ?_⟩
  · obtain ⟨g₁, R, hg₁, hg₁s, hgf, hgi, hgn⟩ := exists_reversedForcing hD
      (rest_left hT2 hFe') (rest_right hFe') hχ v hχs hw₀ fun t x => (hden t x).1
    obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hrows g₁ (fun t => χ t • v) hg₁ R hg₁s hgf hgi 0 _
      (integral_norm_le_of_neg_supported (f := fun t => χ t • v)
        (hχ.continuous.smul continuous_const) hlr
        (fun t ht => by rw [hχs t ht, zero_smul]) hgn)
    refine ⟨u, hu, fun _ => m, h1, h2, h3, ?_, ?_, fun R' hR' => (h6 R' hR').trans_eq ?_⟩
    · simpa [Fintype.sum_unique] using h4
    · rw [← hint, h5]
      simp
    · rw [abs_zero, add_zero]
      ring
  obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hrows (fun _ => 0) (fun _ => 0)
    (fun n j => by simpa only [map_zero] using isBddSmooth_const (0 : Completion (PairFields e)) j)
    0 (fun _ _ => rfl) (fun _ => by simp) (fun _ _ => by simp) (-1) 0 (by simp)
  refine ⟨u, hu, fun _ => m, h1, h2, h3, ?_, ?_, fun R' hR' => (h6 R' hR').trans_eq (by simp)⟩
  · simpa [Fintype.sum_unique] using h4
  · rw [← hint, h5]
    simp

end Segment

end FarTopology.InstantonClosed

end
