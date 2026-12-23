/-
The adjoint equation with a column of a parameter from a bound bordered by a window.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityGauge
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSurjective
import Canon.InstantonFloer.Closed.Proofs.Gluing.WindowTestPath

/-!
# The adjoint equation with a column, bordered by the velocity on a window

Along a solution let the moving equation with the column of a parameter, bordered by the pairing
with the velocity on a window where frames and data rest, be solvable with values bounded by `c`.
Then the adjoint equation is solved up to the velocity on the window, times the density, with
pairing zero with the column for every forcing and pairing one without forcing, with a bound of the
integrals which depends only on `c` and bounds of the density.

* `FarTopology.InstantonClosed.exists_windowReversed`: reversed solutions with given pairing.
* `FarTopology.InstantonClosed.hasColumnAdjoint_of_windowBound`: the adjoint solutions.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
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
  {col₀ : ℝ →ᵇ Completion (PairFields e)} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R τ : ℝ}
  (hχs : ∀ s, R < |s| → χ s = 0) (hwin : ∀ t, |t - τ| ≤ R → a < |t|)
  (hmv : ∀ t, |t - τ| ≤ R → moverForm e F G t (Z t) = vectorField P π (Z t))
  {c : ℝ}
  (hlow : ∀ (f : ℝ →ᵇ Completion (PairFields e)) (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
    IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col₀) v →
      |p| + ‖v‖ ≤ c * (‖f‖ + |∫ s, χ s * ⟪v (s + τ), ((formField e (vectorField P π (Z (s + τ)))
        (isConnection_vectorField P π (hZ.1 (s + τ))) : PairFields e) :
          Completion (PairFields e))⟫|))
  (hex : ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ),
    ∃ (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col₀) v ∧
      ∫ s, χ s * ⟪v (s + τ), ((formField e (vectorField P π (Z (s + τ)))
        (isConnection_vectorField P π (hZ.1 (s + τ))) : PairFields e) :
          Completion (PairFields e))⟫ = y)

include hF ha hFe hM hK hK' hadj hκ hKp hKm hsp hsm hgp hgm hχ hχs hwin hmv hlow hex

/-- **Reversed solutions with given pairing**: for fields of compact support and a number a
decaying solution of the reversed equation with these fields less a multiple of the reversed test
path, which pairs with the column to the number, of integral at most `c` times both. -/
theorem exists_windowReversed {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g)
    {R₁ : ℝ} (hgs : ∀ t, R₁ ≤ |t| → g t = 0) (σ : ℝ) {G₀ : ℝ} (hG₀ : ∫ t, ‖g t‖ ≤ G₀) :
    ∃ (m r : ℝ) (p : ℝ → PairFields e) (x : ℝ →ᵇ Completion (PairFields e)), 0 < r ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => Real.exp (weightExponent (-r) r t) • p t) ∧
      (∀ t, (p t : Completion (PairFields e)) = x t) ∧
      (∀ t, HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
        (Cylinder.movingHessian e F t (p (-t)) + B' (-t) (p (-t) : Completion (PairFields e)) +
          ((-g (-t) + (m * χ (t - τ)) • formField e (vectorField P π (Z t))
            (isConnection_vectorField P π (hZ.1 t)) : PairFields e) :
            Completion (PairFields e))) t) ∧
      ∫ t, ⟪col₀ t, x (-t)⟫ = σ ∧
      ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖p (-t)‖ ≤ c * (G₀ + |σ|) := by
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
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  simp only [zero_smul, add_zero] at hGp hGm
  obtain ⟨cg, hcg, hgap⟩ := exists_gap_frameHessian hM F hF (isCompact_Icc (a := -a) (b := a))
  -- the reversed test path
  let W : ℝ → PairFields e := fun t =>
    formField e (vectorField P π (Z t)) (isConnection_vectorField P π (hZ.1 t))
  have hW : ∀ t, χ (-t - τ) ≠ 0 → formVelocity Z (-t) = vectorField P π (Z (-t)) := fun t ht => by
    have h : |-t - τ| ≤ R := not_lt.1 fun h => ht (hχs _ h)
    have hev : ∀ᶠ s in 𝓝 (-t), F s = e :=
      ((continuous_abs.tendsto (-t)).eventually (eventually_gt_nhds (hwin _ h))).mono
        fun s hs => hFe s hs.le
    rw [formVelocity_eq hZ (-t), (pathVelocity_congr hev).trans (pathVelocity_const _), hmv _ h]
    funext i y
    simp [matForm]
  have hsupp : ∀ t, |τ| + |R| < |t| → χ (-t - τ) = 0 := fun t ht => hχs _ (by
    linarith [le_abs_self R, abs_sub_abs_le_abs_sub (-t) τ, abs_neg t])
  have hP : IsBddPairPath e fun t => χ (-t - τ) • ((0 : M → ℍ[ℝ]),
      fun i y => formVelocity Z (-t) i y) := by
    refine isBddPairPath_cutOff_smul e (hχ.comp (contDiff_neg.sub contDiff_const)) hsupp
      (fun i => (isSmoothPath_formVelocity hZ.2.1 i).comp
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) fun t ht i y => ?_
    rw [hW t ht]
    exact (isConnection_vectorField P π (hZ.1 (-t)) i).2 y
  let qr : ℝ → PairFields e := fun t => χ (-t - τ) • W (-t)
  have hqr : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      qr := (congrArg (IsBddFieldPath _) (funext fun t => toPair_injective <| by
    rw [hP.toPair_fieldPath, map_smul]
    by_cases h : χ (-t - τ) = 0
    · simp [h]
    · simp [W, toPair_formField, hW t h])).mp
        (hP.isBddFieldPath_fieldPath isConnection_trivial)
  have hqs : ∀ t, |τ| + |R| + 1 ≤ |t| → qr t = 0 := fun t ht => by
    simp [qr, hsupp t (by linarith)]
  -- the fields forwards
  have hfw : ∀ {f : ℝ → PairFields e} {R₂ : ℝ},
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) f →
      (∀ t, R₂ ≤ |t| → f t = 0) → ∃ f₁ : ℝ →ᵇ Completion (PairFields e),
        (∀ t, f₁ t = (f (-t) : Completion (PairFields e))) ∧ Integrable f₁ :=
      fun {f R₂} hf hfs => by
    have hf₀ : Continuous fun t => (f t : Completion (PairFields e)) := by
      simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hf 0 0).continuous
    obtain ⟨D, hD⟩ : ∃ D, ∀ t, ‖(f t : Completion (PairFields e))‖ ≤ D := by
      simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hf 0 0).exists_bound
    have hs : HasCompactSupport fun t => (f (-t) : Completion (PairFields e)) :=
      HasCompactSupport.intro (isCompact_Icc (a := -|R₂|) (b := |R₂|)) fun t ht => by
        rw [hfs (-t) (by
          rw [abs_neg]
          exact (le_abs_self R₂).trans (not_le.1 fun h => ht (abs_le.1 h)).le), Completion.coe_zero]
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hf₀.comp continuous_neg) D
      fun t => hD (-t), fun _ => rfl,
        (hf₀.comp continuous_neg).integrable_of_hasCompactSupport hs⟩
  obtain ⟨q₁, hq₁, hq₁i⟩ := hfw hqr hqs
  obtain ⟨g₁, hg₁, hg₁i⟩ := hfw hg hgs
  have hqv : ∀ v : ℝ →ᵇ Completion (PairFields e), ∫ t, ⟪q₁ t, v t⟫ =
      ∫ s, χ s * ⟪v (s + τ), (W (s + τ) : Completion (PairFields e))⟫ := fun v => by
    rw [← integral_add_right_eq_self (fun t => ⟪q₁ t, v t⟫) τ]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [hq₁, qr, neg_neg, add_sub_cancel_right, Completion.coe_smul, real_inner_smul_right,
      real_inner_comm (v (s + τ))]
  have hg₁n : ∫ t, ‖g₁ t‖ ≤ G₀ := by
    refine le_of_eq_of_le ((integral_neg_eq_self (fun t => ‖g₁ t‖) volume).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))) hG₀
    show ‖g₁ (-t)‖ = _
    rw [hg₁, neg_neg, Completion.norm_coe]
  have hgm₀ : ∀ m : ℝ, IsBddFieldPath
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      (fun t => g t - m • qr t) ∧
      ∀ t, max R₁ (|τ| + |R| + 1) ≤ |t| → g t - m • qr t = 0 := fun m =>
    ⟨isBddFieldPath_sub hg (isBddFieldPath_smul (fun j => isBddSmooth_const m j) hqr),
      fun t ht => by
        rw [hgs t ((le_max_left _ _).trans ht), hqs t ((le_max_right _ _).trans ht), smul_zero,
          sub_zero]⟩
  have hcoe : ∀ (m : ℝ) t, g₁ (-t) - m • q₁ (-t) =
      ((g t - m • qr t : PairFields e) : Completion (PairFields e)) := fun m t => by
    simp only [hg₁, hq₁, neg_neg, Completion.coe_sub, Completion.coe_smul]
  obtain ⟨m, z, -, hz, hσ, hzR⟩ := exists_adjoint_of_parameter (A := Cylinder.movingHessian e F)
    (a := a) (c₁ := cg) (σ := σ) (col := col₀) (q := q₁) (b := 0) (c := c) (inner_movingHessian F)
    (eventually_norm_movingHessian_sub_le (e := e) F hF) (exists_eigenBasis_movingHessian F)
    (tendsto_of_exp_rates hκ hKp hKm).1 (tendsto_of_exp_rates hκ hKp hKm).2
    (D' := B') (tendsto_of_exp_rates hκ hDp hDm).1 (tendsto_of_exp_rates hκ hDp hDm).2 ha
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hl t ht))
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hr t ht))
    (fun t ht φ hφ =>
      toCompletion_eq_zero_of_movingHessian (hgap t ht cg hcg.ne' (abs_of_pos hcg).le) hφ)
    hGp hGm hadj
    (fun w hw => isStrongPath_of_isWeakPath_frames hF ha hl hr hκ hgp hgm hK hKp hKm hw)
    (fun w hw => isStrongPath_of_isWeakPath_frames hF' ha hl' hr' hκ hgp' hgm' hK' hDp hDm hw)
    hq₁i hg₁i (fun f p v hv => by simpa only [zero_mul, zero_add, hqv] using hlow f p v hv)
    (fun f y => by simpa only [zero_mul, zero_add, hqv] using hex f y) hg₁n fun m z hz => by
      obtain ⟨r, p, hr₀, -, hpx, hdec, hd⟩ := exists_strongFields_of_isWeakPath hF' ha hl' hr' hK'
        hκ hDp hDm hgp' hgm' (hgm₀ m).1 (hgm₀ m).2 (x := z)
        (by simp only [hcoe] at hz; exact hz)
      refine ⟨r, hr₀, hdec, p, hpx, fun t => (hd t).congr_deriv ?_⟩
      simp only [hcoe, ← hpx, hK'.apply_coe, Cylinder.movingHessian, LinearMap.neg_apply,
        LinearMap.comp_apply, toCompletion_apply, Completion.coe_add, Completion.coe_sub, F']
      abel
  obtain ⟨r, p, hr₀, hpb, hpx, -, hd⟩ := exists_strongFields_of_isWeakPath hF' ha hl' hr' hK'
    hκ hDp hDm hgp' hgm' (hgm₀ m).1 (hgm₀ m).2 (x := z)
    (by simp only [hcoe] at hz; exact hz)
  refine ⟨m, r, p, z, hr₀, hpb, hpx, fun t => ?_, by rwa [zero_mul, sub_zero] at hσ,
    fun R' hR' => by simpa [← hpx, Completion.norm_coe] using hzR R' hR'⟩
  have h := hasDerivAt_reversed hK' (g := fun t => g t - m • qr t) (hd (-t)) hpx
  simp only [qr, W, neg_neg, smul_smul] at h
  rwa [neg_sub, sub_eq_neg_add] at h

variable {K₂ : ℝ} (hD : IsSliceData e F G K₂)

include hop in
/-- **The adjoint equation with the column**, up to the velocity on the window. -/
theorem hasColumnAdjoint_of_windowBound {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hden : ∀ t x, density hD t x ∈ Icc w₀ w₁) {v : ℝ → formFields e}
    (hv : ∀ t, col₀ t =
      ((-scaleFields e (rootMap e (F t)) (v t).1 : PairFields e) : Completion (PairFields e)))
    {lo hi : ℝ} (hlh : lo ≤ hi) (hvs : ∀ t, t ∉ Icc lo hi → v t = 0) :
    HasColumnAdjoint hD hZ.1
      (fun t => χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))) v lo hi
      (max (√w₁ * c / √w₀) (√w₁ * c)) := by
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  have hd : ∀ (m t : ℝ) (x : formFields e),
      ⟪scaleFields e (rootMap e (F t)) x.1, (m * χ (t - τ)) • formField e (vectorField P π (Z t))
        (isConnection_vectorField P π (hZ.1 t))⟫ =
      m * ⟪χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)), x⟫ := fun m t x => by
    by_cases h : χ (t - τ) = 0
    · simp [h]
    have hRt : |t - τ| ≤ R := not_lt.1 fun h' => h (hχs _ h')
    have hFt : F t = e := hFe t (hwin t hRt).le
    have h1 : ∀ y, rootDensity e (F t) y = 1 := fun y => by
      rw [rootDensity_eq_sqrt, hFt, transition_self_eq_one]
      simp
    have h2 : scaleFields e (rootMap e (F t)) x.1 = x.1 := FrameFields.ext' <| funext fun y => by
      show rootDensity e (F t) y • x.1 y = x.1 y
      rw [h1, one_smul]
    have h3 : (scaleForms e (density hD t) (moverField hD t (hZ.1 t)) : PairFields e) =
        formField e (vectorField P π (Z t)) (isConnection_vectorField P π (hZ.1 t)) :=
      toPair_injective <| by
        rw [coe_scaleForms, toPair_scaleFields, moverField, toPair_toFormFields, toPair_formField,
          hmv t hRt]
        simp [← rootDensity_mul_self hD, h1]
        rfl
    rw [h2, mul_smul, real_inner_smul_right, Submodule.coe_inner, Submodule.coe_smul, h3,
      real_inner_comm x.1]
  -- the paths of pairs of a reversed solution
  have hsol : ∀ g : ℝ → PairFields e, IsBddFieldPath
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g →
      ∀ R₁ : ℝ, (∀ t, R₁ ≤ |t| → g t = 0) → (∀ t, funProj (-g (-t)) = 0) →
      ∀ σ G₀ : ℝ, ∫ t, ‖g t‖ ≤ G₀ →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t (x : formFields e), ⟪formProj (hu.timeDeriv.fieldPath t) +
              scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))),
              x⟫ +
            ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ =
          ⟪scaleFields e (rootMap e (F t)) x.1, -g (-t)⟫ +
            ⟪m • χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)), x⟫) ∧
        ∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫ = -σ ∧
        ∀ R', 0 ≤ R' →
          ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤ √w₁ * (c * (G₀ + |σ|)) := by
    intro g hg R₁ hgs hgf σ G₀ hG₀
    obtain ⟨m, s, p, x, hs, hpb, hpx, hpd, hσ, hL1⟩ := exists_windowReversed hF ha hFe hM hZ
      hK hK' hadj hκ hKp hKm hsp hsm hgp hgm hχ hχs hwin hmv hlow hex hg hgs σ hG₀
    obtain ⟨cq, u, hc', hu, hus, hcw, hfe, hfu⟩ := exists_reversedPairs hD hl hr hs hpb
    have hrow := fun t => testRows_of_adjointPath hD hop (fun t p => hK.apply_coe t p) hadj hpd hc'
      hcw hu hfe hfu (fun t => by
        rw [map_add, hgf t, map_smul, zero_add]
        refine (smul_eq_zero_of_right _ ?_)
        exact Subtype.ext <| toPair_injective <| by
          simp [toPair_funProj, toPair_formField])
      (hZ := hZ.1) t
    refine ⟨u, hu, m, tendsto_norm_fieldPath_of_mem_sections hu hus,
      tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
      fun t φ => (hrow t).1 φ, fun t x => ?_, ?_, fun R' hR' => ?_⟩
    · rw [(hrow t).2 x, inner_add_right, hd]
      simp only [real_inner_smul_left]
    · have hpt : ∀ t, ⟪col₀ t, x (-t)⟫ = -⟪formProj (hu.fieldPath t), v t⟫ := fun t => by
        rw [hv, ← hpx, Completion.inner_coe, inner_neg_left, inner_scaleFields, ← hcw,
          real_inner_comm, ← inner_formProj, hfe]
      simp only [hpt, integral_neg] at hσ
      rw [← integral_eq_intervalIntegral_of_forall hlh fun t ht => by
        rw [hvs t ht, inner_zero_right]]
      linarith
    · have hpc : Continuous fun t => ‖(p (-t) : Completion (PairFields e))‖ :=
        (continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt).norm
      simp only [Completion.norm_coe] at hpc
      refine (intervalIntegral.integral_mono_on (by linarith)
        ((continuous_iff_continuousAt.2 fun t =>
          (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm.intervalIntegrable _ _)
        ((hpc.const_mul _).intervalIntegrable _ _) fun t _ =>
          norm_formProj_le_of_scaled hD (fun x => (hden t x).2) (hcw t) (hfe t)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hL1 R' hR') (Real.sqrt_nonneg _)
  refine ⟨fun ρ b l r hlr hρ hρs => ?_, ?_⟩
  · obtain ⟨g, R₁, hg, hgs, hgf, hgi, hgn⟩ :=
      exists_reversedForcing hD hl hr hρ b hρs hw₀ fun t x => (hden t x).1
    let ψ : ℝ → ℝ := fun t => ‖ρ t • b‖
    have hψs : ∀ t, t ∉ Icc l r → ψ t = 0 := fun t ht =>
      (congrArg (fun s : ℝ => ‖s • b‖) (hρs t ht)).trans (by rw [zero_smul, norm_zero])
    have hψi : Integrable ψ :=
      (continuous_norm.comp (hρ.continuous.smul (continuous_const (y := b)))
        ).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hψs)
    have hG : ∫ t, ‖g t‖ ≤ (√w₀)⁻¹ * ∫ t in l..r, ‖ρ t • b‖ := by
      refine (integral_neg_eq_self (fun t => ‖g t‖) volume).symm.trans_le ?_
      rw [← integral_eq_intervalIntegral_of_forall (f := ψ) hlr hψs,
        ← integral_const_mul (μ := volume) (√w₀)⁻¹ ψ]
      exact integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (hψi.const_mul _)
        (ae_of_all _ fun t => (norm_neg (g (-t))).symm.trans_le (hgn t))
    obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hsol g hg R₁ hgs hgf 0 _ hG
    refine ⟨u, hu, m, h1, h2, h3, fun t x => ?_, by rw [h5, neg_zero], fun R' hR' => ?_⟩
    · have h := h4 t x
      rw [hgi] at h
      simp only [inner_add_left, inner_sub_left] at h ⊢
      linarith
    · refine (h6 R' hR').trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (intervalIntegral.integral_nonneg hlr fun t _ => norm_nonneg _)))
      rw [abs_zero, add_zero]
      ring
  · obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hsol (fun _ => 0)
      (fun n j => by
        simpa only [map_zero] using isBddSmooth_const (0 : Completion (PairFields e)) j)
      0 (fun _ _ => rfl) (fun _ => by rw [neg_zero, map_zero]) (-1) 0 (by simp)
    refine ⟨u, hu, m, h1, h2, h3, fun t x => ?_, by rw [h5, neg_neg], fun R' hR' => ?_⟩
    · have h := h4 t x
      simp only [neg_zero, inner_zero_right, zero_add, inner_add_left, inner_sub_left] at h ⊢
      linarith
    · refine (h6 R' hR').trans (le_trans (le_of_eq ?_) (le_max_right _ _))
      simp

end FarTopology.InstantonClosed

end
