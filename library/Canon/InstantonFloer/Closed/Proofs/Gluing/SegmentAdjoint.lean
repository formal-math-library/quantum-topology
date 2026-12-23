/-
The adjoint rows and the kernel path along a solution without kernel with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingTestAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPiece
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterAdjoint

/-!
# The adjoint rows with a column of the parameter

Along frames that rest at the first let the moving equation of a solution be onto with the column
of a parameter, and let it have no bounded solution with the parameter but zero.  Then for every
forcing the adjoint equation has a solution of bounded integral orthogonal to the column, and
there is a path without function in the kernel of the adjoint which pairs to one with the field of
the column.  Along a segment of coefficients these are what isolation along the segment asks.

* `FarTopology.InstantonClosed.exists_columnReversed`: reversed solutions with given pairing.
* `FarTopology.InstantonClosed.exists_columnTestAdjoint`: the adjoint solutions.
* `FarTopology.InstantonClosed.exists_columnKernelPath`: the kernel path.
* `FarTopology.InstantonClosed.exists_segmentAdjoint`: both along a segment of coefficients of
  two families.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Paths that rest outside a window rest early. -/
theorem rest_left {X : Type*} {F : ℝ → X} {x : X} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t, a ≤ |t| → F t = x) (t : ℝ) (ht : t ≤ -a) : F t = F (-a) := by
  rw [h t (by rw [abs_of_nonpos (by linarith)]; linarith),
    h (-a) (by rw [abs_neg, abs_of_nonneg ha])]

/-- Paths that rest outside a window rest late. -/
theorem rest_right {X : Type*} {F : ℝ → X} {x : X} {a : ℝ}
    (h : ∀ t, a ≤ |t| → F t = x) (t : ℝ) (ht : a ≤ t) : F t = F a := by
  rw [h t (ht.trans (le_abs_self t)), h a (le_abs_self a)]

/-- A path whose reverse is at every time at most a multiple of a path of compact support has
integral at most that multiple of its integral. -/
theorem integral_norm_le_of_neg_supported {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {g : ℝ → X} {f : ℝ → Y} (hf : Continuous f) {l r : ℝ} (hlr : l ≤ r)
    (hfs : ∀ t, t ∉ Icc l r → f t = 0) {k : ℝ} (hg : ∀ t, ‖-g (-t)‖ ≤ k * ‖f t‖) :
    ∫ t, ‖g t‖ ≤ k * ∫ t in l..r, ‖f t‖ := by
  have hfs' : ∀ t, t ∉ Icc l r → ‖f t‖ = 0 := fun t ht => by rw [hfs t ht, norm_zero]
  refine (integral_neg_eq_self (fun t => ‖g t‖) volume).symm.trans_le ?_
  rw [← integral_eq_intervalIntegral_of_forall hlr hfs', ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
    ((hf.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc hfs')).const_mul _)
    (ae_of_all _ fun t => (norm_neg (g (-t))).symm.trans_le (hg t))

section Norm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

omit [T2Space M] in
/-- The forms of a path scaled by the root are bounded by the root of the bound of the density
times the path. -/
theorem norm_formProj_le_of_scaled {G : ℝ → Form M → Form M} {K₂ : ℝ}
    (hD : IsSliceData e F G K₂) {t w₁ : ℝ} (hw : ∀ x, density hD t x ≤ w₁)
    {v w q : PairFields e} (hv : v = scaleFields e (rootMap e (F t)) q)
    (hw' : formProj v = formProj w) : ‖formProj w‖ ≤ √w₁ * ‖q‖ := by
  rw [← hw', hv]
  exact (norm_formProj_le _).trans (norm_scaleFields_le _ (Real.sqrt_nonneg _) (fun x => by
    rw [rootMap_apply, abs_of_pos (rootDensity_pos e (F t) x)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, rootDensity_mul_self hD]
    exact hw x) _)

omit [T2Space M] in
/-- The pairing of the scaled field of a column `-v` with a reversed solution is minus that of `v`
with the forms of its scaling. -/
theorem inner_pathPairFields_column {col : smoothPaths M} {v : ℝ → formFields e} {t : ℝ}
    (hv : (col : PairPath M) t = -toPair (v t : PairFields e)) {p w u : PairFields e}
    (hw : w = scaleFields e (rootMap e (F t)) p) (hu : formProj w = formProj u) :
    ⟪pathPairFields e F col t, p⟫ = -⟪formProj u, v t⟫ := by
  have hcolv : pathPairFields e F col t = -scaleFields e (rootMap e (F t)) (v t).1 :=
    FrameFields.ext' <| funext fun y => by
      rw [pathPairFields_apply, show smoothField e col t = -(v t).1 from toPair_injective (by
        rw [toPair_smoothField, hv, map_neg])]
      show rootDensity e (F t) y • -(v t).1 y = -(rootDensity e (F t) y • (v t).1 y)
      rw [smul_neg]
  rw [hcolv, inner_neg_left, inner_scaleFields, ← hw, real_inner_comm, ← inner_formProj, hu]

end Norm

section Column

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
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
  (hinj : ∀ τ : ℝ, ∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
    (∀ t, pathLinearization e F G Z u t + τ • (col : PairPath M) t = 0) → τ = 0 ∧ u = 0)

include hF ha hFe hop hK hκ hKp hKm hgp hgm hcs hcol₀ htop hinj

/-- **The equation with the column is uniquely solvable**, with values bounded by a constant
times the data. -/
theorem exists_columnBound : ∃ c, 0 ≤ c ∧
    (∀ (f : ℝ →ᵇ Completion (PairFields e)) (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - τ • col₀) v →
        |τ| + ‖v‖ ≤ c * ‖f‖) ∧
    ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
      IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - τ • col₀) v := by
  have hsurj : ∀ f : ℝ →ᵇ Completion (PairFields e),
      ∃ (τ : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - τ • col₀) v := fun f => by
    obtain ⟨g, hg, k, hk, hgk⟩ := Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top : f ∈ _)
    obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hk
    obtain ⟨x, hx⟩ := mem_pathRightHandSides.1 hg
    refine ⟨τ, x, ?_⟩
    rwa [← hgk, add_sub_cancel_right]
  obtain ⟨c, hc, hlow⟩ := exists_bound_of_column_unique (continuous_apply_of_relative
    (eventually_norm_movingHessian_sub_le (e := e) F hF)) hsurj
    fun τ x hx => by
      obtain ⟨u, ⟨hu, hDu⟩, hux⟩ := exists_section_of_isWeakPath_column hF ha (rest_left ha hFe)
        (rest_right hFe) hκ hgp hgm hK
        hKp hKm hop hcol₀ hcs hx
      obtain ⟨hτ, rfl⟩ := hinj τ u hu hDu
      exact ⟨hτ, BoundedContinuousFunction.ext fun t => (hux t).symm.trans (by simp)⟩
  exact ⟨c, hc, hlow, hsurj⟩

include hM hK' hadj hsp hsm

/-- **Reversed solutions with given pairing**: for fields of compact support and a number a
decaying solution of the reversed equation with these fields that pairs with the column to the
number, of integral at most a fixed multiple of both. -/
theorem exists_columnReversed : ∃ c, 0 ≤ c ∧ ∀ g : ℝ → PairFields e,
    IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g →
    ∀ R : ℝ, (∀ t, R ≤ |t| → g t = 0) → ∀ σ G₀ : ℝ, ∫ t, ‖g t‖ ≤ G₀ →
      ∃ (r : ℝ) (p : ℝ → PairFields e) (x : ℝ →ᵇ Completion (PairFields e)), 0 < r ∧
        IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
          (fun t => Real.exp (weightExponent (-r) r t) • p t) ∧
        (∀ t, (p t : Completion (PairFields e)) = x t) ∧
        IsWeakPath toCompletion (fun t => Cylinder.movingHessian e F (-t)) B'
          (fun t => (g t : Completion (PairFields e))) x ∧
        (∀ t, HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
          (Cylinder.movingHessian e F t (p (-t)) + B' (-t) (p (-t) : Completion (PairFields e)) +
            ((-g (-t) : PairFields e) : Completion (PairFields e))) t) ∧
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
  have hrel := eventually_norm_movingHessian_sub_le (e := e) F hF
  obtain ⟨c, hc, hlow, hsurj⟩ := exists_columnBound hF ha hFe hop hK hκ hKp hKm hgp hgm hcs hcol₀
    htop hinj
  refine ⟨c, hc, fun g hg R hgs σ G₀ hG₀ => ?_⟩
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  simp only [zero_smul, add_zero] at hGp hGm
  obtain ⟨cg, hcg, hgap⟩ := exists_gap_frameHessian hM F hF (isCompact_Icc (a := -a) (b := a))
  have hg₀ : Continuous fun t => (g t : Completion (PairFields e)) := by
    simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).continuous
  obtain ⟨D, hD⟩ : ∃ D, ∀ t, ‖(g t : Completion (PairFields e))‖ ≤ D := by
    simpa only [SpectralFlow.SolvableOperator.embed_zero] using (hg 0 0).exists_bound
  obtain ⟨g₁, hg₁'⟩ : ∃ g₁ : ℝ →ᵇ Completion (PairFields e),
      ∀ t, g₁ t = (g (-t) : Completion (PairFields e)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hg₀.comp continuous_neg) D fun t => hD (-t),
      fun _ => rfl⟩
  have hg₁ : ∀ t, g₁ (-t) = (g t : Completion (PairFields e)) := fun t => by rw [hg₁', neg_neg]
  have hg₁i : Integrable g₁ :=
    g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := -|R|) (b := |R|)) fun t ht => by
        have h : g (-t) = 0 := hgs (-t) <| by
          rw [abs_neg]
          exact (le_abs_self R).trans (not_le.1 fun h => ht (abs_le.1 h)).le
        rw [hg₁', h, Completion.coe_zero])
  have hg₁n : ∫ t, ‖g₁ t‖ ≤ G₀ := by
    refine le_of_eq_of_le ((integral_neg_eq_self (fun t => ‖g₁ t‖) volume).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))) hG₀
    show ‖g₁ (-t)‖ = _
    rw [hg₁, Completion.norm_coe]
  obtain ⟨z, hz, hσ, hzR⟩ := exists_adjoint_of_unique (A := Cylinder.movingHessian e F) (a := a)
    (c₁ := cg) (σ := σ) (inner_movingHessian F) hrel (exists_eigenBasis_movingHessian F)
    (tendsto_of_exp_rates hκ hKp hKm).1 (tendsto_of_exp_rates hκ hKp hKm).2
    (D' := B') (tendsto_of_exp_rates hκ hDp hDm).1 (tendsto_of_exp_rates hκ hDp hDm).2 ha
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hl t ht))
    (fun t ht => congrArg (fun f => -(toCompletion ∘ₗ frameHessian e f)) (hr t ht))
    (fun t ht φ hφ =>
      toCompletion_eq_zero_of_movingHessian (hgap t ht cg hcg.ne' (abs_of_pos hcg).le) hφ)
    hGp hGm hadj
    (fun w hw => isStrongPath_of_isWeakPath_frames hF ha hl hr hκ hgp hgm hK hKp hKm hw)
    (fun w hw => isStrongPath_of_isWeakPath_frames hF' ha hl' hr' hκ hgp' hgm' hK' hDp hDm hw)
    hg₁i hc hlow hsurj hg₁n fun z hz => by
      obtain ⟨r, p, hr₀, -, hpx, hdec, hd⟩ := exists_strongFields_of_isWeakPath hF' ha hl' hr' hK'
        hκ hDp hDm hgp' hgm' hg hgs (x := z) (by simp only [hg₁] at hz; exact hz)
      refine ⟨r, hr₀, hdec, p, hpx, fun t => (hd t).congr_deriv ?_⟩
      simp only [hg₁, ← hpx, hK'.apply_coe, Cylinder.movingHessian, LinearMap.neg_apply,
        LinearMap.comp_apply, toCompletion_apply, Completion.coe_add, Completion.coe_sub, F']
      abel
  simp only [hg₁] at hz
  obtain ⟨r, p, hr₀, hpb, hpx, -, hd⟩ :=
    exists_strongFields_of_isWeakPath hF' ha hl' hr' hK' hκ hDp hDm hgp' hgm' hg hgs (x := z) hz
  refine ⟨r, p, z, hr₀, hpb, hpx, hz, fun t => hasDerivAt_reversed hK' (hd (-t)) hpx, hσ,
    fun R' hR' => ?_⟩
  simpa [← hpx, Completion.norm_coe] using hzR R' hR'

variable {K₂ : ℝ} (hD : IsSliceData e F G K₂)

/-- **The adjoint solutions** with no test path. -/
theorem exists_columnTestAdjoint : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hZ.1 0 c := by
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  obtain ⟨w₀, w₁, hw₀, -, hden⟩ := exists_density_mem_Icc hF hFe hD
  obtain ⟨c, hc, hrev⟩ := exists_columnReversed hF ha hFe hM hop hK hK' hadj hκ hKp hKm hsp hsm
    hgp hgm hcs hcol₀ htop hinj
  refine ⟨√w₁ * c / √w₀, by positivity, fun ρ b l r hlr hρ hρs => ?_⟩
  obtain ⟨g, R, hg, hgs, hgf, hgi, hgn⟩ :=
    exists_reversedForcing hD hl hr hρ b hρs hw₀ fun t x => (hden t x).1
  have hG : ∫ t, ‖g t‖ ≤ (√w₀)⁻¹ * ∫ t in l..r, ‖ρ t • b‖ :=
    integral_norm_le_of_neg_supported (f := fun t => ρ t • b)
      (hρ.continuous.smul continuous_const) hlr
      (fun t ht => by rw [hρs t ht, zero_smul]) hgn
  obtain ⟨s, p, x, hs, hpb, -, -, hpd, -, hL1⟩ := hrev g hg R hgs 0 _ hG
  obtain ⟨cq, u, hc', hu, hus, hcw, hfe, hfu⟩ := exists_reversedPairs hD hl hr hs hpb
  have hrow := fun t => testRows_of_adjointPath hD hop (fun t p => hK.apply_coe t p) hadj hpd hc'
    hcw hu hfe hfu hgf (hZ := hZ.1) t
  refine ⟨u, hu, 0, tendsto_norm_fieldPath_of_mem_sections hu hus,
    tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
    fun t φ => (hrow t).1 φ, fun t x => ?_, fun R' hR' => ?_⟩
  · rw [zero_smul, sub_zero, inner_add_left, add_right_comm, (hrow t).2 x, hgi, neg_add_cancel]
  have hpc : Continuous fun t => ‖(p (-t) : Completion (PairFields e))‖ :=
    (continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt).norm
  refine (intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t _ =>
    norm_formProj_le_of_scaled hD (fun x => (hden t x).2) (hcw t) (hfe t)).trans ?_
  · exact (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm.intervalIntegrable _ _
  · simp only [Completion.norm_coe] at hpc
    exact (hpc.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hL1 R' hR') (Real.sqrt_nonneg _)).trans_eq ?_
  rw [abs_zero, add_zero]
  ring

include hZ

/-- **The kernel path**: a path without function in the kernel of the adjoint equation, of
bounded integral, whose pairing with the field of the column is one. -/
theorem exists_columnKernelPath (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t X, IsConnection X →
      G t (gaugeTransform e g X) = fun i x => star (g x) * G t X i x * g x)
    {v : ℝ → formFields e} (hv : ∀ t, (col : PairPath M) t = -toPair (v t : PairFields e)) :
    ∃ (u₀ u₀' : ℝ → formFields e) (c₀ : ℝ), (∀ t, HasDerivAt u₀ (u₀' t) t) ∧
      (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) ∧
      Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) ∧
      ∫ t, ⟪u₀ t, v t⟫ = 1 := by
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  obtain ⟨w₀, w₁, hw₀, -, hden⟩ := exists_density_mem_Icc hF hFe hD
  obtain ⟨c, -, hrev⟩ := exists_columnReversed hF ha hFe hM hop hK hK' hadj hκ hKp hKm hsp hsm
    hgp hgm hcs hcol₀ htop hinj
  obtain ⟨s, p, x, hs, hpb, hpx, hx, hpd, hσ, hL1⟩ := hrev (fun _ => 0)
    (fun n j => by simpa only [map_zero] using isBddSmooth_const (0 : Completion (PairFields e)) j)
    0 (fun _ _ => rfl) (-1) 0 (by simp)
  obtain ⟨cq, U, hc', hu, hus, hcw, hfe, hfu⟩ := exists_reversedPairs hD hl hr hs hpb
  have hpd' : ∀ t, HasDerivAt (fun s => (p (-s) : Completion (PairFields e)))
      (Cylinder.movingHessian e F t (p (-t)) + B' (-t) (p (-t) : Completion (PairFields e)) +
        ((0 : PairFields e) : Completion (PairFields e))) t := fun t => by
    simpa only [neg_zero] using hpd t
  have hrow := fun t => testRows_of_adjointPath hD hop (fun t p => hK.apply_coe t p) hadj
    (gf := fun _ => 0) hpd' hc' hcw hu hfe hfu (fun _ => map_zero _) (hZ := hZ.1) t
  -- the function vanishes
  have hzs := reverse_mem_sections hs hpb
  let cc : smoothPaths M := ⟨_, ⟨⟨hzs.1, hzs.2.1⟩, hzs.2.2.1⟩⟩
  have hcc : ∀ t, smoothField e cc t = p (-t) := fun t =>
    toPair_injective (toPair_smoothField cc t)
  have hfst := path_fst_eq_zero_of_orthogonal hF hGd hGc ha hl hr hZ
    (toPair_pathPairFields_mem_sections hF hl hr (c := cc) hzs) fun u hu' =>
      hop.integral_pairInner_eq_zero hF ha hl hr hK hadj
        (by simpa [Completion.coe_zero, Pi.zero_def] using hx) (c := cc) hzs
        (fun t => by rw [hcc, hpx]) hu'
  have hcq : ∀ t, pathPairFields e F cc t = hc'.fieldPath t := fun t => FrameFields.ext' <|
    funext fun y => by rw [hcw, pathPairFields_apply, hcc]; rfl
  have hfun : ∀ t, funProj (hu.fieldPath t) = 0 := fun t => by
    have h0 : funProj (hc'.fieldPath t) = 0 := Subtype.ext <| toPair_injective <| by
      rw [toPair_funProj, ← hcq]
      exact Prod.ext (funext fun y => hfst t y) (by simp)
    refine Subtype.ext <| toPair_injective <| Prod.ext (funext fun y => ?_)
      (by simp [toPair_funProj])
    have h := congrArg (fun q : functionFields e => (toPair (q : PairFields e)).1 y)
      ((hfu t).symm.trans h0)
    simp only [coe_scaleFunctions, toPair_scaleFields] at h
    have hd : density hD t y ≠ 0 := (hw₀.trans_le (hden t y).1).ne'
    simpa [hd] using h
  have hfun' : ∀ t, funProj (hu.timeDeriv.fieldPath t) = 0 := fun t =>
    (hasDerivAt_funProj_fieldPath hu t).unique
      ((hasDerivAt_const t (0 : functionFields e)).congr_of_eventuallyEq (.of_forall hfun))
  refine ⟨fun t => formProj (hu.fieldPath t), fun t => formProj (hu.timeDeriv.fieldPath t),
    √w₁ * (c * (0 + |(-1 : ℝ)|)), hasDerivAt_formProj_fieldPath hu, fun t y => ?_, fun t ψ => ?_,
    squeeze_zero (fun t => norm_nonneg _) (fun t => norm_formProj_le _)
      (tendsto_norm_fieldPath_of_mem_sections hu hus), fun R hR => ?_, ?_⟩
  · have h := (hrow t).2 y
    rw [hfun] at h
    simpa using h
  · have h := (hrow t).1 ψ
    rw [hfun'] at h
    simpa using h
  · have hpc : Continuous fun t => ‖(p (-t) : Completion (PairFields e))‖ :=
      (continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt).norm
    simp only [Completion.norm_coe] at hpc
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_formProj_fieldPath hu t).continuousAt).norm.intervalIntegrable _ _)
      ((hpc.const_mul _).intervalIntegrable _ _) fun t _ =>
        norm_formProj_le_of_scaled hD (fun x => (hden t x).2) (hcw t) (hfe t)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hL1 R hR) (Real.sqrt_nonneg _)
  have hpt : ∀ t, ⟪col₀ t, x (-t)⟫ = -⟪formProj (hu.fieldPath t), v t⟫ := fun t => by
    rw [hcol₀, ← hpx, Completion.inner_coe]
    exact inner_pathPairFields_column (hv t) (hcw t) (hfe t)
  simp only [hpt, integral_neg] at hσ
  linarith

end Column

section Segment

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ}
  {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ) (hσa : ∀ r t, a ≤ |t| → σ (r, t) = π)
  {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ') (hσ'a : ∀ r t, a ≤ |t| → σ' (r, t) = 0)
  {G : ℝ → ℝ → Form M → Form M}
  (hG : ∀ r t X, IsConnection X → G r t X = P.gradient (σ (r, t)) X +
    matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') X)))
  (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {r₀ : ℝ} {B : ℝ → Form M}
  (hB : IsPathSolution e F (G r₀) α β B)
  (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
    (parametrisedLinearization e (fun _ => F) G r₀ B τ u t).2 = (w t).2)
  (hinj : ∀ τ : ℝ, ∀ u ∈ sections e,
    parametrisedLinearization e (fun _ => F) G r₀ B τ u = 0 → τ = 0 ∧ u = 0)
  {K₂ : ℝ} (hD : IsSliceData e F (G r₀) K₂)

include hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg hinj

/-- **Along a segment of coefficients of two families** a transversely cut out solution without
kernel with the parameter has the adjoint solutions and a kernel path pairing to one with the
column, written in the sum of the two families. -/
theorem exists_segmentAdjoint :
    (∃ c, 0 ≤ c ∧ HasTestAdjoint hD hB.1 0 c) ∧
    ∃ (u₀ u₀' : ℝ → formFields e) (c₀ : ℝ), (∀ t, HasDerivAt u₀ (u₀' t) t) ∧
      (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hB.1 t) x⟫ = 0) ∧
      (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hB.1 t) ψ⟫ = 0) ∧
      Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) ∧
      ∫ t in -a..a, ⟪u₀ t, segmentColumn (F := F) hB.1 (fun t =>
        sumElement (fderiv ℝ σ (r₀, t) (1, 0))
          (movedElement e (fderiv ℝ σ' (r₀, t) (1, 0)))) t⟫ = 1 := by
  let η : ℝ → (sumFamily P (movedFamily e P')).Element := fun t =>
    sumElement (fderiv ℝ σ (r₀, t) (1, 0)) (movedElement e (fderiv ℝ σ' (r₀, t) (1, 0)))
  let σ₂ : ℝ → ℝ → (sumFamily P (movedFamily e P')).Element := fun r t =>
    sumElement (σ (r, t)) (movedElement e (σ' (r, t)))
  have hd : ∀ t, HasDerivAt (fun r => σ₂ r t) (η t) r₀ := fun t => hasDerivAt_sumElement_moved
    ((hσ.differentiable (by simp) (r₀, t)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ t)))
    ((hσ'.differentiable (by simp) (r₀, t)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ t)))
  have hG₂ : ∀ r t X, IsConnection X →
      G r t X = (sumFamily P (movedFamily e P')).gradient (σ₂ r t) X :=
    fun r t X hX => (hG r t X hX).trans (gradient_sumElement_moved _ _ hX).symm
  have hη0 : ∀ t, a ≤ |t| → η t = 0 := fun t ht =>
    (hd t).unique ((hasDerivAt_const r₀ (sumElement π (movedElement e (0 : P'.Element))))
      |>.congr_of_eventuallyEq (.of_forall fun r => by simp only [σ₂, hσa r t ht, hσ'a r t ht]))
  have hbd : IsBddPairPath e fun t => (0, B t) := by
    simpa using isBddPairPath_sub_of_ends hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs := parameterColumn_twoSegment_mem_sections hF hσ hσa hσ' hσ'a hG ha hFe r₀ hB.1 hbd
  obtain ⟨B₀, col₀, C, κ, μp, μm, hκ, hB₀, hKp, hKm, hgp, hgm, hop, hcs', hcol₀, htop⟩ :=
    exists_twoSegmentTerm hF hσ hσa hσ' hσ'a hG ha hFe hδ hα hβ hM hB hreg
      (c := ⟨_, ⟨⟨hcs.1, hcs.2.1⟩, hcs.2.2.1⟩⟩) rfl
  obtain ⟨K', B', hK', hadj⟩ := exists_movingPath_adjoint P P' F hF (fun t => σ (r₀, t))
    (fun t => σ' (r₀, t)) hFe hB.1 hB₀
  have hinj' : ∀ τ : ℝ, ∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
      (∀ t, pathLinearization e F (G r₀) B u t +
        τ • parameterColumn e (fun _ => F) G r₀ B t = 0) →
      τ = 0 ∧ u = 0 := fun τ u hu h => by
    obtain ⟨hτ, hu0⟩ := hinj τ u hu (by
      rw [parametrisedLinearization_eq_add]
      exact funext h)
    exact ⟨hτ, Subtype.ext hu0⟩
  refine ⟨exists_columnTestAdjoint hF ha hFe hM hB hop hB₀ hK' hadj hκ hKp hKm
    (adjoint_endTerm hβ.1.1) (adjoint_endTerm hα.1.1) hgp hgm hcs' hcol₀ htop hinj' hD, ?_⟩
  obtain ⟨u₀, u₀', c₀, h1, h2, h3, h4, h5, h6⟩ := exists_columnKernelPath hF ha hFe hM hB hop hB₀
    hK' hadj hκ hKp hKm (adjoint_endTerm hβ.1.1) (adjoint_endTerm hα.1.1) hgp hgm hcs' hcol₀ htop
    hinj' hD (hasChainRule_twoGradient (η := fun t => σ (r₀, t)) (η' := fun t => σ' (r₀, t))
      (hG r₀) F)
    (fun g hg t X hX => twoGradient_gaugeTransform (η := fun t => σ (r₀, t))
      (η' := fun t => σ' (r₀, t)) (hG r₀) hg t hX) (v := segmentColumn (F := F) hB.1 η)
    fun t => congrArg Neg.neg (Prod.ext (mem_formFields.1 (segmentColumn (F := F) hB.1 η t).2).symm
      (funext fun i => funext fun x => deriv_pathField_segment (F := F) hG₂ hB.1 (hd t) i x))
  refine ⟨u₀, u₀', c₀, h1, h2, h3, h4, h5, ?_⟩
  rw [← integral_eq_intervalIntegral_of_forall (by linarith) fun t ht => ?_, h6]
  rw [segmentColumn_eq_zero hB.1 (hη0 t ?_), inner_zero_right]
  by_contra hta
  exact ht (abs_le.1 (not_le.1 hta).le)

end Segment

end FarTopology.InstantonClosed

end
