/-
The almost complex structures of the steps towards the normal form.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.Rescaled
import Canon.Lemmas.EmbeddedContact.Flat.TubeData

/-!
# The structures of the steps towards the normal form

In narrow tubes around closed orbits a linear Reeb flow is replaced by a nearby one.  We bound the
derivatives of the new frame and of its almost complex structure, uniformly in the radius of the
tubes, and show that the linearised structure changes little.

## Main results

* `EmbeddedContact.Flat.exists_forall_fderiv_tubeData_sub_le`: the change of the linearised
  structure.
* `EmbeddedContact.Flat.exists_forall_isTubeChange`: the bounds for one step.
-/

open Complex Filter Topology Set Manifold3 SeibergWitten.VortexSurface
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {B B' : ℝ → ℂ →L[ℝ] ℂ} {δ : ℝ}

/-- The cut-offs are rescalings of each other. -/
theorem cutoff_smul (hδ : 0 < δ) (z : ℂ) : cutoff δ (δ • z) = cutoff 1 z := by
  rw [cutoff, cutoff, norm_smul, Real.norm_of_nonneg hδ.le]
  congr 2
  field_simp

/-- The changed functions are rescalings of each other. -/
theorem narrowed_smul (hδ : 0 < δ) (t : ℝ) (z : ℂ) :
    narrowed δ (quadratic B) (quadratic B') (t, δ • z) =
      δ ^ 2 * narrowed 1 (quadratic B) (quadratic B') (t, z) := by
  change ⟪δ • z, B' t (δ • z)⟫ / 2 + cutoff δ (δ • z) * (⟪δ • z, B t (δ • z)⟫ / 2 -
    ⟪δ • z, B' t (δ • z)⟫ / 2) = δ ^ 2 * (⟪z, B' t z⟫ / 2 + cutoff 1 z * (⟪z, B t z⟫ / 2 -
    ⟪z, B' t z⟫ / 2))
  rw [cutoff_smul hδ]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The gradients of the changed functions are rescalings of each other. -/
theorem gradient_narrowed (hδ : 0 < δ) (t : ℝ) (z : ℂ) :
    gradient (fun w => narrowed δ (quadratic B) (quadratic B') (t, w)) z =
      δ • gradient (fun w => narrowed 1 (quadratic B) (quadratic B') (t, w)) (δ⁻¹ • z) := by
  have h1 : (fun w => narrowed δ (quadratic B) (quadratic B') (t, w)) =
      δ ^ 2 • fun w => narrowed 1 (quadratic B) (quadratic B') (t, δ⁻¹ • w) := funext fun w => by
    rw [Pi.smul_apply, smul_eq_mul, ← narrowed_smul hδ, smul_inv_smul₀ hδ.ne']
  have h2 : fderiv ℝ (fun w => narrowed 1 (quadratic B) (quadratic B') (t, δ⁻¹ • w)) z =
      δ⁻¹ • fderiv ℝ (fun w => narrowed 1 (quadratic B) (quadratic B') (t, w)) (δ⁻¹ • z) :=
    fderiv_comp_smul (f := fun w => narrowed 1 (quadratic B) (quadratic B') (t, w)) δ⁻¹
  rw [h1, gradient, fderiv_const_smul_field, Pi.smul_apply, h2, gradient, smul_smul, map_smul]
  congr 1
  field_simp

/-- The changed functions depend smoothly on parameters. -/
theorem contDiff_narrowed_family {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞
    fun x : (ℝ × ℝ × ℝ) × ℝ × ℂ =>
      narrowed 1 (quadratic fun t => B (x.1.1, t)) (quadratic fun t => B (x.1.2.1, t)) x.2 := by
  have h1 {τ : (ℝ × ℝ × ℝ) × ℝ × ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
      ContDiff ℝ ∞ fun x => ⟪x.2.2, B (τ x, x.2.1) x.2.2⟫ / 2 := by
    have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ × ℂ => x.2.2 := contDiff_snd.snd
    exact (h2.inner ℝ ((hB.comp (hτ.prodMk contDiff_snd.fst)).clm_apply h2)).div_const 2
  have h3 := h1 (τ := fun x => x.1.1) contDiff_fst.fst
  have h4 := h1 (τ := fun x => x.1.2.1) contDiff_fst.snd.fst
  exact h4.add (((contDiff_cutoff 1).comp contDiff_snd.snd).mul (h3.sub h4))

/-- The data of the functions that are given by `B (τ', ·)` for `‖z‖ ≤ 1` and by `B (τ, ·)` for
`‖z‖ ≥ 2`.  The parameters are `τ`, `τ'` and a factor of the first component. -/
def tubeFamily (B : ℝ × ℝ → ℂ →L[ℝ] ℂ) (x : (ℝ × ℝ × ℝ) × ℝ × ℂ) : ℝ × ℂ :=
  let d := tubeData
    (narrowed 1 (quadratic fun t => B (x.1.1, t)) (quadratic fun t => B (x.1.2.1, t))) x.2
  (x.1.2.2 * d.1, d.2)

/-- The data of the changed functions are rescalings of `tubeFamily`. -/
theorem tubeData_narrowed {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hδ : 0 < δ) (τ τ' : ℝ) (p : ℝ × ℂ) :
    tubeData (narrowed δ (quadratic fun t => B (τ, t)) (quadratic fun t => B (τ', t))) p =
      δ • tubeFamily B ((τ, τ', δ), p.1, δ⁻¹ • p.2) := by
  have h1 := narrowed_smul (B := fun t => B (τ, t)) (B' := fun t => B (τ', t)) hδ p.1 (δ⁻¹ • p.2)
  rw [smul_inv_smul₀ hδ.ne'] at h1
  refine Prod.ext ?_ (gradient_narrowed hδ p.1 p.2)
  change ⟪p.2, gradient _ p.2⟫ / 2 - _ = δ * (δ * (⟪δ⁻¹ • p.2, gradient _ (δ⁻¹ • p.2)⟫ / 2 - _))
  rw [gradient_narrowed hδ, h1, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem contDiff_tubeFamily {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (tubeFamily B) := by
  have h1 := contDiff_narrowed_family hB
  have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ × ℂ => gradient (fun w => narrowed 1
      (quadratic fun t => B (x.1.1, t)) (quadratic fun t => B (x.1.2.1, t)) (x.2.1, w)) x.2.2 :=
    (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp (ContDiff.fderiv (m := ∞) (n := ∞)
      (f := fun (x : (ℝ × ℝ × ℝ) × ℝ × ℂ) w => narrowed 1 (quadratic fun t => B (x.1.1, t))
        (quadratic fun t => B (x.1.2.1, t)) (x.2.1, w))
      (h1.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)))
      contDiff_snd.snd (by simp))
  exact (contDiff_fst.snd.snd.mul (((contDiff_snd.snd.inner ℝ h2).div_const 2).sub h1)).prodMk h2

theorem tubeFamily_periodic {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} {T : ℝ}
    (hB : ∀ τ, Function.Periodic (fun t => B (τ, t)) T) (x : (ℝ × ℝ × ℝ) × ℝ × ℂ) :
    tubeFamily B (x + (0, T, 0)) = tubeFamily B x := by
  obtain ⟨s, t, z⟩ := x
  have h1 (τ : ℝ) (w : ℂ) :
      quadratic (fun t => B (τ, t)) (t + T, w) = quadratic (fun t => B (τ, t)) (t, w) :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => ⟪w, A w⟫ / 2) (hB τ t)
  simp only [Prod.mk_add_mk, add_zero, tubeFamily, tubeData, narrowed, h1]

/-- For equal parameters the gradient is linear. -/
theorem tubeFamily_self {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ∀ p v w, ⟪B p v, w⟫ = ⟪v, B p w⟫)
    (τ δ t : ℝ) (z : ℂ) : (tubeFamily B ((τ, τ, δ), t, z)).2 = B (τ, t) z := by
  have h1 (H : ℝ × ℂ → ℝ) : narrowed 1 H H = H := funext fun p => by
    rw [narrowed, sub_self, mul_zero, add_zero]
  change gradient (fun w => narrowed 1 _ _ (t, w)) z = _
  rw [h1]
  exact gradient_quadratic (fun t => hB (τ, t)) t z

/-- **The derivative of the gradient** of the changed functions is near that of the old ones. -/
theorem exists_forall_fderiv_tubeData_sub_le {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    {T : ℝ} (hT : 0 < T) (hp : ∀ τ, Function.Periodic (fun t => B (τ, t)) T)
    (hs : ∀ p v w, ⟪B p v, w⟫ = ⟪v, B p w⟫) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ κ → ∀ δ, 0 < δ → δ ≤ 1 →
      ∀ (p : ℝ × ℂ) (h : ℂ), ‖p.2‖ < 2 * δ →
        ‖(fderiv ℝ (tubeData (narrowed δ (quadratic fun t => B (τ, t))
          (quadratic fun t => B (τ', t)))) p (0, h)).2 - B (τ, p.1) h‖ ≤ η * ‖h‖ := by
  have hf := contDiff_tubeFamily hB
  have hf' := tubeFamily_periodic hp
  let P := ℝ × ℝ × ℝ
  let F (x : P × ℝ × ℂ) : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    ((fderiv ℝ (tubeFamily B) x).comp ((ContinuousLinearMap.inr ℝ P (ℝ × ℂ)).comp (.inr ℝ ℝ ℂ)))
  have hF : Continuous F :=
    continuous_const.clm_comp ((hf.continuous_fderiv (by simp)).clm_comp continuous_const)
  have hF' (x : P × ℝ × ℂ) : F (x + (0, T, 0)) = F x := by
    have h1 : fderiv ℝ (tubeFamily B) (x + (0, T, 0)) = fderiv ℝ (tubeFamily B) x := by
      rw [← fderiv_comp_add_right, funext hf']
    simp only [F, h1]
  have hF0 (τ δ t : ℝ) (z : ℂ) : F ((τ, τ, δ), t, z) = B (τ, t) := by
    have h1 : HasFDerivAt (fun w => (tubeFamily B ((τ, τ, δ), t, w)).2) (F ((τ, τ, δ), t, z)) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp z
        ((hf.differentiable (by simp) _).hasFDerivAt.comp z
          ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (τ, τ, δ) (t, z)).comp z
            (hasFDerivAt_prodMk_right t z)))
    simp only [tubeFamily_self hs] at h1
    exact h1.unique (B (τ, t)).hasFDerivAt
  obtain ⟨κ, hκ, h1⟩ := exists_forall_norm_sub_le hT hF hF'
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) 2 hη
  refine ⟨κ, hκ, fun τ hτ τ' hτ' hττ' δ hδ hδ1 p h hp => ?_⟩
  have h2 : ‖((τ, τ', δ) : P) - (τ, τ, δ)‖ ≤ κ := by
    simpa [Prod.norm_def] using hττ'
  have h3 : ‖δ⁻¹ • p.2‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_comm]
    exact hp.le
  have h4 := h1 (τ, τ', δ) ⟨hτ, hτ', hδ.le, hδ1⟩ (τ, τ, δ) ⟨hτ, hτ, hδ.le, hδ1⟩ h2 p.1 _ h3
  rw [hF0] at h4
  rw [funext (tubeData_narrowed hδ τ τ'),
    (hasFDerivAt_rescaled (hf.differentiable (by simp)) hδ.ne' (τ, τ', δ) p).fderiv]
  refine le_trans (le_of_eq (congrArg norm (congrArg (· - B (τ, p.1) h) ?_)))
    ((F ((τ, τ', δ), p.1, δ⁻¹ • p.2) - B (τ, p.1)).le_of_opNorm_le h4 h)
  refine congrArg (fun q => (fderiv ℝ (tubeFamily B) ((τ, τ', δ), p.1, δ⁻¹ • p.2) q).2) ?_
  exact Prod.ext rfl (Prod.ext (smul_zero δ) rfl)

/-- The changed functions have the old data off the tube. -/
theorem tubeData_narrowed_eq {H K : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) {δ : ℝ}
    (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 2 * δ ≤ ‖p.2‖) :
    tubeData (narrowed δ H K) p = tubeData H p := by
  have h1 : fderiv ℝ (cutoff δ) p.2 = 0 := IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun z =>
    (Real.smoothTransition.le_one _).trans_eq (cutoff_eq_one hδ hp).symm)
  have h2 {G : ℝ × ℂ → ℝ} (hG : ContDiff ℝ ∞ G) : HasFDerivAt (fun w => G (p.1, w)) _ p.2 :=
    ((hG.comp (contDiff_prodMk_right p.1)).differentiable (by simp) p.2).hasFDerivAt
  have h3 := (h2 hK).add ((((contDiff_cutoff δ).differentiable (by simp)) p.2).hasFDerivAt.mul
    ((h2 hH).sub (h2 hK)))
  have h4 : gradient (fun w => narrowed δ H K (p.1, w)) p.2 =
      gradient (fun w => H (p.1, w)) p.2 := by
    rw [gradient, gradient]
    refine congrArg _ (h3.fderiv.trans ?_)
    rw [h1, cutoff_eq_one hδ hp, one_smul, smul_zero, add_zero]
    exact add_sub_cancel _ _
  rw [tubeData, tubeData, h4, narrowed_eq hδ hp]

/-- The derivative of the gradient of a quadratic function. -/
theorem fderiv_tubeData_quadratic {B : ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    (hs : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) (t : ℝ) (z h : ℂ) :
    (fderiv ℝ (tubeData (quadratic B)) (t, z) (0, h)).2 = B t h := by
  have h1 : HasFDerivAt (fun w => (tubeData (quadratic B) (t, w)).2) _ z :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp z
      (((contDiff_tubeData (contDiff_quadratic hB)).differentiable (by simp) _).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right t z))
  simp only [tubeData, gradient_quadratic hs] at h1
  exact DFunLike.congr_fun (h1.unique (B t).hasFDerivAt) h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} [Finite ι] {T : ι → ℝ}
  {Ψ : ι → ℝ × ℂ → M}

/-- **The structures of one step** towards the normal form. -/
theorem exists_forall_isTubeChange (hT : ∀ i, 0 < T i) {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (h : ∀ i τ, IsNondegenerateLoop (T i) fun t => B i (τ, t)) :
    ∃ C, ∀ η > 0, ∃ κ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ κ →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v v' : M → Fin 3 → ℝ)
        (ρ : ι → ℝ),
      IsReebFrame o he α v → IsReebFrame o he' α' v' → (∀ i, 2 * δ < ρ i) →
      (∀ i, IsFramedTube e α (T i) (ρ i) (Ψ i) (quadratic fun t => B i (τ, t))) →
      (∀ i, IsFramedTube e' α' (T i) (ρ i) (Ψ i)
        (narrowed δ (quadratic fun t => B i (τ, t)) (quadratic fun t => B i (τ', t)))) →
      (∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}) →
        (∀ k, e' k x = e k x) ∧ α' x = α x ∧ v' x = v x) →
      IsTubeChange Ψ C η (2 * δ) (leftMul he v) (leftMul he' v') ∧
        IsFrameChange Ψ C (2 * δ) e e' α α' v v' := by
  have hd : ∀ᶠ d : ℝ × ℂ in 𝓝 0, 1 + d.1 ≠ 0 :=
    (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
  obtain ⟨r₁, hr₁, hΦ₁⟩ := exists_hasTubeBounds_comp
    (Φ := fun d : ℝ × ℂ => (1 + d.1)⁻¹ • ((1 : ℝ), I * d.2)) (w := 0)
    (hd.mono fun d hd => contDiffAt_reebField hd)
  obtain ⟨r₂, hr₂, hΦ₂⟩ := exists_hasTubeBounds_comp
    (Φ := fun d : ℝ × ℂ => reebStructure ((1 + d.1)⁻¹ • ((1 : ℝ), I * d.2))) (w := 0)
    (hd.mono fun d hd => contDiffAt_reebStructure hd)
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose N hN hN' using fun i => exists_hasTubeBounds_rescaled (hT i) (contDiff_tubeFamily (hB i))
    (tubeFamily_periodic fun τ => (h i τ).periodic) hS
  choose C₁ hC₁ using fun i => hΦ₁ (N i)
  choose C₂ hC₂ using fun i => hΦ₂ (N i)
  choose D hD hD' using fun i => exists_forall_norm_le (f := fun x : ℝ × ℝ × ℂ => B i (x.1, x.2.1))
    (hT i) ((hB i).continuous.comp (continuous_fst.prodMk continuous_snd.fst))
    (fun x => by simpa using (h i x.1).periodic x.2.1) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) 0
  obtain ⟨C, hC⟩ := (finite_range fun i => 1 + |C₁ i| + |C₂ i| + D i).bddAbove
  replace hC (i : ι) : 1 + |C₁ i| + |C₂ i| + D i ≤ C := hC (mem_range_self i)
  refine ⟨C, fun η hη => ?_⟩
  choose κ hκ hκ' using fun i => exists_forall_fderiv_tubeData_sub_le (hB i) (hT i)
    (fun τ => (h i τ).periodic) (fun p => (h i p.1).inner_right p.2) hη
  obtain ⟨κ₀, h1, hκ₀⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hκ i)).and
    (self_mem_nhdsWithin (α := ℝ))).exists
  refine ⟨κ₀, hκ₀, fun τ hτ τ' hτ' hττ' => ?_⟩
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, N i * δ < min r₁ r₂ := eventually_all.2 fun i => by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hr₁ hr₂) (hN i))] with δ hδ
    rw [mul_comm]
    exact (lt_div_iff₀ (hN i)).1 hδ.2
  filter_upwards [h2, Ioc_mem_nhdsGT one_pos] with δ hδN hδ e e' he he' α α' v v' ρ hR hR' hρ hΨ hΨ'
    hoff
  have hs : (τ, τ', δ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hτ, hτ', hδ.1.le, hδ.2⟩
  let K (i : ι) := narrowed δ (quadratic fun t => B i (τ, t)) (quadratic fun t => B i (τ', t))
  have hb (i : ι) : HasTubeBounds (N i) (2 * δ) {δ} (tubeData (K i)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * δ → ‖tubeData (K i) p‖ ≤ N i * δ := by
    have h3 := hN' i _ hs δ hδ.1 hδ.2
    simp only [← tubeData_narrowed hδ.1] at h3
    exact h3
  have hq (i : ι) (τ : ℝ) := contDiff_quadratic (h i τ).contDiff
  have heq (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < 2 * δ}) :
      (∀ k, e' k x = e k x) ∧ α' x = α x ∧ v' x = v x := by
    by_cases hx' : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}
    · obtain ⟨i, p, hp, rfl⟩ := hx'
      have hp' : 2 * δ ≤ ‖p.2‖ := not_lt.1 fun h => hx i ⟨p, h, rfl⟩
      exact (hΨ i).eq_of_tubeData_eq hR hR' (hΨ' i) (lt_of_le_of_lt hp (hρ i))
        (tubeData_narrowed_eq (hq i τ) (hq i τ') hδ.1 hp') (narrowed_eq hδ.1 hp')
    · exact hoff x (not_exists.1 hx')
  have h0 {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {i : ι} {H : ℝ × ℂ → ℝ}
      (h : IsContactTube α (T i) (ρ i) (Ψ i) H) (t : ℝ) : tubeData H (t, 0) = 0 := by
    rw [tubeData, gradient_axis h.contDiff (h.fderiv_zero t), h.apply_zero]
    simp
  have haxis (i : ι) (t : ℝ) := (hΨ i).eq_of_tubeData_eq hR hR' (hΨ' i) ((hΨ i).norm_axis_lt t)
    ((h0 (hΨ' i).toIsContactTube t).trans (h0 (hΨ i).toIsContactTube t).symm)
    (((hΨ' i).apply_zero t).trans ((hΨ i).apply_zero t).symm)
  have hsmall (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < 2 * δ) : ‖tubeData (K i) p - 0‖ < min r₁ r₂ := by
    rw [sub_zero]
    exact ((hb i).2 p hp).trans_lt (hδN i)
  have hpos : ∀ s ∈ ({δ} : Finset ℝ), 0 < s := by simpa using hδ.1
  have hC' (i : ι) : 1 ≤ C ∧ C₁ i ≤ C ∧ C₂ i ≤ C ∧ D i ≤ C := by
    have h3 := hC i
    have h4 := hD i
    have h5 := le_abs_self (C₁ i)
    have h6 := le_abs_self (C₂ i)
    have h7 := abs_nonneg (C₁ i)
    have h8 := abs_nonneg (C₂ i)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨⟨fun x hx => leftMul_congr (heq x hx).1 (heq x hx).2.2, fun i t =>
    leftMul_congr (haxis i t).1 (haxis i t).2.2, fun i p hp => ?_, fun i p w hp => ?_⟩,
    ⟨fun x hx => ⟨(heq x hx).2.1, (heq x hx).2.2, (heq x hx).1⟩, fun i => ?_, fun i p hp w => ?_⟩⟩
  · have h3 := (hC₂ i (2 * δ) {δ} (tubeData (K i)) hpos (hb i).1 fun p hp =>
      (hsmall i p hp).trans_le (min_le_right _ _)).congr (g := tubeStructure (leftMul he' v') (Ψ i))
      fun q hq => tubeStructure_leftMul_eq hR' (hΨ' i) (hq.trans (hρ i))
    exact (h3 p hp).2.1.trans (hC' i).2.2.1
  · rw [fderiv_tubeStructure_leftMul hR' (hΨ' i) (hp.trans (hρ i)), fderiv_tubeStructure_leftMul hR
      (hΨ i) ((hΨ i).norm_axis_lt p.1), fderiv_tubeData_quadratic (h i τ).contDiff
      (h i τ).inner_right]
    exact hκ' i τ hτ τ' hτ' (hττ'.trans (h1 i).2) δ hδ.1 hδ.2 p w hp
  · refine ⟨![reebField (K i), fun _ => (0, 1), fun _ => (0, I)], {δ}, by simpa using (hC' i).1,
      hpos, fun t => ⟨?_, rfl, rfl⟩, fun k p hp => ?_, fun k => ?_, ?_, ?_⟩
    · change reebField (K i) (t, 0) = _
      rw [reebField_eq_smul, h0 (hΨ' i).toIsContactTube]
      simp
    · have hp' := hp.trans (hρ i)
      fin_cases k
      exacts [(hΨ' i).frame_zero p hp', (hΨ' i).frame_one p hp', (hΨ' i).frame_two p hp']
    · have hc (v : ℝ × ℂ) : HasTubeBounds C (2 * δ) {δ} fun _ => v :=
        (hasTubeBounds_const_add hpos v 0 (by simpa using zero_le_one.trans (hC' i).1)).congr
          fun p _ => (add_zero v).symm
      fin_cases k
      · exact ((hC₁ i (2 * δ) {δ} (tubeData (K i)) hpos (hb i).1 fun p hp =>
          (hsmall i p hp).trans_le (min_le_left _ _)).congr fun q _ =>
            reebField_eq_smul (K i) q).mono hpos (hC' i).2.1
      exacts [hc _, hc _]
    · refine (hasTubeBounds_const_add hpos ![1, 0, 0] 0 (by
        simpa using zero_le_one.trans (hC' i).1)).congr fun p hp => ?_
      have hp' := hp.trans (hρ i)
      exact ((hΨ' i).field_eq hR' hp' (one_add_tubeData (K i) p ▸
        (hΨ' i).tubeData_ne he' hp')).trans (add_zero _).symm
    · let A : ℝ × ℂ →L[ℝ] Fin 3 → ℝ := .pi ![0, (-1 / 2 : ℝ) • imCLM.comp (.snd ℝ ℝ ℂ),
        (1 / 2 : ℝ) • reCLM.comp (.snd ℝ ℝ ℂ)]
      have hA : ‖A‖ ≤ 1 := by
        refine A.opNorm_le_bound zero_le_one fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2
          fun k => ?_
        have h3 := (abs_im_le_norm p.2).trans (norm_snd_le p)
        have h4 := (abs_re_le_norm p.2).trans (norm_snd_le p)
        have h5 := norm_nonneg p
        fin_cases k <;> simp [A] <;> linarith
      refine (hasTubeBounds_const_add hpos ![1, 0, 0] A (hA.trans (hC' i).1)).congr fun p hp => ?_
      rw [(hΨ' i).form_frame he' (hp.trans (hρ i))]
      funext k
      fin_cases k <;> simp [A] <;> ring
  · have hp' := hp.trans (hρ i)
    rw [(hΨ' i).form_apply p w hp', (hΨ i).form_apply p w hp']
    have h3 (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : |quadratic (fun t => B i (τ, t)) p| ≤
        D i * ‖p.2‖ ^ 2 / 2 := by
      have h4 := (B i (τ, p.1)).le_of_opNorm_le (hD' i τ hτ p.1 0 norm_zero.le) p.2
      have h5 := (abs_real_inner_le_norm p.2 (B i (τ, p.1) p.2)).trans
        (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
      rw [quadratic, abs_div, abs_two]
      linarith
    have hDi := hD i
    have h4 : 1 - cutoff δ p.2 ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
    have h5 : 0 ≤ 1 - cutoff δ p.2 := sub_nonneg.2 (Real.smoothTransition.le_one _)
    have h6 := (abs_sub _ _).trans (add_le_add (h3 τ hτ) (h3 τ' hτ'))
    calc _ = |(1 - cutoff δ p.2) * (quadratic (fun t => B i (τ, t)) p -
          quadratic (fun t => B i (τ', t)) p) * w.1| := by
          rw [narrowed, cutoff]
          ring_nf
      _ ≤ 1 * (D i * ‖p.2‖ ^ 2 / 2 + D i * ‖p.2‖ ^ 2 / 2) * ‖w‖ := by
          rw [abs_mul, abs_mul, abs_of_nonneg h5]
          gcongr
          exact norm_fst_le w
      _ = D i * ‖p.2‖ ^ 2 * ‖w‖ := by ring
      _ ≤ _ := by
          gcongr
          exact (hC' i).2.2.2

end EmbeddedContact.Flat
