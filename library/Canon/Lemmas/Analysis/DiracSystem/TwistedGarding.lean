/-
The a priori inequality of a system of Dirac type twisted by an arbitrary potential.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet

/-!
# Systems of Dirac type twisted by a potential

Let `J` be a skew operator commuting with the coefficients `a i` of a system of Dirac type, and
`α i` real potentials.  With `P i u = ∂ᵢ u + α i J u` the square of the norm of `∑ a i (P i u)`
is, after integration by parts, the positive form of the symbol in the `P i u`, the pairing
`-∑ ∂ᵢ (α j) ⟪a i u, a j J u⟫` with the curvature of the potential, and a term with one derivative
whose coefficients do not involve `α`.  So the inequality of Gårding holds with constants
independent of the potential.  In dimension four the twisted derivatives bound the norm in `L⁴`.

## Main results

* `DiracSystem.exists_twisted_le`, `DiracSystem.exists_twisted_le_on`: the inequality.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {J : F →L[ℝ] F}

/-- The derivative of `u` along the `i`-th vector, twisted by the potential `α`. -/
def twistDeriv (v : ι → E) (J : F →L[ℝ] F) (α : ι → E → ℝ) (u : E → F) (i : ι) (x : E) : F :=
  fderiv ℝ u x (v i) + α i x • J (u x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- The twisted derivative is continuous. -/
theorem continuous_twistDeriv {v : ι → E} {α : ι → E → ℝ} (hα : ∀ i, Continuous (α i))
    {u : E → F} (hu : ContDiff ℝ 1 u) (i : ι) : Continuous (twistDeriv v J α u i) :=
  ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    ((hα i).smul (J.continuous.comp hu.continuous))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
/-- Outside the support of `u` its twisted derivative vanishes. -/
theorem twistDeriv_eq_zero {v : ι → E} {α : ι → E → ℝ} {u : E → F} {x : E}
    (hx : x ∉ tsupport u) (i : ι) : twistDeriv v J α u i x = 0 := by
  simp [twistDeriv, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- The symmetric second order part of the twisted derivatives. -/
def twistSecond (v : ι → E) (J : F →L[ℝ] F) (α : ι → E → ℝ) (u : E → F) (i j : ι) (x : E) : F :=
  fderiv ℝ (fun y => fderiv ℝ u y (v j)) x (v i) + α j x • J (fderiv ℝ u x (v i)) +
    α i x • J (fderiv ℝ u x (v j)) + (α i x * α j x) • J (J (u x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
/-- The second order part is symmetric. -/
theorem twistSecond_symm {v : ι → E} {α : ι → E → ℝ} {u : E → F} (hu : ContDiff ℝ 2 u) (i j : ι)
    (x : E) : twistSecond v J α u i j x = twistSecond v J α u j i x := by
  have hf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have e : ∀ k l, fderiv ℝ (fun y => fderiv ℝ u y (v k)) x (v l) =
      fderiv ℝ (fderiv ℝ u) x (v l) (v k) := fun k l => by
    simp [fderiv_clm_apply hf (differentiableAt_const _)]
  simp only [twistSecond, e]
  rw [(hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (v i) (v j), mul_comm (α i x)]
  abel

omit [Fintype ι] in
/-- Integration by parts in the pairing of two twisted derivatives through an operator that
commutes with `J`. -/
theorem integral_inner_twistDeriv (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫) {v : ι → E}
    {α : ι → E → ℝ} (hα : ∀ i, ContDiff ℝ 1 (α i)) {u : E → F} (hu : ContDiff ℝ 2 u)
    (hs : HasCompactSupport u) {B : E → F →L[ℝ] F} (hB : ContDiff ℝ 1 B)
    (hBJ : ∀ x p, J (B x p) = B x (J p)) (i j : ι) :
    ∫ x, ⟪twistDeriv v J α u i x, B x (twistDeriv v J α u j x)⟫ ∂μ =
      -(∫ x, ⟪u x, fderiv ℝ B x (v i) (twistDeriv v J α u j x)⟫ ∂μ) -
        (∫ x, ⟪u x, B x (twistSecond v J α u i j x)⟫ ∂μ) -
        ∫ x, fderiv ℝ (α j) x (v i) * ⟪u x, B x (J (u x))⟫ ∂μ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hD : ∀ k, ContDiff ℝ 1 fun y => fderiv ℝ u y (v k) := fun k =>
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  set P := twistDeriv v J α u with hP
  have hPc : ∀ k, ContDiff ℝ 1 (P k) := fun k => (hD k).add ((hα k).smul (J.contDiff.comp hu1))
  have hint : ∀ {h : E → ℝ}, Continuous h → (∀ x, x ∉ tsupport u → h x = 0) → Integrable h μ :=
    fun {h} hc h0 => hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hs h0)
  have hu0 : ∀ x, x ∉ tsupport u → u x = 0 := fun x => image_eq_zero_of_notMem_tsupport
  have hP' : ∀ x, fderiv ℝ (P j) x (v i) = fderiv ℝ (fun y => fderiv ℝ u y (v j)) x (v i) +
      fderiv ℝ (α j) x (v i) • J (u x) + α j x • J (fderiv ℝ u x (v i)) := by
    intro x
    have h := (((hD j).differentiable one_ne_zero x).hasFDerivAt.add
      (((hα j).differentiable one_ne_zero x).hasFDerivAt.smul
        (J.hasFDerivAt.comp x (hu1.differentiable one_ne_zero x).hasFDerivAt))).fderiv
    change fderiv ℝ (P j) x = _ at h
    rw [h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply]
    abel
  have hpt : ∀ x, ⟪P i x, B x (P j x)⟫ =
      ⟪fderiv ℝ u x (v i), B x (P j x)⟫ + ⟪u x, B x (fderiv ℝ (P j) x (v i))⟫ -
        ⟪u x, B x (twistSecond v J α u i j x)⟫ -
        fderiv ℝ (α j) x (v i) * ⟪u x, B x (J (u x))⟫ := by
    intro x
    rw [show P i x = fderiv ℝ u x (v i) + α i x • J (u x) from rfl, inner_add_left,
      real_inner_smul_left, hJ, hBJ, hP']
    simp only [twistSecond, hP, twistDeriv, map_add, map_smul, inner_add_right,
      real_inner_smul_right]
    ring
  have cB : Continuous B := hB.continuous
  have cP : Continuous (P j) := (hPc j).continuous
  have cdP : Continuous fun x => fderiv ℝ (P j) x (v i) :=
    ((hPc j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cs : Continuous (twistSecond v J α u i j) :=
    ((((hD j).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hα j).continuous.smul (J.continuous.comp (hD i).continuous))).add
      ((hα i).continuous.smul (J.continuous.comp (hD j).continuous)) |>.add
      (((hα i).continuous.mul (hα j).continuous).smul
        (J.continuous.comp (J.continuous.comp hu.continuous)))
  have i1 : Integrable (fun x => ⟪fderiv ℝ u x (v i), B x (P j x)⟫) μ :=
    hint ((hD i).continuous.inner (cB.clm_apply cP)) fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ hx]
  have i2 : Integrable (fun x => ⟪u x, B x (fderiv ℝ (P j) x (v i))⟫) μ :=
    hint (hu.continuous.inner (cB.clm_apply cdP)) fun x hx => by simp [hu0 x hx]
  have i3 : Integrable (fun x => ⟪u x, B x (twistSecond v J α u i j x)⟫) μ :=
    hint (hu.continuous.inner (cB.clm_apply cs)) fun x hx => by simp [hu0 x hx]
  have i4 : Integrable (fun x => fderiv ℝ (α j) x (v i) * ⟪u x, B x (J (u x))⟫) μ :=
    hint ((((hα j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hu.continuous.inner (cB.clm_apply (J.continuous.comp hu.continuous))))
      fun x hx => by simp [hu0 x hx]
  have i5 : Integrable (fun x => ⟪u x, fderiv ℝ B x (v i) (P j x)⟫) μ :=
    hint (hu.continuous.inner
      (((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply cP))
      fun x hx => by simp [hu0 x hx]
  have hibp := integral_inner_fderiv_eq (μ := μ) hu1 (hPc j) hB hs (v i)
  rw [integral_add i5 i2] at hibp
  simp only [hpt]
  have i12 : Integrable (fun x =>
      ⟪fderiv ℝ u x (v i), B x (P j x)⟫ + ⟪u x, B x (fderiv ℝ (P j) x (v i))⟫) μ := i1.add i2
  have i123 : Integrable (fun x => ⟪fderiv ℝ u x (v i), B x (P j x)⟫ +
      ⟪u x, B x (fderiv ℝ (P j) x (v i))⟫ - ⟪u x, B x (twistSecond v J α u i j x)⟫) μ :=
    i12.sub i3
  rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2, hibp]
  ring

/-- The a priori inequality of a system of Dirac type twisted by a potential, for functions
supported in a compact set: the constant does not depend on the potential. -/
theorem exists_twisted_le {K : Set E} (hK : IsCompact K) (v : ι → E)
    {a : ι → E → F →L[ℝ] F} {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫) (hcomm : ∀ i x p, a i x (J p) = J (a i x p))
    (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ι → E → ℝ, (∀ i, ContDiff ℝ 1 (α i)) →
      ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      c / 2 * ∑ i, ∫ x, ‖twistDeriv v J α u i x‖ ^ 2 ∂μ -
          ∫ x, ∑ i, ∑ j, fderiv ℝ (α j) x (v i) * ⟪a i x (u x), a j x (J (u x))⟫ ∂μ ≤
        ∫ x, ‖∑ i, a i x (twistDeriv v J α u i x)‖ ^ 2 ∂μ + C * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hBJ : ∀ i j x p, J (B i j x p) = B i j x (J p) := fun i j x p => by
    refine ext_inner_left ℝ fun q => ?_
    calc ⟪q, J (B i j x p)⟫ = -⟪J q, B i j x p⟫ := by rw [hJ, neg_neg]
      _ = -⟪J (a i x q), a j x p⟫ := by rw [← hab, hcomm]
      _ = ⟪a i x q, J (a j x p)⟫ := by rw [hJ, neg_neg]
      _ = ⟪q, B i j x (J p)⟫ := by rw [← hcomm, hab]
  set R : ι → E → ℝ := fun j x =>
    ∑ i, (|fderiv ℝ (G i j) x (v i)| + ‖fderiv ℝ (B i j) x (v i)‖) with hR
  have cR : Continuous fun x => ∑ j, R j x ^ 2 := by
    refine continuous_finsetSum _ fun j _ => (continuous_finsetSum _ fun i _ => ?_).pow 2
    exact (((hG i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.add
      (((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn cR.continuousOn
  refine ⟨max M 0 / (2 * c), div_nonneg (le_max_right _ _) (by positivity),
    fun α hα u hu husupp => ?_⟩
  have hs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport u).trans husupp)
  set P := twistDeriv v J α u with hP
  have cP : ∀ j, Continuous (P j) :=
    continuous_twistDeriv (fun i => (hα i).continuous) (hu.of_le one_le_two)
  have hz : ∀ x, x ∉ K → u x = 0 ∧ ∀ j, P j x = 0 := fun x hx =>
    have hx' : x ∉ tsupport u := fun h => hx (husupp h)
    ⟨image_eq_zero_of_notMem_tsupport hx', twistDeriv_eq_zero hx'⟩
  have hint : ∀ {h : E → ℝ}, Continuous h → (∀ x, x ∉ K → h x = 0) → Integrable h μ :=
    fun hc h0 => hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have iP : ∀ i, Integrable (fun x => ‖P i x‖ ^ 2) μ := fun i =>
    hint ((cP i).norm.pow 2) fun x hx => by simp [(hz x hx).2]
  have iu : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    hint (hu.continuous.norm.pow 2) fun x hx => by simp [(hz x hx).1]
  have cdB : ∀ i j, Continuous fun x => fderiv ℝ (B i j) x (v i) (P j x) := fun i j =>
    (((hB i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply (cP j)
  have cdG : ∀ i j, Continuous fun x => fderiv ℝ (G i j) x (v i) := fun i j =>
    ((hG i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have iGP : ∀ i j, Integrable (fun x => G i j x * ⟪P i x, P j x⟫) μ := fun i j =>
    hint ((hG i j).continuous.mul ((cP i).inner (cP j))) fun x hx => by simp [(hz x hx).2]
  have iBP : ∀ i j, Integrable (fun x => ⟪P i x, B i j x (P j x)⟫) μ := fun i j =>
    hint ((cP i).inner ((hB i j).continuous.clm_apply (cP j))) fun x hx => by
      simp [(hz x hx).2]
  have idB : ∀ i j, Integrable (fun x => ⟪u x, fderiv ℝ (B i j) x (v i) (P j x)⟫) μ :=
    fun i j => hint (hu.continuous.inner (cdB i j)) fun x hx => by simp [(hz x hx).1]
  have idG : ∀ i j, Integrable (fun x => fderiv ℝ (G i j) x (v i) * ⟪u x, P j x⟫) μ :=
    fun i j => hint ((cdG i j).mul (hu.continuous.inner (cP j))) fun x hx => by
      simp [(hz x hx).1]
  have iα : ∀ i j, Integrable
      (fun x => fderiv ℝ (α j) x (v i) * ⟪u x, B i j x (J (u x))⟫) μ := fun i j =>
    hint ((((hα j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hu.continuous.inner ((hB i j).continuous.clm_apply (J.continuous.comp hu.continuous))))
      fun x hx => by simp [(hz x hx).1]
  have hskew : ∀ x, ⟪u x, J (u x)⟫ = 0 := fun x => by
    have := hJ (u x) (u x)
    rw [real_inner_comm (u x) (J (u x))] at this
    linarith
  have hibpB : ∀ i j, ∫ x, ⟪P i x, B i j x (P j x)⟫ ∂μ =
      -(∫ x, ⟪u x, fderiv ℝ (B i j) x (v i) (P j x)⟫ ∂μ) -
        (∫ x, ⟪u x, B i j x (twistSecond v J α u i j x)⟫ ∂μ) -
        ∫ x, fderiv ℝ (α j) x (v i) * ⟪u x, B i j x (J (u x))⟫ ∂μ := fun i j =>
    integral_inner_twistDeriv hJ hα hu hs (hB i j) (hBJ i j) i j
  have hibpG : ∀ i j, ∫ x, G i j x * ⟪P i x, P j x⟫ ∂μ =
      -(∫ x, fderiv ℝ (G i j) x (v i) * ⟪u x, P j x⟫ ∂μ) -
        ∫ x, G i j x * ⟪u x, twistSecond v J α u i j x⟫ ∂μ := fun i j => by
    have hGid : ContDiff ℝ 1 fun x => G i j x • ContinuousLinearMap.id ℝ F :=
      (hG i j).smul contDiff_const
    have hd : ∀ x, fderiv ℝ (fun x => G i j x • ContinuousLinearMap.id ℝ F) x (v i) =
        fderiv ℝ (G i j) x (v i) • ContinuousLinearMap.id ℝ F := fun x => by
      exact DFunLike.congr_fun (((hG i j).differentiable one_ne_zero x).hasFDerivAt.smul_const
        (ContinuousLinearMap.id ℝ F)).fderiv (v i)
    have h := integral_inner_twistDeriv (μ := μ) hJ (v := v) hα hu hs hGid
      (fun x p => by simp) i j
    simpa [hd, real_inner_smul_right, hskew] using h
  have hsecond : (∑ i, ∑ j, ∫ x, ⟪u x, B i j x (twistSecond v J α u i j x)⟫ ∂μ) =
      ∑ i, ∑ j, ∫ x, G i j x * ⟪u x, twistSecond v J α u i j x⟫ ∂μ := by
    have cs : ∀ i j, Continuous (twistSecond v J α u i j) := fun i j =>
      (((((hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).add
        ((hα j).continuous.smul (J.continuous.comp ((hu.continuous_fderiv two_ne_zero).clm_apply
          continuous_const)))).add ((hα i).continuous.smul (J.continuous.comp
          ((hu.continuous_fderiv two_ne_zero).clm_apply continuous_const))) |>.add
        (((hα i).continuous.mul (hα j).continuous).smul
          (J.continuous.comp (J.continuous.comp hu.continuous)))
    have i1 : ∀ i j, Integrable (fun x => ⟪u x, B i j x (twistSecond v J α u i j x)⟫) μ :=
      fun i j => hint (hu.continuous.inner ((hB i j).continuous.clm_apply (cs i j)))
        fun x hx => by simp [(hz x hx).1]
    have i2 : ∀ i j, Integrable (fun x => G i j x * ⟪u x, twistSecond v J α u i j x⟫) μ :=
      fun i j => hint ((hG i j).continuous.mul (hu.continuous.inner (cs i j)))
        fun x hx => by simp [(hz x hx).1]
    simp_rw [← integral_finsetSum _ fun j _ => i1 _ j, ← integral_finsetSum _ fun j _ => i2 _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp only [← inner_smul_right, ← inner_sum]
    exact congrArg _ (sum_sum_apply_symm (fun i j => hBG i j x)
      fun i j => twistSecond_symm hu i j x)
  set T : E → ℝ := fun x => ∑ i, ∑ j, (fderiv ℝ (G i j) x (v i) * ⟪u x, P j x⟫ -
    ⟪u x, fderiv ℝ (B i j) x (v i) (P j x)⟫) with hT
  set Φ : E → ℝ := fun x =>
    ∑ i, ∑ j, fderiv ℝ (α j) x (v i) * ⟪a i x (u x), a j x (J (u x))⟫ with hΦ
  set Z : E → ℝ := fun x => ∑ i, ∑ j, G i j x * ⟪P i x, P j x⟫ with hZ
  have iZ : Integrable Z μ := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => iGP i j
  have iT : Integrable T μ := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (idG i j).sub' (idB i j)
  have hlhs : ∀ x, ‖∑ i, a i x (P i x)‖ ^ 2 = ∑ i, ∑ j, ⟪P i x, B i j x (P j x)⟫ := fun x => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, hab]
  have hid : ∫ x, ‖∑ i, a i x (P i x)‖ ^ 2 ∂μ = ∫ x, Z x ∂μ + ∫ x, T x ∂μ - ∫ x, Φ x ∂μ := by
    simp only [hlhs, hZ, hT, hΦ, hab]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iBP i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iGP i j,
      integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (idG i j).sub' (idB i j),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iα i j]
    simp_rw [integral_finsetSum _ fun j _ => iBP _ j, integral_finsetSum _ fun j _ => iGP _ j,
      integral_finsetSum _ fun j _ => iα _ j]
    rw [Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ fun j _ => (idG i j).sub' (idB i j)]
    simp_rw [integral_sub (idG _ _) (idB _ _), hibpB, hibpG, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    linarith [hsecond]
  have hpt : ∀ x, c / 2 * ∑ i, ‖P i x‖ ^ 2 ≤ Z x + T x + max M 0 / (2 * c) * ‖u x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    · have h1 := hpos x hx fun i => P i x
      have h2 : -(∑ j, R j x * (‖u x‖ * ‖P j x‖)) ≤ T x := by
        rw [hT, ← Finset.sum_neg_distrib]
        simp only
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hR, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have e1 : |fderiv ℝ (G i j) x (v i) * ⟪u x, P j x⟫| ≤
            |fderiv ℝ (G i j) x (v i)| * (‖u x‖ * ‖P j x‖) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        have e2 : |⟪u x, fderiv ℝ (B i j) x (v i) (P j x)⟫| ≤
            ‖fderiv ℝ (B i j) x (v i)‖ * (‖u x‖ * ‖P j x‖) :=
          (abs_real_inner_le_norm _ _).trans <| le_of_le_of_eq
            (mul_le_mul_of_nonneg_left ((fderiv ℝ (B i j) x (v i)).le_opNorm _) (norm_nonneg _))
            (by ring)
        rw [add_mul]
        linarith [neg_le_of_abs_le e1, le_abs_self ⟪u x, fderiv ℝ (B i j) x (v i) (P j x)⟫]
      have h3 : ∑ j, R j x * (‖u x‖ * ‖P j x‖) ≤
          c / 2 * ∑ j, ‖P j x‖ ^ 2 + (∑ j, R j x ^ 2) / (2 * c) * ‖u x‖ ^ 2 := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have key : 0 ≤ (c * ‖P j x‖ - R j x * ‖u x‖) ^ 2 / (2 * c) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have e : (c * ‖P j x‖ - R j x * ‖u x‖) ^ 2 / (2 * c) =
            c / 2 * ‖P j x‖ ^ 2 + R j x ^ 2 / (2 * c) * ‖u x‖ ^ 2 -
              R j x * (‖u x‖ * ‖P j x‖) := by
          field_simp
          ring
        linarith
      have h4 : (∑ j, R j x ^ 2) / (2 * c) * ‖u x‖ ^ 2 ≤ max M 0 / (2 * c) * ‖u x‖ ^ 2 := by
        gcongr
        exact ((le_abs_self _).trans (hM x hx)).trans (le_max_left _ _)
      simp only [hZ]
      linarith
    · simp [hZ, hT, (hz x hx).1, (hz x hx).2]
  have key := integral_mono ((integrable_finsetSum _ fun i _ => iP i).const_mul (c / 2))
    ((iZ.add iT).add (iu.const_mul (max M 0 / (2 * c)))) hpt
  simp only [Pi.add_apply] at key
  rw [integral_add (f := fun x => Z x + T x) (iZ.add iT) (iu.const_mul _), integral_add iZ iT,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => iP i] at key
  rw [hid]
  linarith

variable [FiniteDimensional ℝ F]

/-- The twisted a priori inequality for a system with smooth coefficients on an open set and a
term of order zero, for functions supported in a compact subset. -/
theorem exists_twisted_le_on {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (v : ι → E) {a : ι → E → F →L[ℝ] F} {b : E → F →L[ℝ] F}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContDiffOn ℝ ∞ b U)
    (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫) (hcomm : ∀ i, ∀ x ∈ U, ∀ p, a i x (J p) = J (a i x p))
    {g : ι → ι → E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hag : ∀ i j, ∀ x ∈ U, ∀ p q, ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * g i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, g i j x * ⟪p i, p j⟫) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ α : ι → E → ℝ, (∀ i, ContDiffOn ℝ 1 (α i) U) →
      ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      c * ∑ i, ∫ x, ‖twistDeriv v J α u i x‖ ^ 2 ∂μ -
          ∫ x, ∑ i, ∑ j, fderiv ℝ (α j) x (v i) * ⟪a i x (u x), a j x (J (u x))⟫ ∂μ ≤
        2 * ∫ x, ‖(∑ i, a i x (twistDeriv v J α u i x)) + b x (u x)‖ ^ 2 ∂μ +
          C * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  obtain ⟨χ, hχ, -, hχU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK hU hKU
  have hχ1 : ∀ x ∈ K, χ x = 1 := fun x hx => hW1 x (hKW hx)
  set B : ι → ι → E → F →L[ℝ] F := fun i j x =>
    adjointMap F (χ x • a i x) ∘L (χ x • a j x) with hB
  set G : ι → ι → E → ℝ := fun i j x => χ x * (χ x • g i j x) with hG
  have haχ : ∀ i, ContDiff ℝ 1 fun x => χ x • a i x := fun i =>
    (contDiff_smul_of_contDiffOn hU hχ hχU (ha i)).of_le (by simp)
  have hBd : ∀ i j, ContDiff ℝ 1 (B i j) := fun i j =>
    ((adjointMap F).contDiff.comp (haχ i)).clm_comp (haχ j)
  have hGd : ∀ i j, ContDiff ℝ 1 (G i j) := fun i j =>
    (hχ.mul (contDiff_smul_of_contDiffOn hU hχ hχU (hg i j))).of_le (by simp)
  have hab : ∀ i j x p q, ⟪(χ x • a i x) p, (χ x • a j x) q⟫ = ⟪p, B i j x q⟫ :=
    fun i j x p q => (inner_adjointMap_comp _ _ p q).symm
  have hcommχ : ∀ i x p, (χ x • a i x) (J p) = J ((χ x • a i x) p) := fun i x p => by
    by_cases hx : x ∈ U
    · simp [hcomm i x hx]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)]
  have hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F := by
    intro i j x
    refine ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => ?_
    rw [add_apply, inner_add_right, ← hab, ← hab]
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right, hG, smul_eq_mul]
    by_cases hx : x ∈ U
    · linear_combination χ x * χ x * hag i j x hx p q
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχU h)]
  obtain ⟨c, hc, hcK⟩ : ∃ c > (0 : ℝ), ∀ x ∈ K, ∀ p : ι → F,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫ := by
    set Q : E × (ι → F) → ℝ := fun z => ∑ i, ∑ j, G i j z.1 * ⟪z.2 i, z.2 j⟫ with hQ
    have hQc : Continuous Q := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hGd i j).continuous.comp continuous_fst).mul
        (((continuous_apply i).comp continuous_snd).inner
          ((continuous_apply j).comp continuous_snd))
    obtain ⟨m, hm, hmb⟩ : ∃ m > (0 : ℝ), ∀ z ∈ K ×ˢ Metric.sphere (0 : ι → F) 1, m ≤ Q z := by
      rcases (K ×ˢ Metric.sphere (0 : ι → F) 1).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨z, hz, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn h hQc.continuousOn
      refine ⟨Q z, ?_, fun y hy => hmin hy⟩
      have h0 : z.2 ≠ 0 := fun h0 => by simp [h0] at hz
      simpa [hQ, hG, hχ1 z.1 hz.1] using hpos z.1 (hKU hz.1) z.2 h0
    refine ⟨m / (Fintype.card ι + 1), by positivity, fun x hx p => ?_⟩
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h1 := hmb (x, ‖p‖⁻¹ • p) ⟨hx, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hp)⟩
    have h2 : Q (x, ‖p‖⁻¹ • p) = (‖p‖ ^ 2)⁻¹ * Q (x, p) := by
      simp only [hQ, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    have h3 : ∑ i, ‖p i‖ ^ 2 ≤ (Fintype.card ι + 1) * ‖p‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm p i) 2).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [sq_nonneg ‖p‖]
    calc m / (Fintype.card ι + 1) * ∑ i, ‖p i‖ ^ 2
        ≤ m / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖p‖ ^ 2) := by gcongr
      _ = m * ‖p‖ ^ 2 := by field_simp
      _ ≤ _ := h1
  obtain ⟨C, hC, hu⟩ := exists_twisted_le (μ := μ) hK v hJ hcommχ hab hBd hGd hBG hc hcK
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn (hb.continuousOn.mono hKU)
  refine ⟨c / 2, C + 2 * Mb ^ 2, by positivity, by positivity, fun α hα u hu2 hsu => ?_⟩
  set α' : ι → E → ℝ := fun i x => χ x • α i x with hα'
  have hα'1 : ∀ i, ContDiff ℝ 1 (α' i) := fun i =>
    contDiff_smul_of_contDiffOn hU (hχ.of_le (by simp)) hχU (hα i)
  have h := hu α' hα'1 u hu2 hsu
  have hzero : ∀ x, x ∉ K → u x = 0 ∧ fderiv ℝ u x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hsu h),
      fderiv_of_notMem_tsupport ℝ fun h => hx (hsu h)⟩
  have heqP : ∀ i x, twistDeriv v J α' u i x = twistDeriv v J α u i x := fun i x => by
    by_cases hx : x ∈ K
    · simp [twistDeriv, hα', hχ1 x hx]
    · simp [twistDeriv, (hzero x hx).1]
  have heqa : ∀ x, ∑ i, (χ x • a i x) (twistDeriv v J α u i x) =
      ∑ i, a i x (twistDeriv v J α u i x) := fun x => by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ K
    · simp [hχ1 x hx]
    · simp [twistDeriv, hzero x hx]
  have heqΦ : ∀ x, (∑ i, ∑ j, fderiv ℝ (α' j) x (v i) *
      ⟪(χ x • a i x) (u x), (χ x • a j x) (J (u x))⟫) =
      ∑ i, ∑ j, fderiv ℝ (α j) x (v i) * ⟪a i x (u x), a j x (J (u x))⟫ := fun x => by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x ∈ K
    · have he : fderiv ℝ (α' j) x = fderiv ℝ (α j) x := Filter.EventuallyEq.fderiv_eq <| by
        filter_upwards [hW.mem_nhds (hKW hx)] with y hy
        simp [hα', hW1 y hy]
      simp [he, hχ1 x hx]
    · simp [(hzero x hx).1]
  simp only [heqP, heqa, heqΦ] at h
  set S : E → F := fun x => ∑ i, a i x (twistDeriv v J α u i x) with hS
  have hz' : ∀ x, x ∉ K → S x = 0 ∧ b x (u x) = 0 := fun x hx => by
    simp [hS, twistDeriv, hzero x hx]
  have cS : Continuous S := by
    have : S = fun x => ∑ i, (χ x • a i x) (twistDeriv v J α' u i x) :=
      funext fun x => by simp only [hS, heqP, heqa]
    rw [this]
    exact continuous_finsetSum _ fun i _ => (haχ i).continuous.clm_apply
      (continuous_twistDeriv (fun k => (hα'1 k).continuous) (hu2.of_le one_le_two) i)
  have cbu : Continuous fun x => b x (u x) := by
    have : (fun x => b x (u x)) = fun x => (χ x • b x) (u x) := funext fun x => by
      by_cases hx : x ∈ K
      · simp [hχ1 x hx]
      · simp [(hzero x hx).1]
    rw [this]
    exact ((contDiff_smul_of_contDiffOn hU hχ hχU hb).continuous).clm_apply hu2.continuous
  have hint : ∀ {h : E → ℝ}, Continuous h → (∀ x, x ∉ K → h x = 0) → Integrable h μ :=
    fun hc h0 => hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have iu : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    hint (hu2.continuous.norm.pow 2) fun x hx => by simp [(hzero x hx).1]
  have i1 : Integrable (fun x => ‖S x + b x (u x)‖ ^ 2) μ :=
    hint ((cS.add cbu).norm.pow 2) fun x hx => by simp [hz' x hx]
  have i2 : Integrable (fun x => ‖S x‖ ^ 2) μ :=
    hint (cS.norm.pow 2) fun x hx => by simp [hz' x hx]
  have hle : ∫ x, ‖S x‖ ^ 2 ∂μ ≤
      2 * ∫ x, ‖S x + b x (u x)‖ ^ 2 ∂μ + 2 * Mb ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (iu.const_mul _)]
    have isum : Integrable
        (fun x => 2 * ‖S x + b x (u x)‖ ^ 2 + 2 * Mb ^ 2 * ‖u x‖ ^ 2) μ :=
      (i1.const_mul _).add (iu.const_mul _)
    refine integral_mono i2 isum fun x => ?_
    by_cases hx : x ∈ K
    · have h1 : ‖S x‖ ≤ ‖S x + b x (u x)‖ + Mb * ‖u x‖ := by
        refine (norm_le_add_norm_add _ (b x (u x))).trans (add_le_add le_rfl ?_)
        exact ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hMb x hx) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖S x + b x (u x)‖ - Mb * ‖u x‖)]
    · simp [hz' x hx, (hzero x hx).1]
  linarith

end DiracSystem
