/-
The imaginary part of the integral of a gauge is the volume.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeCusps
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# The imaginary part of the integral of a gauge

The imaginary density of a gauge minus the volume form is the exterior derivative of an invariant
2-form. Cut off high in the cusps, that form has derivative integral zero, and the error is
bounded on a set whose volume tends to zero; so the imaginary part of the integral is the volume.

## Main results

* `FiniteTypeFoundations.integrableOn_cubicDensity_of_isGauge`: the density is integrable.
* `FiniteTypeFoundations.im_chernSimonsIntegral_eq_volume`: its imaginary part is the volume.
* `FiniteTypeFoundations.chernSimonsIntegral_eq_of_isFundamentalDomain`: it does not depend on the
  fundamental domain.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace ComplexConjugate MeasureTheory
open scoped MatrixGroups ContDiff Pointwise

namespace FiniteTypeFoundations

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {f : UpperHalfSpace → SL(2, ℂ)}

/-- The imaginary density times the cube of the height, minus one. -/
def volumeDefect (f : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : ℂ :=
  ((heightCube p * cubicDensity f (coords p)).im : ℂ) - 1

/-- The error of a cut-off. -/
def cutoffError (S : CompleteStructure X) (g : Fin k → SL(2, ℂ)) (T : ℝ) (p : UpperHalfSpace) :
    ℂ :=
  ((deriv Real.smoothTransition (cuspHeight S g p / T - 1) * (cuspHeight S g p / T) / 2 : ℝ) : ℂ)

/-- The derivative of the transition vanishes outside the unit interval. -/
theorem deriv_smoothTransition_eq_zero {u : ℝ} (hu : u ≤ 0 ∨ 1 ≤ u) :
    deriv Real.smoothTransition u = 0 := by
  rcases hu with hu | hu
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => ?_)
    rw [Real.smoothTransition.zero_of_nonpos hu]
    exact Real.smoothTransition.nonneg v
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => ?_)
    rw [Real.smoothTransition.one_of_one_le hu]
    exact Real.smoothTransition.le_one v

/-- The density of a gauge is continuous. -/
theorem continuous_heightCube_mul_cubicDensity
    (hf : ContDiffOn ℝ ∞ (matrixEntries f) {x | 0 < x.2}) :
    Continuous fun p => heightCube p * cubicDensity f (coords p) := by
  have hm : ((0 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hc : ∀ i j, Continuous fun p : UpperHalfSpace => mcForm f i j (coords p) := fun i j =>
    continuous_comp_coords fun x hx =>
      (contDiffAt_mcForm hm hx hf i j).continuousAt.continuousWithinAt
  have hd : ∀ p : UpperHalfSpace, DifferentiableAt ℝ (matrixEntries f) (coords p) := fun p =>
    (hf.differentiableOn (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds p.t_pos)
  rw [show (fun p => heightCube p * cubicDensity f (coords p)) = fun p => heightCube p *
      -(mcForm f 0 0 (coords p) ⬝ᵥ (mcForm f 0 1 (coords p) ⨯₃ mcForm f 1 0 (coords p))) from
    funext fun p => by rw [cubicDensity_two (x := coords p) p.t_pos (hd p)]]
  refine continuous_heightCube.mul (((hc 0 0).dotProduct ?_).neg)
  refine continuous_pi fun i => ?_
  have h1 := fun j => (continuous_apply j).comp (hc 0 1)
  have h2 := fun j => (continuous_apply j).comp (hc 1 0)
  fin_cases i <;> simp only [cross_apply] <;> exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))

/-- The density of an equivariant map is invariant. -/
theorem heightCube_mul_cubicDensity_apply (hΓ : S.IsOriented) (hf : S.IsGauge f) :
    ∀ γ ∈ S.Γ, ∀ p, heightCube (γ p) * cubicDensity f (coords (γ p)) =
      heightCube p * cubicDensity f (coords p) := fun γ hγ p => by
  have hd : ∀ p : UpperHalfSpace, DifferentiableAt ℝ (matrixEntries f) (coords p) := fun p =>
    (hf.1.differentiableOn (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds p.t_pos)
  obtain ⟨M, -, hM⟩ := exists_eventually_apply_eq_mul (g := f) hf.1.continuousOn (hf.2.1 γ hγ) p
  exact heightCube_mul_cubicDensity (hΓ hγ) p (hd _) (hd _) M hM

/-- Deep in the cusps the density vanishes. -/
theorem exists_forall_cubicDensity_eq_zero (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → cubicDensity f (coords ((A * g i) • q)) = 0 ∧
        mcForm f 1 0 (coords ((A * g i) • q)) = 0 ∧
        gradient (movedHeightC fun _ => A * g i) (coords ((A * g i) • q)) =
          (q.t : ℂ) • omegaForm f (coords ((A * g i) • q)) := by
  obtain ⟨T₀, hT₀, hlow⟩ := exists_forall_lt_t_lower_left_eq_zero hΓ h hf
  refine ⟨T₀, hT₀, fun i A q hA hq => ?_⟩
  have hev : ∀ᶠ r in 𝓝 ((A * g i) • q), ((A * g i)⁻¹ * f r) 1 0 = 0 := by
    have hc : Continuous fun r : UpperHalfSpace => ((A * g i)⁻¹ • r).t :=
      (continuous_snd.comp continuous_coords).comp (moebius (A * g i)⁻¹).continuous
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show T₀ < _ by
      simpa only [inv_smul_smul] using hq))] with r hr
    simpa only [smul_inv_smul] using hlow i A _ hA hr
  obtain ⟨hc, hgr⟩ := mcForm_and_gradient_of_triangular hf.1 _ hev
  refine ⟨cubicDensity_eq_zero (UpperHalfSpace.t_pos _) ((hf.1.differentiableOn
    (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds (UpperHalfSpace.t_pos _))) ?_, hc, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact hc
  · rw [hgr, movedHeightC, movedHeight_coords, movedPoint, inv_smul_smul]

/-- A bound for the density of a gauge. -/
theorem exists_forall_norm_cubicDensity_le (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) :
    ∃ C, ∀ p, ‖heightCube p * cubicDensity f (coords p)‖ ≤ C := by
  obtain ⟨T₀, -, hdeep⟩ := exists_forall_cubicDensity_eq_zero hΓ h hf
  obtain ⟨K, hK, hK'⟩ := exists_isCompact_forall_exists_lt_t hΓ h T₀
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_heightCube_mul_cubicDensity hf.1).continuousOn
  refine ⟨max C 0, fun p => ?_⟩
  by_cases hx : ∃ γ ∈ S.Γ, γ p ∈ K
  · obtain ⟨γ, hγ, hr⟩ := hx
    rw [← heightCube_mul_cubicDensity_apply hΓ hf γ hγ p]
    exact (hC _ hr).trans (le_max_left _ _)
  · push Not at hx
    obtain ⟨i, A, q, hA, hq, rfl⟩ := hK' p hx
    rw [(hdeep i A q hA hq).1]
    simp

/-- **The exterior derivative of the cut-off primitive.** -/
theorem divergence_cutoff_primitive (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f)
    {T₀ : ℝ} (hdeep : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → mcForm f 1 0 (coords ((A * g i) • q)) = 0 ∧
        gradient (movedHeightC fun _ => A * g i) (coords ((A * g i) • q)) =
          (q.t : ℂ) • omegaForm f (coords ((A * g i) • q)))
    {T : ℝ} (hT : 2 ≤ T) (hT₀ : T₀ ≤ T) (p : UpperHalfSpace) :
    heightCube p * divergence (fun x => ∑ j, ((1 - cuspCutoff S g T x) • primitiveLeft f j x) ⨯₃
        primitiveRight f j x) (coords p) =
      (1 - cuspCutoff S g T (coords p)) * volumeDefect f p - cutoffError S g T p := by
  set x := coords p
  have hx : 0 < x.2 := p.t_pos
  have hU := isOpen_halfSpace.mem_nhds hx
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hχ : DifferentiableAt ℝ (cuspCutoff S g T) x :=
    ((contDiffOn_cuspCutoff (e := 1) h hT).contDiffAt hU).differentiableAt one_ne_zero
  have hV : DifferentiableAt ℝ (fun y => ∑ j, primitiveLeft f j y ⨯₃ primitiveRight f j y) x :=
    DifferentiableAt.fun_sum fun j _ => differentiableAt_cross
      ((contDiffAt_primitive hf.1 hm hx j).1.differentiableAt one_ne_zero)
      ((contDiffAt_primitive hf.1 hm hx j).2.differentiableAt one_ne_zero)
  have hfun : (fun y => ∑ j, ((1 - cuspCutoff S g T y) • primitiveLeft f j y) ⨯₃
      primitiveRight f j y) = fun y => (1 - cuspCutoff S g T y) •
        ∑ j, primitiveLeft f j y ⨯₃ primitiveRight f j y := funext fun y => by
    simp [Finset.smul_sum]
  have hη : heightCube p * divergence (fun y => ∑ j, primitiveLeft f j y ⨯₃ primitiveRight f j y)
      x = volumeDefect f p := by
    have hh : heightCube p = ((p.t ^ 3 : ℝ) : ℂ) := by simp [heightCube]
    rw [divergence_primitive hf.1 hx, triple_frame_eq hf.1 p, mul_sub,
      mul_one_div_cancel (heightCube_ne_zero p), volumeDefect, hh, Complex.im_ofReal_mul,
      Complex.ofReal_mul]
    congr 1
    have := Complex.sub_conj (cubicDensity f x)
    push_cast at this ⊢
    linear_combination -((p.t : ℂ) ^ 3 * Complex.I / 2) * this -
      ((p.t : ℂ) ^ 3 * ((cubicDensity f x).im : ℂ)) * Complex.I_sq
  rw [hfun, divergence_smul (hχ.const_sub _) hV, mul_add,
    gradient_sub (differentiableAt_const _) hχ, gradient_const, zero_sub, neg_dotProduct,
    mul_left_comm (heightCube p), hη, mul_neg, neg_add_eq_sub]
  congr 1
  -- the gradient of the cut-off against the primitive
  by_cases hp : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p
  swap
  · rw [gradient_congr (eventually_cuspCutoff_eq_zero h hp hT), gradient_const, cutoffError,
      cuspHeight_eq_zero hp]
    simp
  obtain ⟨i, A, q, hA, hq, rfl⟩ := hp
  have hgr : gradient (cuspCutoff S g T) x =
      ((deriv Real.smoothTransition (q.t / T - 1) / T : ℝ) : ℂ) •
        gradient (movedHeightC fun _ => A * g i) x := by
    have hd : DifferentiableAt ℝ (movedHeight fun _ => A * g i) x :=
      (contDiffAt_movedHeight (m := (1 : ℕ∞)) (contDiffOn_matrixEntries_const _)
        hx).differentiableAt one_ne_zero
    have hval : movedHeight (fun _ => A * g i) x = q.t := by
      rw [movedHeight_coords, movedPoint, inv_smul_smul]
    have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q.t / T - 1))
        (q.t / T - 1) :=
      ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasDerivAt
    have hin : HasFDerivAt (fun y => movedHeight (fun _ => A * g i) y / T - 1)
        (T⁻¹ • fderiv ℝ (movedHeight fun _ => A * g i) x) x := by
      simpa [div_eq_mul_inv] using (hd.hasFDerivAt.mul_const T⁻¹).sub_const 1
    have hs' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q.t / T - 1))
        (movedHeight (fun _ => A * g i) x / T - 1) := by rw [hval]; exact hs
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x (hs'.comp_hasFDerivAt x hin)).fderiv
    rw [gradient_congr (eventually_cuspCutoff_eq h hA i hq T)]
    funext j
    have e1 : gradient (movedHeightC fun _ => A * g i) x j =
        (fderiv ℝ (movedHeight fun _ => A * g i) x (coordAxis j) : ℂ) :=
      congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis j))
        (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [Pi.smul_apply, e1, smul_eq_mul]
    refine (congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis j)) h1).trans ?_
    simp
    ring
  rw [cutoffError, cuspHeight_eq h hA i hq, hgr]
  rcases le_or_gt q.t T with hle | hlt
  · rw [deriv_smoothTransition_eq_zero
      (Or.inl (by rw [sub_nonpos, div_le_one (two_pos.trans_le hT)]; exact hle))]
    simp
  obtain ⟨hc, hT'⟩ := hdeep i A q hA (hT₀.trans_lt hlt)
  have h0 := triple_frame_eq hf.1 ((A * g i) • q)
  rw [hT', smul_smul, dotProduct_sum]
  generalize deriv Real.smoothTransition (q.t / T - 1) = d
  simp only [Fin.sum_univ_seven, primitiveLeft, primitiveRight, lowerForm, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hc, x] at h0 ⊢
  simp [conjVec, cross_apply, dotProduct, Fin.sum_univ_three] at h0 ⊢
  field_simp [heightCube_ne_zero, (show (T : ℂ) ≠ 0 by
    exact_mod_cast (two_pos.trans_le hT).ne')] at h0 ⊢
  linear_combination (2 * (d : ℂ) * (q.t : ℂ)) * h0

/-- A null measurable fundamental domain has the volume of the structure. -/
theorem volume_eq_of_isFundamentalDomain {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) : S.volume = volume F := by
  have := countable_group S
  have := measurableConstSMul_group S
  have := smulInvariantMeasure_group S
  refine le_antisymm (iSup₂_le fun B hB => hF.measure_le_of_forall_disjoint hB.1.nullMeasurableSet
    fun γ hγ => hB.2 γ γ.2 fun e => hγ (Subtype.ext e)) ?_
  obtain ⟨F', hsub, hF'm, hae⟩ := hF.nullMeasurableSet.exists_measurable_superset_ae_eq
  have hF' : IsFundamentalDomain S.Γ F' :=
    ⟨hF'm.nullMeasurableSet, hF.ae_covers.mono fun p ⟨γ, hγ⟩ => ⟨γ, hsub hγ⟩,
      fun γ δ hγδ => (hF.aedisjoint hγδ).congr ((smul_set_ae_eq γ).2 hae)
        ((smul_set_ae_eq δ).2 hae)⟩
  obtain ⟨B, -, hBm, hB, hBF⟩ := hF'.exists_measurableSet_forall_disjoint hF'm
  rw [← measure_congr hae, ← hBF]
  exact le_iSup₂ (f := fun B _ => volume B) B
    ⟨hBm, fun γ hγ hγ1 => hB ⟨γ, hγ⟩ fun e => hγ1 (congrArg Subtype.val e)⟩

/-- The density of a gauge is integrable over a fundamental domain. -/
theorem integrableOn_cubicDensity_of_isGauge (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) (hvol : S.volume ≠ ⊤)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    IntegrableOn (fun p => heightCube p * cubicDensity f (coords p)) F := by
  obtain ⟨C, hC⟩ := exists_forall_norm_cubicDensity_le hΓ h hf
  exact .of_bound (by rw [← volume_eq_of_isFundamentalDomain hF]; exact hvol.lt_top)
    (continuous_heightCube_mul_cubicDensity hf.1).aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- **The imaginary part of the integral of a gauge is the volume.** -/
theorem im_chernSimonsIntegral_eq_volume (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) (hvol : S.volume ≠ ⊤)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    (chernSimonsIntegral f F).im = S.volume.toReal := by
  have hint := integrableOn_cubicDensity_of_isGauge hΓ h hf hvol hF
  have hcs : chernSimonsIntegral f F = ∫ p in F, heightCube p * cubicDensity f (coords p) :=
    setIntegral_image_coords F (chernSimonsDensity f)
  have hfin : IsFiniteMeasure ((volume : Measure UpperHalfSpace).restrict F) :=
    isFiniteMeasure_restrict.2 (by rw [← volume_eq_of_isFundamentalDomain hF]; exact hvol)
  obtain ⟨C, hC⟩ := exists_forall_norm_cubicDensity_le hΓ h hf
  obtain ⟨T₀, hT₀, hdeep⟩ := exists_forall_cubicDensity_eq_zero hΓ h hf
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  -- the cut-off integrals vanish
  set D : ℕ → UpperHalfSpace → ℂ := fun n p =>
    (1 - cuspCutoff S g (max 2 T₀ + n) (coords p)) * volumeDefect f p -
      cutoffError S g (max 2 T₀ + n) p
  have hzero : ∀ n, IntegrableOn (D n) F ∧ ∫ p in F, D n p = 0 := fun n => by
    have hT : 2 ≤ max 2 T₀ + n :=
      (le_max_left _ _).trans (le_add_of_nonneg_right n.cast_nonneg)
    have hT' : T₀ ≤ max 2 T₀ + n :=
      (le_max_right _ _).trans (le_add_of_nonneg_right n.cast_nonneg)
    have hdiv := divergence_cutoff_primitive h hf (fun i A q hA hq => (hdeep i A q hA hq).2) hT hT'
    obtain ⟨-, -, hinv⟩ := isInvariantForm_primitive hf.1 hf.2.1
    have hχi := cuspCutoff_apply hΓ h (max 2 T₀ + n)
    obtain ⟨K, hK, hK1⟩ := exists_isCompact_cuspCutoff_eq_one hΓ h (one_le_two.trans hT)
    have hst := setIntegral_divergence_eq_zero hΓ hF
      (α := fun j x => (1 - cuspCutoff S g (max 2 T₀ + n) x) • primitiveLeft f j x)
      (β := fun j => primitiveRight f j)
      (fun j x hx => ((contDiffAt_const.sub ((contDiffOn_cuspCutoff (e := 1) h hT).contDiffAt
        (isOpen_halfSpace.mem_nhds hx))).smul
          (contDiffAt_primitive hf.1 hm hx j).1).contDiffWithinAt)
      (fun j x hx => (contDiffAt_primitive hf.1 hm hx j).2.contDiffWithinAt)
      (fun j => (hinv j).1.smul fun γ hγ p => by rw [hχi γ hγ])
      (fun j => (hinv j).2) (fun γ hγ p => by
        rw [hdiv, hdiv, hχi γ hγ, volumeDefect, volumeDefect,
          heightCube_mul_cubicDensity_apply hΓ hf γ hγ, cutoffError, cutoffError,
          cuspHeight_apply hΓ h hγ])
      hK (fun p hp => by simp [hK1 p hp])
    simp only [hdiv] at hst
    exact hst
  -- dominated convergence
  have hlim : Tendsto (fun n => ∫ p in F, D n p) atTop (𝓝 (∫ p in F, volumeDefect f p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + 1 + |E|)
      (fun n => (hzero n).1.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · have hT : 0 < max 2 T₀ + (n : ℝ) :=
        (two_pos.trans_le (le_max_left _ _)).trans_le (le_add_of_nonneg_right n.cast_nonneg)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        have hD : ‖volumeDefect f p‖ ≤ C + 1 := (norm_sub_le _ _).trans (add_le_add
          ((Complex.norm_real _).trans_le ((Complex.abs_im_le_norm _).trans (hC p))) norm_one.le)
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hD
        rw [cuspCutoff_coords, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
        exact sub_le_self _ (Real.smoothTransition.nonneg _)
      · rw [cutoffError, Complex.norm_real]
        set u := cuspHeight S g p / (max 2 T₀ + n) - 1 with hu
        rcases le_or_gt u 0 with h0 | h0
        · simp [deriv_smoothTransition_eq_zero (Or.inl h0)]
        rcases le_or_gt 1 u with h1 | h1
        · simp [deriv_smoothTransition_eq_zero (Or.inr h1)]
        have hb := hE u ⟨h0.le, h1.le⟩
        rw [show cuspHeight S g p / (max 2 T₀ + n) = u + 1 by rw [hu]; ring, norm_div, norm_mul,
          Real.norm_of_nonneg (show 0 ≤ u + 1 by linarith), Real.norm_ofNat]
        rw [div_le_iff₀ two_pos]
        exact mul_le_mul (hb.trans (le_abs_self E)) (by linarith) (by linarith) (abs_nonneg E)
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈cuspHeight S g p⌉₊) fun n hn => ?_
      have hn' : cuspHeight S g p ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      have hu : cuspHeight S g p / (max 2 T₀ + n) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one (by positivity)]
        exact hn'.trans (le_add_of_nonneg_left (by positivity))
      show (1 - cuspCutoff S g (max 2 T₀ + n) (coords p)) * volumeDefect f p -
        cutoffError S g (max 2 T₀ + n) p = volumeDefect f p
      rw [cuspCutoff_coords, cutoffError, deriv_smoothTransition_eq_zero (Or.inl hu),
        Real.smoothTransition.zero_of_nonpos hu]
      simp
  simp only [(hzero _).2] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have him : IntegrableOn (fun p => (heightCube p * cubicDensity f (coords p)).im) F := hint.im
  simp only [volumeDefect] at h0
  rw [integral_sub him.ofReal (integrable_const _), integral_complex_ofReal, setIntegral_const,
    sub_eq_zero, Complex.real_smul, mul_one, Complex.ofReal_inj] at h0
  rw [hcs, volume_eq_of_isFundamentalDomain hF]
  exact (integral_im hint).symm.trans h0

/-- The integral of a gauge does not depend on the fundamental domain. -/
theorem chernSimonsIntegral_eq_of_isFundamentalDomain (hΓ : S.IsOriented) (hf : S.IsGauge f)
    {F F' : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    (hF' : IsFundamentalDomain S.Γ F') :
    chernSimonsIntegral f F = chernSimonsIntegral f F' :=
  (setIntegral_image_coords F _).trans ((setIntegral_eq_of_isFundamentalDomain hF hF'
    (h := fun p => heightCube p * cubicDensity f (coords p))
    (heightCube_mul_cubicDensity_apply hΓ hf)).trans (setIntegral_image_coords F' _).symm)

end FiniteTypeFoundations

end
