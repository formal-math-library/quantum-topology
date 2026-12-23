/-
Interior smoothness of weak solutions of quasilinear elliptic systems in the plane.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.LocalGain

/-!
# Interior smoothness for elliptic systems

A continuous solution of class `W^{1,p}`, `p > 2`, of `∂ₛu + A(z, u) ∂ₜu = B(z, u)` with smooth
coefficients is smooth, if each `A(z, u)` satisfies a quadratic equation without real roots.  At
one point a linear change of the variables `s, t` makes `A` a complex structure.
-/

open MeasureTheory Set Metric Filter ContinuousLinearMap
open Complex (I)
open scoped Topology ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

namespace GLUA

section LinearChange

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear change of variables multiplies the area by a constant. -/
theorem exists_map_restrict_preimage (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ U : Set (ℝ × ℝ),
      (volume.restrict (L ⁻¹' U)).map L = c • volume.restrict U := by
  have := isAddHaarMeasure_plane
  refine ⟨ENNReal.ofReal |(LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ))⁻¹|, ?_, ENNReal.ofReal_ne_top,
    fun U => ?_⟩
  · have h : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
    simpa using h
  · have h : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
    have e := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) h
    have hm : MeasurableEmbedding (L : ℝ × ℝ → ℝ × ℝ) := L.toHomeomorph.measurableEmbedding
    rw [← hm.restrict_map volume U, ← Measure.restrict_smul]
    exact congrArg (fun μ : Measure (ℝ × ℝ) => μ.restrict U) e

/-- A property that holds almost everywhere does so after a linear change of variables. -/
theorem ae_comp_equiv (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {U : Set (ℝ × ℝ)} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ z ∂volume.restrict U, P z) : ∀ᵐ z ∂volume.restrict (L ⁻¹' U), P (L z) := by
  obtain ⟨c, -, -, hc⟩ := exists_map_restrict_preimage L
  refine L.toHomeomorph.measurableEmbedding.ae_map_iff.1 ?_
  have := Measure.ae_smul_measure h c
  rwa [← hc] at this

omit [NormedSpace ℝ V] in
/-- A linear change of variables preserves `L^p`. -/
theorem memLp_comp_equiv (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {U : Set (ℝ × ℝ)} {p : ℝ≥0∞} {g : ℝ × ℝ → V}
    (h : MemLp g p (volume.restrict U)) :
    MemLp (fun z => g (L z)) p (volume.restrict (L ⁻¹' U)) := by
  obtain ⟨c, -, hc', hc⟩ := exists_map_restrict_preimage L
  refine (L.toHomeomorph.measurableEmbedding.memLp_map_measure_iff).1 ?_
  have := h.smul_measure hc'
  rwa [← hc] at this

variable [CompleteSpace V]

/-- **Weak derivatives after a linear change of variables.** -/
theorem HasWeakPartial.comp_equiv (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {U : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    {f g : ℝ × ℝ → V} (h : HasWeakPartial U (L v) f g) :
    HasWeakPartial (L ⁻¹' U) v (fun z => f (L z)) fun z => g (L z) := by
  obtain ⟨c, hc0, hc', hc⟩ := exists_map_restrict_preimage L
  have hm := L.toHomeomorph.measurableEmbedding
  have key : ∀ F : ℝ × ℝ → V, (IntegrableOn F U → IntegrableOn (fun z => F (L z)) (L ⁻¹' U)) ∧
      ∫ z in L ⁻¹' U, F (L z) = c.toReal • ∫ z in U, F z := fun F => by
    constructor
    · intro hF
      refine hm.integrable_map_iff.1 ?_
      have := hF.smul_measure hc'
      rwa [← hc] at this
    · rw [← integral_smul_measure, ← hc]
      exact (hm.integral_map F).symm
  intro w hw hwc hws
  have hw' : ContDiff ℝ ∞ fun z => w (L.symm z) := hw.comp L.symm.contDiff
  have hs : tsupport (fun z => w (L.symm z)) ⊆ interior U := fun z hz => by
    have h1 : L.symm z ∈ tsupport w := tsupport_comp_subset_preimage w L.symm.continuous hz
    have h2 : L.symm z ∈ L.toHomeomorph ⁻¹' interior U := by
      rw [L.toHomeomorph.preimage_interior]
      exact hws h1
    simpa using h2
  obtain ⟨h₁, h₂, h₃⟩ := h _ hw' (hwc.comp_homeomorph L.symm.toHomeomorph) hs
  have hd : ∀ z, fderiv ℝ (fun z => w (L.symm z)) (L z) (L v) = fderiv ℝ w z v := fun z => by
    have := ((hw.differentiable (by simp) (L.symm (L z))).hasFDerivAt.comp (L z)
      L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [show fderiv ℝ (fun z => w (L.symm z)) (L z) = _ from this]
    simp
  obtain ⟨k₁, e₁⟩ := key fun z => w (L.symm z) • g z
  obtain ⟨k₂, e₂⟩ := key fun z => fderiv ℝ (fun z => w (L.symm z)) z (L v) • f z
  simp only [hd, L.symm_apply_apply] at k₁ e₁ k₂ e₂
  exact ⟨k₁ h₁, k₂ h₂, by rw [e₁, e₂, h₃, smul_neg]⟩

/-- Weak derivatives are linear in the direction. -/
theorem HasWeakPartial.combination {U : Set (ℝ × ℝ)} {v w : ℝ × ℝ} {f g h : ℝ × ℝ → V}
    (hg : HasWeakPartial U v f g) (hh : HasWeakPartial U w f h) (a b : ℝ) :
    HasWeakPartial U (a • v + b • w) f fun z => a • g z + b • h z := by
  intro χ hχ hc hs
  obtain ⟨h₁, h₂, h₃⟩ := hg χ hχ hc hs
  obtain ⟨k₁, k₂, k₃⟩ := hh χ hχ hc hs
  have e : ∀ z, fderiv ℝ χ z (a • v + b • w) • f z =
      a • (fderiv ℝ χ z v • f z) + b • (fderiv ℝ χ z w • f z) := fun z => by
    rw [map_add, map_smul, map_smul, add_smul, smul_assoc, smul_assoc]
  simp only [e, smul_add, smul_comm (χ _)]
  refine ⟨(h₁.smul a).add (k₁.smul b), (h₂.smul a).add (k₂.smul b), ?_⟩
  rw [integral_add (h₁.fun_smul a) (k₁.fun_smul b), integral_add (h₂.fun_smul a) (k₂.fun_smul b)]
  simp only [integral_smul, h₃, k₃, smul_neg, neg_add]

end LinearChange

/-- The linear change of variables `(s, t) ↦ (s, a s + b t)`. -/
def shear (a : ℝ) {b : ℝ} (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse ((fst ℝ ℝ ℝ).prod (a • fst ℝ ℝ ℝ + b • snd ℝ ℝ ℝ))
    ((fst ℝ ℝ ℝ).prod (b⁻¹ • (snd ℝ ℝ ℝ - a • fst ℝ ℝ ℝ)))
    (fun z => by ext <;> simp [hb]) fun z => by ext <;> simp [hb]

theorem shear_apply (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℝ × ℝ) :
    shear a hb z = (z.1, a * z.1 + b * z.2) := rfl

universe w

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gain of one derivative at a point at which the coefficient satisfies a quadratic equation
without real roots. -/
theorem exists_gain_of_elliptic {p : ℝ≥0∞} (hgain : LocalGain p) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E}
    {B : (ℝ × ℝ) × E → E} (hA : ContDiffOn ℝ 1 A O) (hB : ContDiffOn ℝ 1 B O)
    {u gs gt : ℝ × ℝ → E} (hu : ContinuousOn u U) (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z))
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) {a b : ℝ} (hb : b ≠ 0)
    (hA2 : ∀ x, A (z₀, u z₀) (A (z₀, u z₀) x) = (2 * a) • A (z₀, u z₀) x - (a ^ 2 + b ^ 2) • x) :
    ∃ r > 0, closedBall z₀ r ⊆ U ∧ ∃ v a b : ℝ × ℝ → E, ContinuousOn v (ball z₀ r) ∧
      gt =ᵐ[volume.restrict (ball z₀ r)] v ∧ MemLp a p (volume.restrict (ball z₀ r)) ∧
      MemLp b p (volume.restrict (ball z₀ r)) ∧ HasWeakPartial (ball z₀ r) (1, 0) v a ∧
      HasWeakPartial (ball z₀ r) (0, 1) v b ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ r), a z + A (z, u z) (b z) +
        fderiv ℝ A (z, u z) ((0, 1), v z) (v z) = fderiv ℝ B (z, u z) ((0, 1), v z) := by
  set J : E →L[ℝ] E := b⁻¹ • (A (z₀, u z₀) - a • ContinuousLinearMap.id ℝ E) with hJdef
  have hJ : ∀ x, J (J x) = -x := fun x => by
    have h1 : J (J x) = (b⁻¹ * b⁻¹) • (A (z₀, u z₀) (A (z₀, u z₀) x) - (2 * a) • A (z₀, u z₀) x +
        a ^ 2 • x) := by
      simp only [hJdef, smul_apply, sub_apply, coe_id', id_eq, map_smul, map_sub, smul_sub,
        smul_add, smul_smul]
      module
    rw [h1, hA2]
    have : (b⁻¹ * b⁻¹) * b ^ 2 = 1 := by field_simp
    rw [show (2 * a) • A (z₀, u z₀) x - (a ^ 2 + b ^ 2) • x - (2 * a) • A (z₀, u z₀) x + a ^ 2 • x =
      -(b ^ 2 • x) by module, smul_neg, smul_smul, this, one_smul]
  obtain ⟨d, e, he⟩ := exists_complexFrame J hJ
  set L := shear a hb with hL
  set es : (Fin d → ℂ) →L[ℝ] E := (e.symm : (Fin d → ℂ) →L[ℝ] E) with hes
  set ec : E →L[ℝ] (Fin d → ℂ) := (e : E →L[ℝ] (Fin d → ℂ)) with hec
  set c : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × E :=
    (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ).prodMap es with hc
  set M : (E →L[ℝ] E) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℂ) E (Fin d → ℂ) ec).comp
      ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) E E).flip es) with hM
  set O' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := c ⁻¹' O with hO'def
  set A' : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    b⁻¹ • (M (A (c q)) - a • ContinuousLinearMap.id ℝ (Fin d → ℂ)) with hA'
  set B' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => ec (B (c q)) with hB'
  have hM' : ∀ T x, M T x = e (T (e.symm x)) := fun T x => by simp [hM, hes, hec]
  have hcz : ∀ z y, c (z, e y) = (L z, y) := fun z y => by simp [hc, hes]
  have hO' : IsOpen O' := hO.preimage c.continuous
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hA'c : ContDiffOn ℝ 1 A' O' :=
    ((M.contDiff.comp_contDiffOn (hA.comp c.contDiff.contDiffOn (mapsTo_preimage _ _))).sub
      contDiffOn_const).const_smul b⁻¹
  have hB'c : ContDiffOn ℝ 1 B' O' :=
    ec.contDiff.comp_contDiffOn (hB.comp c.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hmem' : ∀ z ∈ L ⁻¹' U, (z, ec (u (L z))) ∈ O' := fun z hz => by
    show c (z, e (u (L z))) ∈ O
    rw [hcz]
    exact hmem _ hz
  have hws' : HasWeakPartial (L ⁻¹' U) (1, 0) (fun z => ec (u (L z)))
      fun z => ec (gs (L z) + a • gt (L z)) := by
    have h := HasWeakPartial.combination hws hwt 1 a
    exact HasWeakPartial.clm_comp (HasWeakPartial.comp_equiv L (g := fun z => gs z + a • gt z)
      (by simpa [hL, shear_apply] using h)) ec
  have hwt' : HasWeakPartial (L ⁻¹' U) (0, 1) (fun z => ec (u (L z)))
      fun z => ec (b • gt (L z)) := by
    have h := HasWeakPartial.combination hws hwt 0 b
    exact HasWeakPartial.clm_comp (HasWeakPartial.comp_equiv L (g := fun z => b • gt z)
      (by simpa [hL, shear_apply] using h)) ec
  have hpre : ∀ K ⊆ L ⁻¹' U, IsCompact K → ∀ {g : ℝ × ℝ → E}, MemLp g p (volume.restrict (L '' K)) →
      MemLp (fun z => g (L z)) p (volume.restrict K) := fun K _ _ g hg => by
    have := memLp_comp_equiv L hg
    rwa [preimage_image_eq K L.injective] at this
  have himg : ∀ K ⊆ L ⁻¹' U, IsCompact K → L '' K ⊆ U ∧ IsCompact (L '' K) := fun K hK hKc =>
    ⟨image_subset_iff.2 hK, hKc.image L.continuous⟩
  have heq' : ∀ᵐ z ∂volume.restrict (L ⁻¹' U), ec (gs (L z) + a • gt (L z)) +
      A' (z, ec (u (L z))) (ec (b • gt (L z))) = B' (z, ec (u (L z))) := by
    filter_upwards [ae_comp_equiv L heq] with z hz
    simp only [hA', hB', smul_apply, sub_apply, hM', hec, ContinuousLinearEquiv.coe_coe, hcz,
      ContinuousLinearEquiv.symm_apply_apply, coe_id', id_eq, map_smul, map_add, smul_sub, ← hz]
    rw [smul_inv_smul₀ hb, smul_inv_smul₀ hb]
    abel
  obtain ⟨R, hR, hRU, v', a', b', hv', hgt', ha', hb', hwa, hwb, heq''⟩ :=
    hgain hU' hO' hA'c hB'c (ec.continuous.comp_continuousOn (hu.comp L.continuous.continuousOn
      (mapsTo_preimage _ _))) hmem'
      (fun K hK hKc => ec.comp_memLp'
        ((hpre K hK hKc (hgs _ (himg K hK hKc).1 (himg K hK hKc).2)).add
          ((hpre K hK hKc (hgt _ (himg K hK hKc).1 (himg K hK hKc).2)).const_smul a)))
      (fun K hK hKc => ec.comp_memLp'
        ((hpre K hK hKc (hgt _ (himg K hK hKc).1 (himg K hK hKc).2)).const_smul b))
      hws' hwt' heq' (z₀ := L.symm z₀) (by simpa using hz₀) (fun x => by
        have := he (e.symm x)
        rw [e.apply_symm_apply] at this
        rw [← this]
        simp only [hA', hJdef, smul_apply, sub_apply, hM', hec, Function.comp_apply,
          ContinuousLinearEquiv.coe_coe, hcz, L.apply_symm_apply, coe_id', id_eq, map_smul, map_sub,
          e.apply_symm_apply])
  set W := L.symm ⁻¹' ball (L.symm z₀) R with hW
  have hWo : IsOpen W := isOpen_ball.preimage L.symm.continuous
  have hWU : W ⊆ U := fun z hz => by simpa using hRU (show L.symm z ∈ _ from hz)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1
    (hWo.mem_nhds (show z₀ ∈ W from mem_ball_self hR))
  have hsub : ball z₀ r ⊆ W := ball_subset_closedBall.trans hrW
  have hres : volume.restrict (ball z₀ r) ≤ volume.restrict W := Measure.restrict_mono hsub le_rfl
  have hwa' : HasWeakPartial W (L (1, 0)) (fun z => v' (L.symm z)) fun z => a' (L.symm z) :=
    HasWeakPartial.comp_equiv L.symm (by simpa using hwa)
  have hwb' : HasWeakPartial W (L (0, 1)) (fun z => v' (L.symm z)) fun z => b' (L.symm z) :=
    HasWeakPartial.comp_equiv L.symm (by simpa using hwb)
  set T : (Fin d → ℂ) →L[ℝ] E := b⁻¹ • es with hT
  refine ⟨r, hr, hrW.trans hWU, fun z => T (v' (L.symm z)),
    fun z => T ((1 : ℝ) • a' (L.symm z) + (-(b⁻¹ * a)) • b' (L.symm z)),
    fun z => T ((0 : ℝ) • a' (L.symm z) + b⁻¹ • b' (L.symm z)),
    T.continuous.comp_continuousOn
      (hv'.comp L.symm.continuous.continuousOn fun z hz => hsub hz), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_mono hres (ae_comp_equiv L.symm hgt')] with z hz
    simp only [hT, hes, smul_apply, ← hz, hec, Function.comp_apply, Pi.smul_apply, map_smul,
      ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, e.symm_apply_apply]
    rw [smul_inv_smul₀ hb]
  · exact T.comp_memLp' (((memLp_comp_equiv L.symm ha').mono_measure hres |>.const_smul (1 : ℝ)).add
      ((memLp_comp_equiv L.symm hb').mono_measure hres |>.const_smul (-(b⁻¹ * a))))
  · exact T.comp_memLp' (((memLp_comp_equiv L.symm ha').mono_measure hres |>.const_smul (0 : ℝ)).add
      ((memLp_comp_equiv L.symm hb').mono_measure hres |>.const_smul b⁻¹))
  · have := HasWeakPartial.combination hwa' hwb' 1 (-(b⁻¹ * a))
    refine HasWeakPartial.clm_comp (HasWeakPartial.mono ?_ hsub) T
    convert this using 1
    ext <;> simp [hL, shear_apply]
    field_simp
    simp
  · have := HasWeakPartial.combination hwa' hwb' 0 b⁻¹
    refine HasWeakPartial.clm_comp (HasWeakPartial.mono ?_ hsub) T
    convert this using 1
    ext <;> simp [hL, shear_apply, hb]
  · filter_upwards [ae_mono hres (ae_comp_equiv L.symm heq''),
      self_mem_ae_restrict measurableSet_ball] with z hz hzb
    have hmemz : (z, u z) ∈ O := hmem z (hWU (hsub hzb))
    have hcu : c (L.symm z, ec (u z)) = (z, u z) :=
      (hcz (L.symm z) (u z)).trans (by rw [L.apply_symm_apply])
    have dA : fderiv ℝ A' (L.symm z, ec (u z)) = b⁻¹ • M.comp ((fderiv ℝ A (z, u z)).comp c) := by
      refine HasFDerivAt.fderiv (((M.hasFDerivAt.comp _
        (HasFDerivAt.comp _ ?_ c.hasFDerivAt)).sub_const _).const_smul b⁻¹)
      rw [hcu]
      exact ((hA.contDiffAt (hO.mem_nhds hmemz)).differentiableAt one_ne_zero).hasFDerivAt
    have dB : fderiv ℝ B' (L.symm z, ec (u z)) = ec.comp ((fderiv ℝ B (z, u z)).comp c) := by
      refine HasFDerivAt.fderiv (ec.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ c.hasFDerivAt))
      rw [hcu]
      exact ((hB.contDiffAt (hO.mem_nhds hmemz)).differentiableAt one_ne_zero).hasFDerivAt
    simp only [Function.comp_apply, L.apply_symm_apply] at hz
    rw [dA, dB] at hz
    set y := T (v' (L.symm z)) with hy
    have hcv : c ((0, 1), v' (L.symm z)) = b • ((0, 1), y) := by
      simp [hc, hy, hT, hL, shear_apply, hb]
    have hv : e.symm (v' (L.symm z)) = b • y := by simp [hy, hT, hes, hb]
    have hTe : ∀ x, T x = b⁻¹ • e.symm x := fun x => rfl
    have hece : ∀ x, e.symm (ec x) = x := e.symm_apply_apply
    have hbe := congrArg (fun x => b⁻¹ • e.symm x) hz
    simp only [hA', coe_comp, Function.comp_apply, hM', hcu, hcv, smul_apply, sub_apply, coe_id',
      id_eq, map_smul, map_add, map_sub, hv, hece, e.symm_apply_apply, inv_smul_smul₀ hb,
      smul_add] at hbe
    rw [← hbe]
    simp only [hTe, map_add, map_smul]
    module

/-- Solutions of elliptic systems have derivatives of every order: the pair `(u, u_t)` solves a
system of the same kind. -/
theorem contDiffOn_nat_of_elliptic {p : ℝ≥0∞} (hgain : LocalGain p) (k : ℕ) :
    ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {U : Set (ℝ × ℝ)} (_ : IsOpen U) {O : Set ((ℝ × ℝ) × E)} (_ : IsOpen O)
      {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
      (_ : ContDiffOn ℝ ∞ A O) (_ : ContDiffOn ℝ ∞ B O)
      (_ : ∀ x ∈ O, ∃ a b : ℝ, b ≠ 0 ∧
        ∀ w, A x (A x w) = (2 * a) • A x w - (a ^ 2 + b ^ 2) • w)
      {u gs gt : ℝ × ℝ → E} (_ : ContinuousOn u U) (_ : ∀ z ∈ U, (z, u z) ∈ O)
      (_ : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
      (_ : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
      (_ : HasWeakPartial U (1, 0) u gs) (_ : HasWeakPartial U (0, 1) u gt)
      (_ : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)),
      ContDiffOn ℝ k u U ∧ (1 ≤ k → ∀ z ∈ U,
        fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z)) := by
  induction k with
  | zero =>
    intro E _ _ _ U _ O _ A B _ _ _ u gs gt hu _ _ _ _ _ _
    exact ⟨contDiffOn_zero.2 hu, fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro E _ _ _ U hU O hO A B hA hB hA2 u gs gt hu hmem hgs hgt hws hwt heq
    suffices h : ∀ z₀ ∈ U, ∃ r > 0, ball z₀ r ⊆ U ∧ ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) u (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) by
      refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun _ z hz => ?_⟩
      · obtain ⟨r, hr, -, hcd, -⟩ := h z hz
        exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hcd.mono inter_subset_right⟩
      · obtain ⟨r, hr, -, -, he⟩ := h z hz
        exact he z (mem_ball_self hr)
    intro z₀ hz₀
    obtain ⟨_, _, hb0, hA0⟩ := hA2 _ (hmem z₀ hz₀)
    obtain ⟨r, hr, hrU, v, a, b, hv, hgtv, ha, hb, hwa, hwb, heqv⟩ :=
      exists_gain_of_elliptic hgain hU hO (hA.of_le (by simp)) (hB.of_le (by simp)) hu
        hmem hgs hgt hws hwt heq hz₀ hb0 hA0
    set D := ball z₀ r with hD
    have hDU : D ⊆ U := ball_subset_closedBall.trans hrU
    have hgraph : ∀ {F : Type w} [NormedAddCommGroup F] {g : (ℝ × ℝ) × E → F}, ContinuousOn g O →
        ContinuousOn (fun z => g (z, u z)) D := fun hg =>
      hg.comp (continuousOn_id.prodMk (hu.mono hDU)) fun z hz => hmem z (hDU hz)
    set us : ℝ × ℝ → E := fun z => B (z, u z) - A (z, u z) (v z) with hus
    have husc : ContinuousOn us D :=
      (hgraph hB.continuousOn).sub ((hgraph hA.continuousOn).clm_apply hv)
    have hgsus : gs =ᵐ[volume.restrict D] us := by
      filter_upwards [ae_mono (Measure.restrict_mono hDU le_rfl) heq, hgtv] with z hz hz'
      simp [hus, ← hz, ← hz']
    obtain ⟨hC1, hfd⟩ := contDiffOn_one_of_hasWeakPartial isOpen_ball (hu.mono hDU) husc hv
      ((hws.mono hDU).congr .rfl hgsus) ((hwt.mono hDU).congr .rfl hgtv)
    refine ⟨r, hr, hDU, ?_, fun z hz => ?_⟩
    swap
    · rw [hfd z hz]
      simp [planeMap, hus]
    set O₂ : Set ((ℝ × ℝ) × E × E) :=
      (fun q : (ℝ × ℝ) × E × E => (q.1, q.2.1)) ⁻¹' O with hO₂
    set A₂ : (ℝ × ℝ) × E × E → E × E →L[ℝ] E × E :=
      fun q => (A (q.1, q.2.1)).prodMap (A (q.1, q.2.1)) with hA₂def
    set B₂ : (ℝ × ℝ) × E × E → E × E := fun q => (B (q.1, q.2.1),
      fderiv ℝ B (q.1, q.2.1) ((0, 1), q.2.2) -
        fderiv ℝ A (q.1, q.2.1) ((0, 1), q.2.2) q.2.2) with hB₂def
    have hπ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E × E => (q.1, q.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hO₂o : IsOpen O₂ := hO.preimage hπ.continuous
    have hA₂ : ContDiffOn ℝ ∞ A₂ O₂ := by
      have h1 := hA.comp hπ.contDiffOn (mapsTo_preimage _ _)
      exact (ContinuousLinearMap.prodMapL ℝ E E E E).contDiff.comp_contDiffOn (h1.prodMk h1)
    have hB₂ : ContDiffOn ℝ ∞ B₂ O₂ := by
      have hdB :=
        (hB.fderiv_of_isOpen hO (m := ∞) (by simp)).comp hπ.contDiffOn (mapsTo_preimage _ _)
      have hdA :=
        (hA.fderiv_of_isOpen hO (m := ∞) (by simp)).comp hπ.contDiffOn (mapsTo_preimage _ _)
      have hdir : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E × E => ((((0 : ℝ), (1 : ℝ)), q.2.2) :
          (ℝ × ℝ) × E)) O₂ :=
        (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact (hB.comp hπ.contDiffOn (mapsTo_preimage _ _)).prodMk ((hdB.clm_apply hdir).sub
        ((hdA.clm_apply hdir).clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))
    have hA₂2 : ∀ q ∈ O₂, ∃ a b : ℝ, b ≠ 0 ∧
        ∀ w, A₂ q (A₂ q w) = (2 * a) • A₂ q w - (a ^ 2 + b ^ 2) • w := fun q hq => by
      obtain ⟨a, b, h0, h⟩ := hA2 _ hq
      exact ⟨a, b, h0, fun w => by ext <;> simp [hA₂def, h]⟩
    have hmemD : ∀ z ∈ D, (z, (u z, v z)) ∈ O₂ := fun z hz => hmem z (hDU hz)
    have heq₂ : ∀ᵐ z ∂volume.restrict D,
        (gs z, a z) + A₂ (z, u z, v z) (gt z, b z) = B₂ (z, u z, v z) := by
      filter_upwards [ae_mono (Measure.restrict_mono hDU le_rfl) heq, heqv] with z hz hz'
      simp only [hA₂def, hB₂def, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk_add_mk]
      rw [hz, ← hz', add_sub_cancel_right]
    have hrest : ∀ K ⊆ D, volume.restrict K ≤ volume.restrict D := fun K hK =>
      Measure.restrict_mono hK le_rfl
    obtain ⟨hw, -⟩ := ih (E := E × E) isOpen_ball hO₂o hA₂ hB₂ hA₂2
      ((hu.mono hDU).prodMk hv) hmemD
      (fun K hK hKc => memLp_prodMk (hgs K (hK.trans hDU) hKc) (ha.mono_measure (hrest K hK)))
      (fun K hK hKc => memLp_prodMk (hgt K (hK.trans hDU) hKc) (hb.mono_measure (hrest K hK)))
      (HasWeakPartial.prodMk (hws.mono hDU) hwa) (HasWeakPartial.prodMk (hwt.mono hDU) hwb) heq₂
    have hvk : ContDiffOn ℝ k v D := contDiff_snd.comp_contDiffOn hw
    have huk : ContDiffOn ℝ k u D := contDiff_fst.comp_contDiffOn hw
    have hgr : ContDiffOn ℝ k (fun z => (z, u z)) D := contDiffOn_id.prodMk huk
    have hmaps : MapsTo (fun z => (z, u z)) D O := fun z hz => hmem z (hDU hz)
    have husk : ContDiffOn ℝ k us D :=
      ((hB.of_le (by exact_mod_cast le_top)).comp hgr hmaps).sub
        (((hA.of_le (by exact_mod_cast le_top)).comp hgr hmaps).clm_apply hvk)
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨hC1.differentiableOn one_ne_zero, by simp, ?_⟩
    refine ContDiffOn.congr ?_ hfd
    exact (((smulRightL ℝ (ℝ × ℝ) E) (fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn husk).add
      (((smulRightL ℝ (ℝ × ℝ) E) (snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn hvk)

end GLUA

/-- **Interior smoothness for elliptic systems**: a continuous `W^{1,p}` solution of
`∂ₛu + A(z, u) ∂ₜu = B(z, u)` is smooth and solves the equation at every point, if each coefficient
`A(z, u)` satisfies a quadratic equation without real roots. -/
theorem contDiffOn_of_weak_elliptic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {O : Set ((ℝ × ℝ) × E)} (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
    (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O) (hA2 : ∀ x ∈ O, ∃ a b : ℝ, b ≠ 0 ∧
      ∀ w, A x (A x w) = (2 * a) • A x w - (a ^ 2 + b ^ 2) • w) {u gs gt : ℝ × ℝ → E}
    (hu : ContinuousOn u U) (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K))
    (hgt : ∀ K ⊆ U, IsCompact K → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z)) :
    ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U,
      fderiv ℝ u z (1, 0) + A (z, u z) (fderiv ℝ u z (0, 1)) = B (z, u z) :=
  have h := fun k => GLUA.contDiffOn_nat_of_elliptic (GLUA.localGain hp hp') k hU hO hA hB hA2 hu
    hmem hgs hgt hws hwt heq
  ⟨contDiffOn_infty.2 fun k => (h k).1, (h 1).2 le_rfl⟩

end FloerAnalysis
