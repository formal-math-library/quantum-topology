/-
Changes of frame act on the sections of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.GaugeIso
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# Changes of frame on the punctured strip

A field `Q` of real linear maps, smooth up to the edges away from the punctures, bounded with its
scaled derivative and preserving the real vectors on the edges, sends a section with stored jet
`(v, α, β)` to the section with stored jet `(Q v, Q α + σ Q_s v, Q β + σ Q_t v)`.  So two such
fields, inverse to each other, give an isomorphism of the sections.

## Main definitions

* `FloerAnalysis.Punctured.IsScaledGauge`, `FloerAnalysis.Punctured.gaugeField`.

## Main results

* `FloerAnalysis.Punctured.exists_gaugeEquiv`: the isomorphisms of sections and of targets.
-/

open MeasureTheory Set Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {Q Q' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field that changes frames of sections of the punctured strip. -/
structure IsScaledGauge (C : Finset ℝ) (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Q (puncturedStrip C)
  bounded : ∃ B, ∀ x ∈ openStrip, ‖Q x‖ ≤ B ∧ scale C x * ‖fderiv ℝ Q x‖ ≤ B
  edge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v ∈ realVectors d, Q x v ∈ realVectors d

/-- The action on stored jets. -/
def gaugeField (C : Finset ℝ) (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    TR.Jet d →L[ℝ] TR.Jet d :=
  CR.gaugeJet (Q x) (scale C x • fderiv ℝ Q x (1, 0)) (scale C x • fderiv ℝ Q x (0, 1))

/-! ### Points of the closed end region -/

/-- Low down in the coordinate at a puncture one is on the punctured strip, smoothly in it. -/
theorem cornerInv_closed_point (hC : IsSpaced C) (c : C) {w : ℝ × ℝ} (hs : w.1 ∈ Icc (0 : ℝ) 1)
    (ht : Real.exp (2 * π * w.2) < 1 / 12) :
    holoMap (cornerInv c) w ∈ puncturedStrip C ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv c)) w ∧
      (w.1 = 0 ∨ w.1 = 1 →
        (holoMap (cornerInv c) w).1 = 0 ∨ (holoMap (cornerInv c) w).1 = 1) := by
  set z := Complex.equivRealProdCLM.symm w with hz
  have hre : z.re = w.1 := by simp [hz, Complex.equivRealProdCLM_symm_apply]
  have him : z.im = w.2 := by simp [hz, Complex.equivRealProdCLM_symm_apply]
  have hn : ‖Complex.exp (-(π * Complex.I * z))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [him]
    by_contra h
    exact absurd ht
      (not_lt.2 (le_trans (by norm_num) (Real.one_le_exp (by nlinarith [Real.pi_pos]))))
  have hne : Complex.exp (-(π * Complex.I * z)) ≠ 1 := fun h => by simp [h] at hn
  obtain ⟨-, hsz⟩ := cornerMap_cornerInv_closed (c := (c : ℝ)) (hre ▸ hs) hne
  have hre' := re_cornerInv (c := (c : ℝ)) (hre ▸ hs)
  have hfst : (holoMap (cornerInv c) w).1 = (cornerInv c z).re := rfl
  refine ⟨⟨⟨hfst ▸ hre'.1, trivial⟩, fun e he => ?_⟩, ?_, fun h => hfst ▸ hre'.2 (hre ▸ h)⟩
  · rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hz]
    by_cases hec : e = c
    · subst hec
      rw [hsz]
      exact (Real.exp_pos _).ne'
    · exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 12)
        (hC.le_cornerSize c.2 he (Ne.symm hec) (by rw [hsz, him]; exact ht))).ne'
  · have hslit : 1 - Complex.exp (-(π * Complex.I * z)) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have := (Complex.re_le_norm (Complex.exp (-(π * Complex.I * z)))).trans_lt hn
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h1 : ContDiffAt ℂ ∞ (cornerInv c) z := by
      have h2 : ContDiffAt ℂ ∞
          (fun u : ℂ => Complex.log (1 - Complex.exp (-(π * Complex.I * u)))) z :=
        (Complex.contDiffAt_log hslit).comp z (contDiffAt_const.sub
          ((contDiffAt_const.mul contDiffAt_id).neg.cexp))
      exact contDiffAt_const.add (h2.div_const _)
    exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp w
      (ContDiffAt.comp (g := cornerInv c) w (h1.restrict_scalars ℝ)
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

/-- Multiplication by a complex number in the plane is bounded by twice its modulus. -/
theorem norm_planeMul_le (k : ℂ) : ‖planeMul k‖ ≤ 2 * ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [planeMul_apply, Prod.norm_def]
  have h1 := Complex.abs_re_le_norm k
  have h2 := Complex.abs_im_le_norm k
  have hx := norm_fst_le x
  have hy := norm_snd_le x
  simp only [Real.norm_eq_abs] at hx hy ⊢
  refine max_le ?_ ?_
  · calc |x.1 * k.re - x.2 * k.im| ≤ |x.1| * |k.re| + |x.2| * |k.im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ ‖x‖ * ‖k‖ + ‖x‖ * ‖k‖ := add_le_add (mul_le_mul hx h1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hy h2 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖k‖ * ‖x‖ := by ring
  · calc |x.1 * k.im + x.2 * k.re| ≤ |x.1| * |k.im| + |x.2| * |k.re| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖x‖ * ‖k‖ + ‖x‖ * ‖k‖ := add_le_add (mul_le_mul hx h2 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hy h1 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖k‖ * ‖x‖ := by ring

/-- The derivative of a field in the coordinate at a puncture. -/
theorem fderiv_comp_cornerInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : ℝ × ℝ → E}
    (hQ : ContDiffOn ℝ ∞ Q (puncturedStrip C)) {c : ℝ} {y : ℝ × ℝ} (hy : y ∈ interior strip) :
    fderiv ℝ (Q ∘ holoMap (cornerInv c)) y = (fderiv ℝ Q (holoMap (cornerInv c) y)).comp
      (planeMul (deriv (cornerInv c) (Complex.equivRealProdCLM.symm y))) := by
  have hy' := mem_interior_strip_iff.1 hy
  have hTy : holoMap (cornerInv c) y ∈ interior strip := by
    rw [interior_strip_eq_openStrip] at hy ⊢
    exact mapsTo_holoMap mapsTo_cornerInv hy
  rw [(hasDerivAt_cornerInv hy').deriv]
  exact ((((hQ.mono interior_strip_subset).contDiffAt
    (isOpen_interior.mem_nhds hTy)).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_holoMap (hasDerivAt_cornerInv hy'))).fderiv

/-- A field with bounded scaled derivative has bounded derivative in the coordinate at a
puncture. -/
theorem exists_norm_fderiv_comp_cornerInv_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℝ × ℝ → E} (hC : IsSpaced C) (hQ : ContDiffOn ℝ ∞ Q (puncturedStrip C)) {B : ℝ}
    (hB : ∀ x ∈ openStrip, scale C x * ‖fderiv ℝ Q x‖ ≤ B) :
    ∃ M, ∀ c ∈ C, ∀ y ∈ openStrip, Real.exp (2 * π * y.2) < 1 / 12 →
      ‖fderiv ℝ (Q ∘ holoMap (cornerInv c)) y‖ ≤ M := by
  obtain ⟨W, hW⟩ := exists_density_le_mul_corner hC
  refine ⟨2 * (B * √W), fun c hc y hy hlow => ?_⟩
  have hyi : y ∈ interior strip := interior_strip_eq_openStrip.symm ▸ hy
  have hy' := mem_interior_strip_iff.1 hyi
  rw [fderiv_comp_cornerInv hQ hyi]
  set x := holoMap (cornerInv c) y with hx
  have h2 := hB x (mapsTo_holoMap mapsTo_cornerInv hy)
  set k := deriv (cornerInv c) (Complex.equivRealProdCLM.symm y) with hk
  have hsize : cornerSize c (Complex.equivRealProdCLM.symm x) = Real.exp (2 * π * y.2) :=
    cornerSize_holoMap_cornerInv hyi
  have hu : ‖k‖ * unscale C x ≤ √W := by
    have hb := Real.sqrt_le_sqrt (hW c hc x (by rw [hsize]; exact hlow)
      (by rw [hsize]; exact (Real.exp_pos _).ne'))
    rw [Real.sqrt_mul W.coe_nonneg, Real.sqrt_sq (norm_nonneg _)] at hb
    have hinv := deriv_cornerInv_mul (c := c) hy'
    rw [← (hasDerivAt_cornerInv (c := c) hy').deriv, ← hk] at hinv
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg k)).trans_eq ?_
    rw [mul_left_comm, ← norm_mul]
    simp only [hx, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [hinv, norm_one, mul_one]
  calc ‖(fderiv ℝ Q x).comp (planeMul k)‖ ≤ ‖fderiv ℝ Q x‖ * (2 * ‖k‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_planeMul_le k) (norm_nonneg _))
    _ = 2 * ((scale C x * ‖fderiv ℝ Q x‖) * (‖k‖ * unscale C x)) := by
        linear_combination -(2 * ‖fderiv ℝ Q x‖ * ‖k‖) * (scale_spec C x).2.2
    _ ≤ 2 * (B * √W) := mul_le_mul_of_nonneg_left (mul_le_mul h2 hu
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        ((mul_nonneg (scale_spec C x).1.le (norm_nonneg _)).trans h2)) zero_le_two

/-- A field on part of the strip, cut off and completed by a constant, is a field of the plane
with bounded derivative on the strip. -/
theorem exists_cut_field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I₀ : E) {Q : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hsupp : tsupport θ ∩ strip ⊆ O) (hQ : ContDiffOn ℝ ∞ Q (strip ∩ O)) {H B : ℝ}
    (hθb : ∀ x ∈ openStrip, |θ x| ≤ H ∧ ‖fderiv ℝ θ x‖ ≤ H)
    (hQb : ∀ x ∈ openStrip ∩ tsupport θ, ‖Q x‖ ≤ B ∧ ‖fderiv ℝ Q x‖ ≤ B) :
    ∃ G : ℝ × ℝ → E, ContDiff ℝ ∞ G ∧ (∀ x ∈ strip, G x = θ x • Q x + (1 - θ x) • I₀) ∧
      ∃ M, ∀ x ∈ strip, ‖G x‖ ≤ M ∧ ‖fderiv ℝ G x‖ ≤ M := by
  set F := fun x => θ x • Q x + (1 - θ x) • I₀ with hF
  have hFs : ContDiffOn ℝ ∞ F strip := by
    intro x hx
    by_cases ht : x ∈ tsupport θ
    · exact (hθ.contDiffWithinAt.smul
        ((hQ x ⟨hx, hsupp ⟨ht, hx⟩⟩).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin strip (hO.mem_nhds (hsupp ⟨ht, hx⟩))))).add
        ((contDiffWithinAt_const.sub hθ.contDiffWithinAt).smul contDiffWithinAt_const)
    · have he : F =ᶠ[𝓝 x] fun _ => I₀ := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with y hy
        show θ y • Q y + (1 - θ y) • I₀ = I₀
        rw [show θ y = 0 from hy, zero_smul, sub_zero, one_smul, zero_add]
      exact ((contDiffAt_const (c := I₀)).congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨G, hG, hGF⟩ := TR.exists_extension_strip hFs
  have hopen : ∀ x ∈ openStrip, ‖G x‖ ≤ |H| * |B| + (1 + |H|) * ‖I₀‖ ∧
      ‖fderiv ℝ G x‖ ≤ |H| * |B| + |H| * |B| + |H| * ‖I₀‖ := by
    intro x hx
    have hxs : x ∈ strip := ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
    have hGx : G =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_openStrip.mem_nhds hx] with y hy
      exact (hGF y ⟨Ioo_subset_Icc_self hy.1, hy.2⟩).1
    rw [hGx.eq_of_nhds, hGx.fderiv_eq]
    obtain ⟨h1, h2⟩ := hθb x hx
    have h1' : |θ x| ≤ |H| := h1.trans (le_abs_self H)
    have h2' : ‖fderiv ℝ θ x‖ ≤ |H| := h2.trans (le_abs_self H)
    by_cases ht : x ∈ tsupport θ
    · obtain ⟨hb1, hb2⟩ := hQb x ⟨hx, ht⟩
      have hd : HasFDerivAt Q (fderiv ℝ Q x) x :=
        ((hQ.contDiffAt (inter_mem (mem_of_superset (isOpen_openStrip.mem_nhds hx)
          fun y hy => ⟨Ioo_subset_Icc_self hy.1, hy.2⟩)
          (hO.mem_nhds (hsupp ⟨ht, hxs⟩)))).differentiableAt (by simp)).hasFDerivAt
      have hθd := (hθ.differentiable (by simp) x).hasFDerivAt
      rw [(show HasFDerivAt F _ x from
        (hθd.fun_smul hd).fun_add ((hθd.const_sub 1).smul_const I₀)).fderiv]
      refine ⟨(norm_add_le _ _).trans (add_le_add ?_ ?_),
        (ContinuousLinearMap.opNorm_add_le _ _).trans
          (add_le_add ((ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)⟩
      · rw [norm_smul]
        exact mul_le_mul h1' (hb1.trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg _)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
          (add_le_add (le_of_eq norm_one) h1')) (norm_nonneg _)
      · rw [norm_smul]
        exact mul_le_mul h1' (hb2.trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul h2' (hb1.trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
        exact mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
    · have he : F =ᶠ[𝓝 x] fun _ => I₀ := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with y hy
        show θ y • Q y + (1 - θ y) • I₀ = I₀
        rw [show θ y = 0 from hy, zero_smul, sub_zero, one_smul, zero_add]
      rw [he.eq_of_nhds, he.fderiv_eq, fderiv_fun_const]
      refine ⟨le_add_of_nonneg_of_le (by positivity)
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg H])), ?_⟩
      rw [Pi.zero_apply]
      exact le_trans (le_of_eq ContinuousLinearMap.opNorm_zero) (by positivity)
  set M := max (|H| * |B| + (1 + |H|) * ‖I₀‖) (|H| * |B| + |H| * |B| + |H| * ‖I₀‖)
  refine ⟨G, hG, fun x hx => (hGF x hx).1, M, fun x hx => ?_⟩
  have hcl : x ∈ closure openStrip := by
    rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hx
  exact ⟨closure_minimal (fun y hy => (hopen y hy).1.trans (le_max_left _ _))
      (isClosed_le hG.continuous.norm continuous_const) hcl,
    closure_minimal (fun y hy => (hopen y hy).2.trans (le_max_right _ _))
      (isClosed_le (hG.continuous_fderiv (by simp)).norm continuous_const) hcl⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- A bounded gauge gives a substitution of jets. -/
theorem IsScaledGauge.exists_isSubstitution (hQ : IsScaledGauge C Q) :
    ∃ B : ℝ≥0, IsSubstitution (puncturedMeasure C) (puncturedMeasure C) (interior strip) id
      (gaugeField C Q) 1 B := by
  obtain ⟨B, hB⟩ := hQ.bounded
  have hsub : interior strip ⊆ puncturedStrip C := interior_strip_subset
  have hQo : ContDiffOn ℝ ∞ Q (interior strip) := hQ.contDiffOn.mono hsub
  have hd := hQo.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)
  refine ⟨(3 * B).toNNReal, ⟨isOpen_interior.measurableSet, aemeasurable_id, ?_, ?_, ?_⟩⟩
  · rw [Measure.map_id, ENNReal.coe_one, one_smul]
    exact Measure.restrict_le_self
  · have hσ : ContinuousOn (scale C) (interior strip) := by
      refine ((continuousOn_puncturedDensity.mono hsub).sqrt).inv₀ fun x _ => ?_
      exact (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity C x))).ne'
    refine ContinuousOn.aestronglyMeasurable (continuousOn_clm_apply.2 fun q => ?_)
      isOpen_interior.measurableSet
    have h₀ : ∀ v, ContinuousOn (fun x => Q x v) (interior strip) := fun v =>
      hQo.continuousOn.clm_apply continuousOn_const
    have h₁ : ∀ e v, ContinuousOn (fun x => scale C x • fderiv ℝ Q x e v) (interior strip) :=
      fun e v => hσ.smul ((hd.clm_apply continuousOn_const).clm_apply continuousOn_const)
    simp only [gaugeField, CR.gaugeJet_apply]
    exact (h₀ _).prodMk (((h₀ _).add (h₁ _ _)).prodMk ((h₀ _).add (h₁ _ _)))
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [interior_strip_eq_openStrip] at hx
    obtain ⟨h1, h2⟩ := hB x hx
    rw [← norm_toNNReal]
    refine Real.toNNReal_le_toNNReal (ContinuousLinearMap.opNorm_le_bound _
      (by linarith [norm_nonneg (Q x)]) fun q => ?_)
    have hd1 : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → ‖scale C x • fderiv ℝ Q x e‖ ≤ B := fun e he => by
      rw [norm_smul, Real.norm_of_nonneg (scale_spec C x).1.le]
      exact (mul_le_mul_of_nonneg_left (((fderiv ℝ Q x).le_opNorm e).trans
        (mul_le_of_le_one_right (norm_nonneg _) he)) (scale_spec C x).1.le).trans h2
    have hB0 : 0 ≤ B := (norm_nonneg _).trans h1
    rw [gaugeField, CR.gaugeJet_apply]
    have e1 := norm_fst_le q
    have e2 := (norm_fst_le q.2).trans (norm_snd_le q)
    have e3 := (norm_snd_le q.2).trans (norm_snd_le q)
    have hap : ∀ (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v, ‖L‖ ≤ B → ‖v‖ ≤ ‖q‖ →
        ‖L v‖ ≤ B * ‖q‖ := fun L v hL hv =>
      (L.le_opNorm v).trans (mul_le_mul hL hv (norm_nonneg _) hB0)
    have hq : B * ‖q‖ + B * ‖q‖ ≤ 3 * B * ‖q‖ := by nlinarith [mul_nonneg hB0 (norm_nonneg q)]
    refine max_le ((hap _ _ h1 e1).trans (by linarith [mul_nonneg hB0 (norm_nonneg q)]))
      (max_le ?_ ?_)
    · exact ((norm_add_le _ _).trans (add_le_add (hap _ _ h1 e2)
        (hap _ _ (hd1 _ (by simp [Prod.norm_def])) e1))).trans hq
    · exact ((norm_add_le _ _).trans (add_le_add (hap _ _ h1 e3)
        (hap _ _ (hd1 _ (by simp [Prod.norm_def])) e1))).trans hq

/-- The action on the classes of stored jets. -/
def IsScaledGauge.jetMap (hQ : IsScaledGauge C Q) :
    Lp (TR.Jet d) p (puncturedMeasure C) →L[ℝ] Lp (TR.Jet d) p (puncturedMeasure C) :=
  substitution hQ.exists_isSubstitution.choose_spec

/-- The values of the action. -/
theorem IsScaledGauge.coeFn_jetMap (hQ : IsScaledGauge C Q)
    (f : Lp (TR.Jet d) p (puncturedMeasure C)) :
    hQ.jetMap f =ᵐ[puncturedMeasure C] fun x => gaugeField C Q x (f x) := by
  filter_upwards [coeFn_substitution hQ.exists_isSubstitution.choose_spec f, ae_mem_interior C]
    with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- A change of variable on jets commutes with the gauge. -/
theorem jetPull_gaugeJet {r σ h : ℝ} (hσ : σ * r = 1) (L : ℝ × ℝ →L[ℝ] ℝ) (k : ℂ)
    (G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : TR.Jet d) :
    jetPull h L (k * r) (CR.gaugeJet G (σ • D (1, 0)) (σ • D (0, 1)) q) =
      CR.gaugeJet G (D (planeMul k (1, 0))) (D (planeMul k (0, 1))) (jetPull h L (k * r) q) := by
  obtain ⟨v, a, b⟩ := q
  have e1 : planeMul k (1, 0) = k.re • ((1 : ℝ), (0 : ℝ)) + k.im • ((0 : ℝ), (1 : ℝ)) := by
    simp [planeMul_apply]
  have e2 : planeMul k (0, 1) = (-k.im) • ((1 : ℝ), (0 : ℝ)) + k.re • ((0 : ℝ), (1 : ℝ)) := by
    simp [planeMul_apply]
  rw [e1, e2]
  simp only [map_add, map_smul, jetPull_apply, CR.gaugeJet_apply, _root_.add_apply,
    _root_.smul_apply, map_neg, _root_.neg_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, smul_add, smul_smul, neg_mul, neg_smul]
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  obtain rfl : r = σ⁻¹ := eq_inv_of_mul_eq_one_right hσ
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> match_scalars <;> field_simp

/-- **A gauge preserves the sections.** -/
theorem IsScaledGauge.jetMap_mem (hQ : IsScaledGauge C Q) (ξ : PuncturedSections d hC p) :
    hQ.jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) ∈
      puncturedSpace (CR.realSubspace d) hC p := by
  obtain ⟨hmain, hcorner⟩ := mem_puncturedSpace.1 ξ.2
  obtain ⟨B, hB⟩ := hQ.bounded
  have hj := hQ.coeFn_jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
  have hopen : IsOpen {x : ℝ × ℝ | ∀ c ∈ C,
      cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
  have hedge : ∀ {θ : ℝ × ℝ → ℝ} {R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ x ∈ strip, G x = θ x • R x + (1 - θ x) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) →
      ∀ x ∈ strip, (θ x ≠ 0 → ∀ v ∈ CR.realSubspace d, R x v ∈ CR.realSubspace d) →
      ∀ v ∈ CR.realSubspace d, G x v ∈ CR.realSubspace d := by
    intro θ R G hG x hx h v hv
    rw [hG x hx, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
    refine add_mem ?_ (Submodule.smul_mem _ _ hv)
    by_cases h0 : θ x = 0
    · simp [h0]
    · exact Submodule.smul_mem _ _ (h h0 v hv)
  refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
  · -- on the strip
    set θ := mainCut hole C with hθdef
    have hθ := contDiff_mainCut (P := hole) (contDiff_profile _ _) C
    have hsz : ∀ x ∈ tsupport θ, ∀ e ∈ C,
        1 / 128 ≤ cornerSize e (Complex.equivRealProdCLM.symm x) := fun x hx e he => by
      by_contra h
      exact notMem_tsupport_iff_eventuallyEq.2 (mainCut_eventually_eq_zero hC (a := 1 / 128)
        (b := 1 / 64) (by norm_num) (by norm_num) he (not_le.1 h)) hx
    obtain ⟨W, hW0, hW⟩ := exists_density_le C (δ := 1 / 16) (by norm_num)
    obtain ⟨M, hM⟩ := exists_bound_fderiv_mainCut C (a := 1 / 128) (b := 1 / 64) (by norm_num)
      (by norm_num)
    obtain ⟨G, hG, hGeq, M', hM'⟩ := exists_cut_field (ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (Q := Q) hθ hopen (fun x hx e he => (lt_of_lt_of_le (by norm_num) (hsz x hx.1 e he)).ne')
      (hQ.contDiffOn.mono fun x hx => ⟨hx.1, hx.2⟩) (H := max (C.card + 1) M)
      (B := max B (B * √W)) (fun x hx =>
        ⟨(abs_mainCut_le C x).trans (le_max_left _ _),
          (hM x ⟨Ioo_subset_Icc_self hx.1, hx.2⟩).trans (le_max_right _ _)⟩) (fun x hx => by
        obtain ⟨h1, h2⟩ := hB x hx.1
        refine ⟨h1.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
        have hu : unscale C x ≤ √W := Real.sqrt_le_sqrt (hW x fun e he =>
          le_trans (by norm_num) (hsz x hx.2 e he))
        calc ‖fderiv ℝ Q x‖ = scale C x * ‖fderiv ℝ Q x‖ * unscale C x := by
              rw [mul_right_comm, (scale_spec C x).2.2, one_mul]
          _ ≤ B * √W := mul_le_mul h2 hu (Real.sqrt_nonneg _) ((norm_nonneg _).trans h1))
    have hmem := CR.gauge_mem (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (F₀' := fun _ => CR.realSubspace d)
      (F₁' := fun _ => CR.realSubspace d) hG hM'
      (fun t v hv => hedge hGeq ((0 : ℝ), t) ⟨left_mem_Icc.2 zero_le_one, trivial⟩
        (fun h0 w hw => hQ.edge _ ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩, fun e he =>
          (lt_of_lt_of_le (by norm_num) (hsz _ (subset_tsupport θ h0) e he)).ne'⟩ (Or.inl rfl) w hw)
        v hv)
      (fun t v hv => hedge hGeq ((1 : ℝ), t) ⟨right_mem_Icc.2 zero_le_one, trivial⟩
        (fun h0 w hw => hQ.edge _ ⟨⟨right_mem_Icc.2 zero_le_one, trivial⟩, fun e he =>
          (lt_of_lt_of_le (by norm_num) (hsz _ (subset_tsupport θ h0) e he)).ne'⟩ (Or.inr rfl) w hw)
        v hv) ⟨_, hmain⟩
    obtain ⟨hc, hcb⟩ := CR.continuousOn_gaugeJet hG hM'
    refine (show mainRestrict hC (hQ.jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C))) = _ from
      Lp.ext ?_) ▸ hmem
    filter_upwards [coeFn_mainRestrict hC (hQ.jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C))),
      CR.coeffMap_ae_eq hc hcb
        (mainRestrict hC (ξ : Lp (TR.Jet d) p (puncturedMeasure C))),
      coeFn_mainRestrict hC (ξ : Lp (TR.Jet d) p (puncturedMeasure C)), ae_restrict_mem_interior,
      (restrict_strip_absolutelyContinuous C).ae_le hj] with x h₁ h₂ h₃ hxi h₅
    rw [h₁, h₅]
    refine Eq.trans ?_ (h₂.trans (congrArg _ h₃)).symm
    by_cases hin : ∀ e ∈ C, 1 / 32 ≤ cornerSize e (Complex.equivRealProdCLM.symm x)
    · -- the cutoff is one near the point
      have hev : G =ᶠ[𝓝 x] Q := by
        have h64 : ∀ᶠ y in 𝓝 x, ∀ e ∈ C,
            1 / 64 < cornerSize e (Complex.equivRealProdCLM.symm y) :=
          C.eventually_all.2 fun e he => ((isOpen_lt continuous_const
            (contDiff_cornerSize e).continuous).mem_nhds
              (lt_of_lt_of_le (by norm_num) (hin e he)))
        filter_upwards [h64, isOpen_interior.mem_nhds hxi] with y hy hyi
        have h1 : mainCut hole C y = 1 := by
          rw [mainCut, Finset.sum_eq_zero fun e he => ?_, sub_zero]
          exact profile_of_ge (by norm_num) (hy e he).le
        rw [hGeq y (interior_subset hyi), h1]
        exact ContinuousLinearMap.ext fun v => by simp
      rw [mainRestrictField, gaugeField, jetPull_gaugeJet (scale_spec C x).2.2, hev.eq_of_nhds,
        hev.fderiv_eq]
      simp [planeMul_apply]
    · push Not at hin
      obtain ⟨e, he, hlt⟩ := hin
      have h0 := mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num)
        (by norm_num) he hlt
      rw [mainRestrictField, show mainCut inner C x = 0 from h0.eq_of_nhds,
        show fderiv ℝ (mainCut inner C) x = 0 by
          rw [show mainCut inner C = mainCut (profile (1 / 32) (1 / 16)) C from rfl, h0.fderiv_eq,
            fderiv_fun_const]; rfl, jetPull_zero]
      simp
  · -- at a puncture
    set θ := endCut outer with hθdef
    have hθ := contDiff_endCut (P := outer) (contDiff_profile _ _)
    set T := holoMap (cornerInv (c : ℝ))
    set O : Set (ℝ × ℝ) := {y | Real.exp (2 * π * y.2) < 1 / 12}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    have hsz : tsupport θ ⊆ O := fun y hy => by
      by_contra h
      exact notMem_tsupport_iff_eventuallyEq.2 (endCut_eventually_eq_zero (a := 17 / 256)
        (b := 9 / 128) (by norm_num) (lt_of_lt_of_le (by norm_num) (not_lt.1 h))) hy
    obtain ⟨W, hW⟩ := exists_norm_fderiv_comp_cornerInv_le hC hQ.contDiffOn fun x hx => (hB x hx).2
    obtain ⟨M, hM⟩ := exists_bound_fderiv_endCut (a := 17 / 256) (b := 9 / 128) (by norm_num)
      (by norm_num)
    have hpt : ∀ y ∈ strip ∩ O, T y ∈ puncturedStrip C ∧ ContDiffAt ℝ ∞ T y := fun y hy =>
      ⟨(cornerInv_closed_point hC c hy.1.1 hy.2).1, (cornerInv_closed_point hC c hy.1.1 hy.2).2.1⟩
    obtain ⟨G, hG, hGeq, M', hM'⟩ := exists_cut_field (ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (Q := Q ∘ T) hθ hO (inter_subset_left.trans hsz)
      (hQ.contDiffOn.comp (fun y hy => (hpt y hy).2.contDiffWithinAt) fun y hy => (hpt y hy).1)
      (H := max 1 M) (B := max B W) (fun y hy => ⟨by
        have h := profile_mem_Icc (17 / 256) (9 / 128) (Real.exp (2 * π * y.2))
        exact (abs_le.2 ⟨le_trans (by norm_num) h.1, h.2⟩).trans (le_max_left _ _),
        (hM y ⟨Ioo_subset_Icc_self hy.1, hy.2⟩).trans (le_max_right _ _)⟩)
      fun y hy => ⟨(hB _ (mapsTo_holoMap mapsTo_cornerInv hy.1)).1.trans (le_max_left _ _),
        (hW c c.2 y hy.1 (hsz hy.2)).trans (le_max_right _ _)⟩
    have hmem := CR.gauge_mem (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (F₀' := fun _ => CR.realSubspace d)
      (F₁' := fun _ => CR.realSubspace d) hG hM'
      (fun t v hv => hedge hGeq ((0 : ℝ), t) ⟨left_mem_Icc.2 zero_le_one, trivial⟩
        (fun h0 w hw => by
          have hpt' := cornerInv_closed_point hC c (w := ((0 : ℝ), t)) (left_mem_Icc.2 zero_le_one)
            (hsz (subset_tsupport θ h0))
          exact hQ.edge _ hpt'.1 (hpt'.2.2 (Or.inl rfl)) w hw) v hv)
      (fun t v hv => hedge hGeq ((1 : ℝ), t) ⟨right_mem_Icc.2 zero_le_one, trivial⟩
        (fun h0 w hw => by
          have hpt' := cornerInv_closed_point hC c (w := ((1 : ℝ), t))
            (right_mem_Icc.2 zero_le_one) (hsz (subset_tsupport θ h0))
          exact hQ.edge _ hpt'.1 (hpt'.2.2 (Or.inr rfl)) w hw) v hv) ⟨_, hcorner c⟩
    obtain ⟨hc, hcb⟩ := CR.continuousOn_gaugeJet hG hM'
    refine (show cornerRestrict hC c (hQ.jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C))) = _ from
      Lp.ext ?_) ▸ hmem
    filter_upwards [coeFn_cornerRestrict hC c
        (hQ.jetMap (ξ : Lp (TR.Jet d) p (puncturedMeasure C))),
      CR.coeffMap_ae_eq hc hcb
        (cornerRestrict hC c (ξ : Lp (TR.Jet d) p (puncturedMeasure C))),
      coeFn_cornerRestrict hC c (ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
      ae_restrict_mem_interior,
      (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae hj]
      with y h₁ h₂ h₃ hyi h₅
    rw [h₁]
    refine Eq.trans ?_ (h₂.trans (congrArg _ h₃)).symm
    by_cases hA : Real.exp (2 * π * y.2) ≤ 1 / 16
    · have hyE : y ∈ endRegion := ⟨hyi, lt_of_le_of_lt hA (by norm_num)⟩
      simp only [substitutionFun, indicator_of_mem hyE] at h₅
      have hev : G =ᶠ[𝓝 y] Q ∘ T := by
        filter_upwards [(isOpen_lt (show Continuous fun z : ℝ × ℝ => Real.exp (2 * π * z.2) by
          fun_prop) (continuous_const (y := (17 / 256 : ℝ)))).mem_nhds
            (lt_of_le_of_lt hA (by norm_num)), isOpen_interior.mem_nhds hyi] with z hz hzi
        have h1 : endCut outer z = 1 := profile_of_le (by norm_num) hz.le
        rw [hGeq z (interior_subset hzi), h1]
        exact ContinuousLinearMap.ext fun v => by simp
      rw [h₅, cornerRestrictField, gaugeField, jetPull_gaugeJet (scale_spec C _).2.2,
        hev.eq_of_nhds, hev.fderiv_eq, fderiv_comp_cornerInv hQ.contDiffOn hyi]
      rfl
    · have h0 : endCut inner =ᶠ[𝓝 y] fun _ => 0 :=
        endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num) (not_le.1 hA)
      rw [cornerRestrictField, h0.eq_of_nhds, h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
        jetPull_zero]
      simp

/-- The action on the sections. -/
def IsScaledGauge.sectionMap (hQ : IsScaledGauge C Q) :
    PuncturedSections d hC p →L[ℝ] PuncturedSections d hC p :=
  (hQ.jetMap ∘L (puncturedSpace (CR.realSubspace d) hC p).subtypeL).codRestrict _ hQ.jetMap_mem

/-- **The isomorphism of a gauge.**  Two gauges that are inverse to each other in the open strip
give isomorphisms of the sections and of the target. -/
theorem exists_gaugeEquiv (hQ : IsScaledGauge C Q) (hQ' : IsScaledGauge C Q')
    (hinv : ∀ x ∈ openStrip, ∀ v, Q' x (Q x v) = v ∧ Q x (Q' x v) = v) :
    ∃ (e : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC p)
      (e' : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)),
      (∀ η : PuncturedSections d hC p,
        ⇑(e η : Lp (TR.Jet d) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C] fun x =>
          gaugeField C Q x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x)) ∧
      ∀ f, e' f =ᵐ[puncturedMeasure C] fun x => Q x (f x) := by
  have hS : ∀ {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsScaledGauge C Q →
      IsPuncturedTerm Q := fun hQ => by
    obtain ⟨B, hB⟩ := hQ.bounded
    exact ⟨hQ.contDiffOn.continuousOn.mono interior_strip_subset,
      B, fun x hx => (hB x (interior_strip_eq_openStrip ▸ hx)).1⟩
  have hcancel : ∀ {Q Q' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hQ : IsScaledGauge C Q)
      (hQ' : IsScaledGauge C Q') (h : ∀ x ∈ openStrip, ∀ v, Q' x (Q x v) = v),
      (∀ f : Lp (Fin d → ℂ) p (puncturedMeasure C), zeroPart (hS hQ') (zeroPart (hS hQ) f) = f) ∧
      ∀ η : PuncturedSections d hC p, hQ'.sectionMap (hQ.sectionMap η) = η := by
    intro Q Q' hQ hQ' h
    refine ⟨fun f => Lp.ext ?_, fun η => Subtype.ext (Lp.ext ?_)⟩
    · filter_upwards [coeFn_zeroPart (hS hQ') (zeroPart (hS hQ) f), coeFn_zeroPart (hS hQ) f,
        ae_mem_interior C] with x h₁ h₂ hx
      rw [h₁, h₂, h x (interior_strip_eq_openStrip ▸ hx)]
    · filter_upwards [hQ'.coeFn_jetMap (hQ.sectionMap η : Lp (TR.Jet d) p (puncturedMeasure C)),
        hQ.coeFn_jetMap (η : Lp (TR.Jet d) p (puncturedMeasure C)), ae_mem_interior C]
        with x h₁ h₂ hx
      refine h₁.trans ?_
      rw [show (hQ.sectionMap η : Lp (TR.Jet d) p (puncturedMeasure C)) x = _ from h₂]
      have hx' : x ∈ openStrip := interior_strip_eq_openStrip ▸ hx
      have hdd : ∀ e v, Q' x (fderiv ℝ Q x e v) + fderiv ℝ Q' x e (Q x v) = 0 := fun e v => by
        have hd : ∀ {R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsScaledGauge C R →
            HasFDerivAt R (fderiv ℝ R x) x := fun hR =>
          (((hR.contDiffOn.mono interior_strip_subset).contDiffAt
            (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        have h1 := (hd hQ').clm_apply ((hd hQ).clm_apply (hasFDerivAt_const v x))
        have h2 : HasFDerivAt (fun y => Q' y (Q y v)) (0 : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) x :=
          (hasFDerivAt_const v x).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_openStrip.mem_nhds hx') fun y hy => h y hy v)
        simpa using congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T e) (h1.unique h2)
      simp only [gaugeField, CR.gaugeJet_apply, map_add, _root_.smul_apply, map_smul, h x hx',
        add_assoc, ← smul_add, hdd, smul_zero, add_zero, Prod.mk.eta]
  refine ⟨ContinuousLinearEquiv.equivOfInverse hQ.sectionMap hQ'.sectionMap
      (hcancel hQ hQ' fun x hx v => (hinv x hx v).1).2
      (hcancel hQ' hQ fun x hx v => (hinv x hx v).2).2,
    ContinuousLinearEquiv.equivOfInverse (zeroPart (hS hQ)) (zeroPart (hS hQ'))
      (hcancel hQ hQ' fun x hx v => (hinv x hx v).1).1
      (hcancel hQ' hQ fun x hx v => (hinv x hx v).2).1,
    fun η => hQ.coeFn_jetMap _, fun f => coeFn_zeroPart (hS hQ) f⟩

end FloerAnalysis.Punctured
