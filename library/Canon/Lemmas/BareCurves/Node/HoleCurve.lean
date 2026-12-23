/-
Lemmas only: the domain of a curve with a hole.
-/
import Canon.Lemmas.BareCurves.PatchImage
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# The domain of a curve with a hole

A surface without a disc whose boundary circle lies on the threefold is the domain of a clean curve.

## Main results

* `BareCurves.exists_holeCurve`: the curve.
* `BareCurves.IsCurveOn.injective_mfderiv_comp`: holomorphic coordinates of a curve are immersed.
-/

open Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]

/-- Holomorphic coordinates of a curve are immersed. -/
theorem IsCurveOn.injective_mfderiv_comp {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {w : S → X} {O : Set S} (hO : IsOpen O) (hw : IsCurveOn J L w O) {δ : ℂ → S}
    {V : Set ℂ} (hV : IsOpen V) (hδ : InjOn δ V) (hδs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ δ V)
    (hδO : MapsTo δ V O) (hδi : ∀ a ∈ V, δ a ∈ (𝓡∂ 2).interior S)
    (hwδ : ∀ a ∈ V, (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a Complex.I) =
      structureAt J (w (δ a)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a (1 : ℂ)))
    {a : ℂ} (ha : a ∈ V) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a) := by
  obtain ⟨a', ε, κ, h1, h0, -, h3, h4⟩ := hw.exists_isPatch_of_mem hJ hO (hδO ha)
  have ha' : a' ∈ halfBall a' ε := ⟨h1.im_nonneg, by simpa using h1.pos⟩
  obtain ⟨q, h5, h6⟩ := exists_contMDiffAt_leftInverse (uniqueDiffOn_halfBall a' ε)
    h1.isOpenEmbedding h3 ha' h4
  let τ : ℂ → ℂ := fun b => q (δ b)
  have hδc {b : ℂ} (hb : b ∈ V) := hδs.contMDiffAt (hV.mem_nhds hb)
  have h7 : ∀ᶠ b in 𝓝 a, b ∈ V ∧ ContinuousAt q (δ b) ∧ δ b ∈ κ '' halfBall a' ε := by
    have h8 : ∀ᶠ x in 𝓝 (δ a), ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 q x := by
      rw [← h0]
      exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (h5.of_le (by simp))
    have h9 : κ '' halfBall a' ε ∈ 𝓝 (δ a) := by
      have h := h1.isOpenEmbedding.isOpen_range.mem_nhds ⟨⟨a', ha'⟩, h0⟩
      rwa [image_eq_range]
    filter_upwards [hV.mem_nhds ha, (hδc ha).continuousAt.eventually h8,
      (hδc ha).continuousAt.eventually_mem h9] with b hb hb' hb''
    exact ⟨hb, hb'.continuousAt, hb''⟩
  obtain ⟨η, hη, h8⟩ := Metric.eventually_nhds_iff_ball.1 h7
  have hτ {b : ℂ} (hb : b ∈ ball a η) : τ b ∈ halfBall a' ε ∧ κ (τ b) = δ b ∧ 0 < (τ b).im := by
    obtain ⟨hbV, -, ζ, hζ, h⟩ := h8 b hb
    have h9 : τ b = ζ := by
      show q (δ b) = ζ
      rw [← h, h6 ζ hζ]
    rw [h9]
    refine ⟨hζ, h, hζ.1.lt_of_ne fun h' => ?_⟩
    have h10 := (h1.mem_iff ζ hζ).2 h'.symm
    rw [h, ← (𝓡∂ 2).compl_interior] at h10
    exact h10 (hδi b hbV)
  have hwδd {b : ℂ} (hb : b ∈ V) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) b :=
    ((hw.contMDiffOn.contMDiffAt (hO.mem_nhds (hδO hb))).comp b (hδc hb)).mdifferentiableAt
      (by simp)
  have heq {b : ℂ} (hb : b ∈ ball a η) : (fun ζ => w (κ ζ)) ∘ τ =ᶠ[𝓝 b] fun a => w (δ a) :=
    eventually_of_mem (isOpen_ball.mem_nhds hb) fun c hc => congrArg w (hτ hc).2.1
  have hwκ {b : ℂ} (hb : b ∈ ball a η) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (κ ζ)) (τ b) :=
    (h1.contMDiffOn.contMDiffAt (halfBall_mem_nhds (hτ hb).1 (hτ hb).2.2)).mdifferentiableAt
      (by simp)
  have hτd {b : ℂ} (hb : b ∈ ball a η) : DifferentiableAt ℂ τ b := by
    obtain ⟨h9, h10, h11⟩ := hτ hb
    exact differentiableAt_parameterChange hJ
      (ContinuousAt.comp (f := δ) (h8 b hb).2.1 (hδc (h8 b hb).1).continuousAt)
      (hwδd (h8 b hb).1) (hwκ hb) (heq hb) (h1.injective _ h9 h11) (hwδ b (h8 b hb).1)
      (h1.mfderiv_eq _ h9 h11)
  have haη : a ∈ ball a η := mem_ball_self hη
  have h9 : deriv τ a ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball
    (fun b hb => (hτd hb).differentiableWithinAt) (fun b hb c hc h => hδ (h8 b hb).1 (h8 c hc).1
      ((hτ hb).2.1.symm.trans ((congrArg κ h).trans (hτ hc).2.1))) haη
  have h10 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ a ((fderiv ℂ τ a).restrictScalars ℝ) :=
    ((hτd haη).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have h11 := ((hwκ haη).hasMFDerivAt.comp a h10).congr_of_eventuallyEq (heq haη).symm
  rw [h11.mfderiv]
  have h12 : Function.Injective (fderiv ℂ τ a) := fun v v' h => by
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at h
    exact mul_right_cancel₀ h9 h
  exact (h1.injective _ (hτ haη).1 (hτ haη).2.2).comp h12

omit [FiniteDimensional ℝ E] in
/-- **Patches at the boundary of a hole.** -/
private theorem exists_isPatch_circle {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {w : S → X} {δ : ℂ → S} {V : Set ℂ} (hV : IsOpen V)
    (hδ : IsOpenEmbedding fun a : V => δ a) (hδs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ δ V)
    (hws : ∀ a ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ w (δ a))
    (hwi : ∀ a ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a))
    (hwδ : ∀ a ∈ V, (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a Complex.I) =
      structureAt J (w (δ a)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a (1 : ℂ)))
    {K : Set S} {r : ℝ} (hr : 0 < r) (hK : ∀ a ∈ V, δ a ∈ K ↔ r ≤ ‖a‖ ^ 2)
    (hL : ∀ a ∈ V, r ≤ ‖a‖ ^ 2 → (w (δ a) ∈ L ↔ ‖a‖ ^ 2 = r)) {a : ℂ} (ha : a ∈ V)
    (har : ‖a‖ ^ 2 = r) :
    ∃ ε κ, IsPatch J (fun x : K => w x) {x | w x ∈ L} 0 ε κ ∧ (κ 0 : S) = δ a ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => w (κ ζ)) (halfBall 0 ε) 0) ∧
      ∃ q : S → ℂ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q (δ a) ∧
        ∀ᶠ x in 𝓝[K] δ a, q x ∈ halfBall 0 ε ∧ (κ (q x) : S) = x := by
  classical
  have ha0 : a ≠ 0 := fun h => by
    rw [h, norm_zero, zero_pow two_ne_zero] at har
    exact hr.ne har
  let p (ζ : ℂ) : ℂ := a * Complex.exp (-Complex.I * ζ)
  have hp (ζ : ℂ) : HasDerivAt p (p ζ * -Complex.I) ζ := by
    have h := (((hasDerivAt_id ζ).const_mul (-Complex.I)).cexp).const_mul a
    refine h.congr_deriv ?_
    simp only [p, id_eq, mul_one, mul_assoc]
  have hp0 : p 0 = a := by simp [p]
  have hpn (ζ : ℂ) : ‖p ζ‖ ^ 2 = r * Real.exp (2 * ζ.im) := by
    have h : (-Complex.I * ζ).re = ζ.im := by simp
    rw [norm_mul, Complex.norm_exp, h, mul_pow, har, ← Real.exp_nat_mul]
    norm_num
  obtain ⟨ε₀, hε₀, h1⟩ := Metric.mem_nhds_iff.1
    ((hp 0).continuousAt.preimage_mem_nhds (hp0.symm ▸ hV.mem_nhds ha))
  set ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hpV : ∀ ζ ∈ ball (0 : ℂ) ε, p ζ ∈ V := fun ζ hζ => h1 (ball_subset_ball (min_le_left _ _) hζ)
  have hpi : InjOn p (ball 0 ε) := fun ζ hζ ζ' hζ' h => by
    have h2 {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) :
        -Real.pi < (-Complex.I * ζ).im ∧ (-Complex.I * ζ).im ≤ Real.pi := by
      have h3 : (-Complex.I * ζ).im = -ζ.re := by simp
      have h4 := (Complex.abs_re_le_norm ζ).trans_lt
        ((mem_ball_zero_iff.1 hζ).trans_le (min_le_right _ _))
      have h5 := abs_lt.1 h4
      rw [h3]
      constructor <;> linarith [Real.pi_gt_three]
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (h2 hζ).1 (h2 hζ).2 (h2 hζ').1 (h2 hζ').2 (mul_left_cancel₀ ha0 h))
  have hpo : IsOpenMap p := (Homeomorph.mulLeft₀ a ha0).isOpenMap.comp
    (Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ (neg_ne_zero.2 Complex.I_ne_zero)).isOpenMap)
  have ho : IsOpenEmbedding fun ζ : ball (0 : ℂ) ε => δ (p ζ) := by
    have h2 : IsOpenEmbedding fun ζ : ball (0 : ℂ) ε => p ζ :=
      .of_continuous_injective_isOpenMap
        ((continuous_iff_continuousAt.2 fun ζ => (hp ζ).continuousAt).comp continuous_subtype_val)
        (injOn_iff_injective.1 hpi) (hpo.comp isOpen_ball.isOpenMap_subtype_val)
    have h3 : IsOpenEmbedding fun ζ : ball (0 : ℂ) ε => (⟨p ζ, hpV ζ ζ.2⟩ : V) :=
      hV.isOpenEmbedding_subtypeVal.of_comp _ h2
    exact hδ.comp h3
  -- the curve in the new coordinate
  let G (ζ : ℂ) : X := w (δ (p ζ))
  let D (b : ℂ) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) b
  have hδc {b : ℂ} (hb : b ∈ V) := hδs.contMDiffAt (hV.mem_nhds hb)
  have hps : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p :=
    (contDiff_const.mul (contDiff_const.mul contDiff_id).cexp).contMDiff
  have hGs {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ G ζ :=
    (hws _ (hpV ζ hζ)).comp ζ ((hδc (hpV ζ hζ)).comp ζ hps.contMDiffAt)
  have hGD {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) (v : ℂ) :
      (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) G ζ v) = D (p ζ) (v * (p ζ * -Complex.I)) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) (p ζ) :=
      ((hws _ (hpV ζ hζ)).comp (p ζ) (hδc (hpV ζ hζ))).mdifferentiableAt (by simp)
    have h3 := h2.hasMFDerivAt.comp ζ ((hp ζ).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    exact DFunLike.congr_fun h3.mfderiv v
  have hDI {b : ℂ} (hb : b ∈ V) (v : ℂ) :
      D b (v * Complex.I) = structureAt J (w (δ b)) (D b v) := by
    have h2 : D b Complex.I = structureAt J (w (δ b)) (D b 1) := hwδ b hb
    have h3 : structureAt J (w (δ b)) (D b Complex.I) = -D b 1 := by
      rw [h2]
      exact DFunLike.congr_fun (hJ.comp_self (w (δ b))) (D b 1)
    have e1 : v * Complex.I = v.re • Complex.I - v.im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [e1, map_sub, map_smul, map_smul]
    conv_rhs => rw [e2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h3, ← h2]
    rw [smul_neg, sub_eq_add_neg]
  have hGi {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) :
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) G ζ) := fun (v v' : ℂ) h =>
    mul_right_cancel₀ (M₀ := ℂ) (mul_ne_zero (mul_ne_zero ha0 (Complex.exp_ne_zero _))
      (neg_ne_zero.2 Complex.I_ne_zero)) (hwi (p ζ) (hpV ζ hζ)
        ((hGD hζ v).symm.trans (h.trans (hGD hζ v'))))
  have hGJ {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) :
      (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) G ζ Complex.I) =
        structureAt J (G ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) G ζ (1 : ℂ)) := by
    refine (hGD hζ _).trans (Eq.trans ?_ (congrArg (structureAt J (G ζ)) (hGD hζ 1).symm))
    rw [← hDI (hpV ζ hζ), one_mul, mul_comm]
  -- the patch
  have hB : halfBall 0 ε ⊆ ball 0 ε := fun ζ hζ => mem_ball_iff_norm.2 hζ.2
  have hiff {ζ : ℂ} (hζ : ζ ∈ ball 0 ε) : δ (p ζ) ∈ K ↔ ζ ∈ halfBall 0 ε := by
    rw [hK _ (hpV ζ hζ), hpn, le_mul_iff_one_le_right hr, Real.one_le_exp_iff,
      mul_nonneg_iff_of_pos_left two_pos]
    exact ⟨fun h => ⟨h, mem_ball_iff_norm.1 hζ⟩, fun h => h.1⟩
  let κ (ζ : ℂ) : K :=
    if h : δ (p ζ) ∈ K then ⟨δ (p ζ), h⟩ else ⟨δ a, (hK a ha).2 har.ge⟩
  have hκ : ∀ ζ ∈ halfBall 0 ε, (κ ζ : S) = δ (p ζ) := fun ζ hζ =>
    congrArg Subtype.val (dif_pos ((hiff (hB hζ)).2 hζ) : κ ζ = _)
  have h0 : (0 : ℂ) ∈ halfBall 0 ε := ⟨le_rfl, by simpa using hε⟩
  have hwκ : ∀ ζ ∈ halfBall 0 ε, w (κ ζ) = G ζ := fun ζ hζ => congrArg w (hκ ζ hζ)
  have heq {ζ : ℂ} (hζ : ζ ∈ halfBall 0 ε) (h0 : 0 < ζ.im) : (fun ζ => w (κ ζ)) =ᶠ[𝓝 ζ] G :=
    eventually_of_mem (halfBall_mem_nhds hζ h0) hwκ
  refine ⟨ε, κ, ⟨hε, le_rfl, ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ h => ?_,
    fun ζ hζ h => ?_⟩, (hκ 0 h0).trans (congrArg δ hp0), ?_, ?_⟩
  · refine .of_continuous_injective_isOpenMap (continuous_induced_rng.2 ?_) (fun ζ ζ' h => ?_)
      fun U hU => ?_
    · exact (ho.continuous.comp (continuous_inclusion hB)).congr fun ζ => (hκ ζ ζ.2).symm
    · have h2 := congrArg Subtype.val h
      rw [hκ ζ ζ.2, hκ ζ' ζ'.2] at h2
      exact inclusion_injective hB (ho.injective h2)
    · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
      convert! (ho.isOpenMap _ (hO.preimage continuous_subtype_val)).preimage
        (continuous_subtype_val (p := (· ∈ K))) using 1
      ext x
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨⟨ζ, hB ζ.2⟩, hζ, (hκ ζ ζ.2).symm⟩
      · rintro ⟨ζ, hζ, h⟩
        have h2 : (ζ : ℂ) ∈ halfBall 0 ε := (hiff ζ.2).1 (h.symm.subst x.2)
        exact ⟨⟨ζ, h2⟩, hζ, Subtype.ext ((hκ ζ h2).trans h)⟩
  · show w (κ ζ) ∈ L ↔ _
    rw [hwκ ζ hζ]
    have h2 := hpV ζ (hB hζ)
    refine (hL _ h2 ((hK _ h2).1 ((hiff (hB hζ)).2 hζ))).trans ?_
    rw [hpn, mul_eq_left₀ hr.ne', Real.exp_eq_one_iff, mul_eq_zero_iff_left two_ne_zero]
  · exact (hGs (hB hζ)).contMDiffWithinAt.congr hwκ (hwκ ζ hζ)
  · rw [(heq hζ h).mfderiv_eq]
    exact hGi (hB hζ)
  · rw [(heq hζ h).mfderiv_eq]
    exact (hGJ (hB hζ)).trans (congrArg (fun x => structureAt J x _) (hwκ ζ hζ).symm)
  · rw [mfderivWithin_congr hwκ (hwκ 0 h0), mfderivWithin_eq_mfderiv
      (uniqueDiffOn_halfBall 0 ε 0 h0).uniqueMDiffWithinAt
      ((hGs (hB h0)).mdifferentiableAt (by simp))]
    exact hGi (hB h0)
  · have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => δ (p ζ)) 0 :=
      (hδc (hpV 0 (hB h0))).comp 0 hps.contMDiffAt
    have h3 := mfderiv_comp (0 : ℂ) ((hws _ (hpV 0 (hB h0))).mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))
    obtain ⟨q, hq, hq'⟩ := exists_contMDiffAt_leftInverse (κ := fun ζ => δ (p ζ))
      isOpen_ball.uniqueDiffOn ho
      (fun ζ hζ => ((hδc (hpV ζ hζ)).comp ζ hps.contMDiffAt).contMDiffWithinAt) (hB h0) (by
        rw [mfderivWithin_of_isOpen isOpen_ball (hB h0)]
        exact Function.Injective.of_comp
          ((congrArg (fun L : ℂ →L[ℝ] E => Function.Injective L) h3).mp (hGi (hB h0))))
    have h4 := ho.isOpen_range.mem_nhds ⟨⟨0, hB h0⟩, rfl⟩
    simp only [hp0] at hq h4
    refine ⟨q, hq, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h4] with x hx hx'
    obtain ⟨ζ, rfl⟩ := hx'
    have h5 := (hiff ζ.2).1 hx
    rw [hq' ζ ζ.2]
    exact ⟨h5, hκ ζ h5⟩

/-- **The domain of a curve with a hole.** -/
theorem exists_holeCurve [T2Space X] {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    {L : Set X} {u : BareMap L} {ρ r : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r < ρ ^ 2)
    {δ : ℂ → u.carrier} (hδ : IsOpenEmbedding fun a : ball (0 : ℂ) ρ => δ a)
    (hδs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ δ (ball 0 ρ))
    (hδi : ∀ a ∈ ball 0 ρ, δ a ∈ (𝓡∂ 2).interior u.carrier) {w : u.carrier → X} {s : ℝ}
    (hsr : s < r) (hw : IsCurveOn J L w (δ '' {a | ‖a‖ ^ 2 ≤ s})ᶜ)
    (hwδ : ∀ a ∈ ball 0 ρ, s < ‖a‖ ^ 2 →
      (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a Complex.I) =
        structureAt J (w (δ a)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a (1 : ℂ)))
    (hwi : ∀ x ∉ δ '' {a | ‖a‖ ^ 2 < r}, w x ∈ L ↔
      x ∈ (𝓡∂ 2).boundary u.carrier ∪ δ '' {a | ‖a‖ ^ 2 = r})
    (hww : InjOn w (δ '' {a | ‖a‖ ^ 2 < r})ᶜ) :
    ∃ (v : BareMap L) (f : u.carrier → v.carrier), v.IsHolomorphic (fun _ => J) ∧
      IsClean E v ∧ ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ f (δ '' {a | ‖a‖ ^ 2 < r})ᶜ ∧
      BijOn f (δ '' {a | ‖a‖ ^ 2 < r})ᶜ univ ∧
      (∀ x ∉ δ '' {a | ‖a‖ ^ 2 < r}, v.toFun (f x) = w x) ∧
      ∀ x ∉ δ '' {a | ‖a‖ ^ 2 ≤ r}, (BorderedRiemannSurface.orientation u.carrier).PreservesAt
        (BorderedRiemannSurface.orientation v.carrier) f x := by
  classical
  have hδi' : InjOn δ (ball 0 ρ) := injOn_iff_injective.2 hδ.injective
  have hball {a : ℂ} {t : ℝ} (ha : ‖a‖ ^ 2 ≤ t) (ht : t < ρ ^ 2) : a ∈ ball 0 ρ := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 hρ.le (ha.trans_lt ht)
  have hcl {t : ℝ} (ht : t < ρ ^ 2) : IsClosed (δ '' {a | ‖a‖ ^ 2 ≤ t}) :=
    (((isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
      (isClosed_le (continuous_norm.pow 2) continuous_const) fun a ha =>
        ball_subset_closedBall (hball ha ht)).image_of_continuousOn
      (hδs.continuousOn.mono fun a ha => hball ha ht)).isClosed
  set K : Set u.carrier := (δ '' {a | ‖a‖ ^ 2 < r})ᶜ
  have hK : IsClosed K := by
    refine IsOpen.isClosed_compl ?_
    convert! hδ.isOpenMap _ ((isOpen_lt (continuous_norm.pow 2) continuous_const).preimage
      continuous_subtype_val (t := {a : ℂ | ‖a‖ ^ 2 < r})) using 1
    ext x
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, hball (le_of_lt ha) hrρ⟩, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  set O : Set u.carrier := (δ '' {a | ‖a‖ ^ 2 ≤ s})ᶜ
  have hO : IsOpen O := (hcl (hsr.trans hrρ)).isOpen_compl
  set N : Set u.carrier := (δ '' {a | ‖a‖ ^ 2 ≤ r})ᶜ
  have hN : IsOpen N := (hcl hrρ).isOpen_compl
  have hNK : N ⊆ K := compl_subset_compl.2 (image_mono fun a (ha : ‖a‖ ^ 2 < r) => ha.le)
  have hKO : K ⊆ O := compl_subset_compl.2 (image_mono fun a ha => lt_of_le_of_lt ha hsr)
  -- the disc off the smaller disc
  let V : Set ℂ := ball 0 ρ ∩ {a | s < ‖a‖ ^ 2}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (continuous_norm.pow 2))
  have hVO : MapsTo δ V O := fun a ha h => not_le.2 (show s < ‖a‖ ^ 2 from ha.2)
    ((hδi'.mem_image_iff (fun b hb => hball hb (hsr.trans hrρ)) ha.1).1 h)
  have hδV : IsOpenEmbedding fun a : V => δ a := by
    have h : IsOpenEmbedding fun a : V => (⟨a, a.2.1⟩ : ball (0 : ℂ) ρ) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.of_comp _ hV.isOpenEmbedding_subtypeVal
    exact hδ.comp h
  have hws : ∀ a ∈ V, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ w (δ a) := fun a ha =>
    hw.contMDiffOn.contMDiffAt (hO.mem_nhds (hVO ha))
  have hbK {a : ℂ} (ha : a ∈ ball 0 ρ) : δ a ∈ K ↔ r ≤ ‖a‖ ^ 2 :=
    (not_congr (hδi'.mem_image_iff (fun b hb => hball (le_of_lt hb) hrρ) ha)).trans
      (not_lt : ¬ ‖a‖ ^ 2 < r ↔ _)
  have hVL : ∀ a ∈ V, r ≤ ‖a‖ ^ 2 → (w (δ a) ∈ L ↔ ‖a‖ ^ 2 = r) := fun a ha har => by
    have h := hδi a ha.1
    rw [← (𝓡∂ 2).compl_boundary] at h
    rw [hwi _ ((hbK ha.1).2 har), mem_union, or_iff_right h]
    exact hδi'.mem_image_iff (fun b hb => hball (le_of_eq hb) hrρ) ha.1
  have hVi : ∀ a ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a => w (δ a)) a) :=
    fun a ha => hw.injective_mfderiv_comp hJ hO hV (hδi'.mono inter_subset_left)
      (hδs.mono inter_subset_left) hVO (fun a ha => hδi a ha.1) (fun a ha => hwδ a ha.1 ha.2) ha
  have hKN {x : u.carrier} (hx : x ∈ K) (hxN : x ∉ N) : ∃ a ∈ ball 0 ρ, ‖a‖ ^ 2 = r ∧ δ a = x := by
    obtain ⟨a, ha, rfl⟩ := not_not.1 hxN
    exact ⟨a, hball ha hrρ, le_antisymm ha ((hbK (hball ha hrρ)).1 hx), rfl⟩
  have hcirc {a : ℂ} (ha : a ∈ ball 0 ρ) (har : ‖a‖ ^ 2 = r) :=
    exists_isPatch_circle hJ hV hδV (hδs.mono inter_subset_left) hws hVi
      (fun a ha => hwδ a ha.1 ha.2) hr (fun a ha => hbK ha.1) hVL ⟨ha, hsr.trans_eq har.symm⟩ har
  -- the curve
  have hx₀ : δ √r ∈ K := by
    have h1 : ‖(√r : ℂ)‖ ^ 2 = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.le]
    exact (hbK (hball h1.le hrρ)).2 h1.ge
  let g (x : u.carrier) : K := if h : x ∈ K then ⟨x, h⟩ else ⟨δ √r, hx₀⟩
  have hg {x : u.carrier} (hx : x ∈ K) : g x = ⟨x, hx⟩ := dif_pos hx
  have hgN : IsOpenEmbedding fun x : N => g x := by
    have h1 (x : N) : (g x : u.carrier) = x := congrArg Subtype.val (hg (hNK x.2))
    refine ⟨.of_comp (continuous_induced_rng.2 (continuous_subtype_val.congr fun x => (h1 x).symm))
      continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ (fun x : N => g x) = Subtype.val from funext h1]
      exact .subtypeVal
    · convert! hN.preimage (continuous_subtype_val (p := (· ∈ K))) using 1
      ext x
      refine ⟨?_, fun h => ⟨⟨x, h⟩, hg x.2⟩⟩
      rintro ⟨y, rfl⟩
      exact (h1 y).symm.subst (motive := (· ∈ N)) y.2
  have hNL : ∀ x ∈ N, w x ∈ L → x ∈ (𝓡∂ 2).boundary u.carrier := fun x hx h =>
    ((hwi x (hNK hx)).1 h).resolve_right fun ⟨a, ha, h⟩ => hx ⟨a, le_of_eq ha, h⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨v, e, h1, h2, h3, h4⟩ := exists_isClean_of_isPatch hJ (L := L) (f := fun x : K => w x)
    (injOn_iff_injective.1 hww) (by
      rintro ⟨x, hx⟩
      by_cases hxN : x ∈ N
      · obtain ⟨a, ε, κ, -, rfl, -, -, h1, h2⟩ := hw.exists_isPatch_comp hJ hO hN (hNK.trans hKO)
          hgN (f := fun x : K => w x) (fun y hy => by rw [hg (hNK hy)]) hNL hxN
        exact ⟨a, ε, _, h1, hg hx, h2⟩
      · obtain ⟨a, ha, har, rfl⟩ := hKN hx hxN
        obtain ⟨ε, κ, h1, h2, h3, -⟩ := hcirc ha har
        exact ⟨0, ε, κ, h1, Subtype.ext h2, h3⟩)
  have h5 {x : u.carrier} (hx : x ∈ N) := hw.contMDiffAt_and_preservesAt hJ hO hN (hNK.trans hKO)
    hgN (f := fun x : K => w x) (fun y hy => by rw [hg (hNK hy)]) hNL h1 h3 h4 hx
  refine ⟨v, fun x => e (g x), h1, h2, fun x hx => ?_, ⟨mapsTo_univ _ _, fun x hx y hy h => ?_,
    fun p _ => ?_⟩, fun x hx => (h3 _).trans (congrArg (fun y : K => w y) (hg hx)),
    fun x hx => (h5 hx).2⟩
  · by_cases hxN : x ∈ N
    · exact (h5 hxN).1.contMDiffWithinAt
    · obtain ⟨a, ha, har, rfl⟩ := hKN hx hxN
      obtain ⟨ε, κ, h6, -, -, q, hq, hq'⟩ := hcirc ha har
      have h7 : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => e (κ (q x))) {x | q x ∈ halfBall 0 ε}
          (δ a) := ContMDiffWithinAt.comp (g := fun ζ => e (κ ζ)) (f := q) (δ a)
        (h4 0 ε κ h6 _ (hq'.self_of_nhdsWithin hx).1) hq.contMDiffWithinAt fun x hx => hx
      have h8 : ∀ᶠ x in 𝓝[K] δ a, e (g x) = e (κ (q x)) := by
        filter_upwards [self_mem_nhdsWithin, hq'] with x hx hx'
        rw [hg hx]
        exact congrArg e (Subtype.ext hx'.2.symm)
      exact (h7.mono_of_mem_nhdsWithin (hq'.mono fun x hx => hx.1)).congr_of_eventuallyEq h8
        (h8.self_of_nhdsWithin hx)
  · have h6 := e.injective h
    rw [hg hx, hg hy] at h6
    exact congrArg Subtype.val h6
  · obtain ⟨x, rfl⟩ := e.surjective p
    exact ⟨x, x.2, congrArg e (hg x.2)⟩

end BareCurves
