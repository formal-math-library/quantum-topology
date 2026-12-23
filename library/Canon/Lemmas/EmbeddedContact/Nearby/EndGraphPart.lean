/-
The linearised equation of a surface at its ends, and the part that is not complex linear.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndTurn
import Canon.Lemmas.EmbeddedContact.Nearby.GraphBounds

/-!
# The part of the linearised equation that is not complex linear

A surface that is complex for an almost complex structure is a graph over a holomorphic curve. Its
linearised equation is the sum of a complex linear operator and a zeroth order term. At the ends in
tubes about closed orbits the term is that of the cylinder.

## Main results

* `EmbeddedContact.graphOperator_eq`: the linearised equation in terms of the complex structure of
  the normal planes.
* `EmbeddedContact.tendsto_graphTurn_of_normalStructure`: the complex structure of the normal
  planes in the limit.
* `EmbeddedContact.IsTubeEnd.eventually_norm_graphPart_sub_le`: the term at the ends.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The derivative of the term of the equation for planes. -/
private theorem planeSlope_apply (S : ℂ × ℂ →L[ℝ] ℂ × ℂ) (L L' : ℂ →L[ℝ] ℂ) :
    planeSlope (S, L 1, L I) (L' 1, L' I) = L' 1 + I * L' I +
      I * ((S (0, L' 1)).2 - L (S (0, L' 1)).1 - L' (S (1, L 1)).1) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (.fst ℝ ℂ ℂ) (L 1, L I) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (.snd ℝ ℂ ℂ) (L 1, L I) := hasFDerivAt_snd
  have h3 := S.hasFDerivAt.comp (L 1, L I) ((hasFDerivAt_const (1 : ℂ) (L 1, L I)).prodMk h1)
  have h4 := (ofRealCLM.comp reCLM).hasFDerivAt.comp (L 1, L I) h3.fst
  have h5 := (ofRealCLM.comp imCLM).hasFDerivAt.comp (L 1, L I) h3.fst
  have h6 := ((h1.add (h2.const_mul I)).add (((h3.snd.sub (h4.mul h1)).sub
    (h5.mul h2)).const_mul I)).fderiv
  have hL (L : ℂ →L[ℝ] ℂ) (h : ℂ) : L h = h.re * L 1 + h.im * L I := by
    have h1 : h = h.re • (1 : ℂ) + h.im • I := by simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    simp
  refine (DFunLike.congr_fun h6 (L' 1, L' I)).trans ?_
  simp [hL L (S (0, L' 1)).1, hL L' (S (1, L 1)).1]
  ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {Y f : v.Domain → ℂ} {E : TangentBundle (𝓡 3) M → M}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **The linearised equation** in terms of the complex structure of the normal planes. -/
theorem graphOperator_eq (g : v.Domain → ℂ) {z : v.Domain} (hz : z ∈ v.interior)
    (h : DifferentiableAt ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z)) :
    let j := graphTurn α J X E v e Y f z
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
    graphOperator α J X E v e Y f g z =
      -(fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) (g z, 0) + I * (j (D (Y z)) -
        D (Y z * (normalStructure α J X E v e Y z (f z) (1, (fieldJet Y f z).2.1)).1))) := by
  intro j D
  set S := normalStructure α J X E v e Y z (f z)
  set L : ℂ →L[ℝ] ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z).comp (Y z • .id ℝ ℂ)
  set L' : ℂ →L[ℝ] ℂ := D.comp (Y z • .id ℝ ℂ)
  have hc (D : ℂ →L[ℝ] ℂ) : D (Y z) = D.comp (Y z • .id ℝ ℂ) 1 ∧
      D (I * Y z) = D.comp (Y z • .id ℝ ℂ) I := by
    simp [mul_comm]
  have h1 : fieldJet Y f z = (f z, L 1, L I) := Prod.ext rfl (Prod.ext (hc _).1 (hc _).2)
  have h2 : fieldJet Y g z = (g z, 0) + (0, L' 1, L' I) :=
    Prod.ext (add_zero _).symm ((Prod.ext (hc D).1 (hc D).2).trans (zero_add _).symm)
  have h3 : surfaceOperator v Y 0 g z = L' 1 + I * L' I := by
    obtain ⟨D', hD', h3⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := g) hz
    rw [h3, hD', ← (hc D).1, ← (hc D).2]
    exact add_zero _
  rw [graphOperator, h3, h2, map_add, fderiv_graphTerm_snd h, h1, planeSlope_apply, (hc D).1]
  change _ = -(_ + I * ((S (0, L' 1)).2 - L (S (0, L' 1)).1 - L' (S (1, L 1)).1))
  ring

/-- The complex structure of the normal planes is standard in the limit if the structure of the
normal discs is. -/
theorem tendsto_graphTurn_of_normalStructure {F : Filter v.Domain}
    (hS : Tendsto (fun z => normalStructure α J X E v e Y z (f z)) F (𝓝 (I • .id ℝ (ℂ × ℂ))))
    (hf : Tendsto (fieldJet Y f) F (𝓝 0)) :
    Tendsto (graphTurn α J X E v e Y f) F (𝓝 (I • .id ℝ ℂ)) := by
  let Φ (x : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ - (reCLM.smulRight x.2.2.1 + imCLM.smulRight x.2.2.2).comp
      (.fst ℝ ℂ ℂ)).comp (x.1.comp (.inr ℝ ℂ ℂ))
  have hΦ : Continuous Φ := by
    simp only [Φ]
    fun_prop
  have h1 := (hΦ.tendsto (I • .id ℝ (ℂ × ℂ), 0)).comp (hS.prodMk_nhds hf)
  have h2 : Φ (I • .id ℝ (ℂ × ℂ), 0) = I • .id ℝ ℂ := by
    ext
    simp [Φ]
  rw [h2] at h1
  exact h1.congr fun z => ContinuousLinearMap.ext fun a =>
    congrArg ((normalStructure α J X E v e Y z (f z) (0, a)).2 - ·) (mfderiv_mul_eq f z _).symm

variable {o : Manifold.Orientation (𝓡 3) M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {τ ρ θ : ℝ} {Ψ : ℝ × ℂ → M}
  {H : ℝ × ℂ → ℝ} {m : ℕ} {u : ℝ → ℂ} {p : v.Domain}

/-- **The part of the linearised equation that is not complex linear**, at an end. -/
theorem IsTubeEnd.eventually_norm_graphPart_sub_le [CompactSpace M] [T2Space M]
    (he : IsTubeEnd α J v σ e Ψ (m * τ) θ u p) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) (hp : p ∈ v.punctures)
    (hX : IsInvariantStructure X) (hX₀ : ∀ t, X (Ψ (t, 0)) = complexStructure α J (Ψ (t, 0)))
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hf0 : Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0))
    (hfX : HasComplexPlanes X (moved E v (frameSection α J v e f ())))
    {B : ℝ → ℂ →L[ℝ] ℂ} (hB : Continuous B) (hfB : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] p, ∀ q,
      ‖endTurn v p (σ p) (l p) z * fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) q +
        B (endCoordinate v p (σ p) z).im q.1‖ ≤ ε * ‖q‖) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ, let B := B (endCoordinate v p (σ p) z).im
      ‖endTurn v p (σ p) (l p) z * graphPart α J X E v e Y f δ z w -
        (1 / 2 * (B w + I * B (I * w)) + δ * (m * τ) * w)‖ ≤ ε * ‖w‖ := by
  let s (z : v.Domain) := (endCoordinate v p (σ p) z).im
  let R (w : ℂ) (z : v.Domain) : ℂ := endTurn v p (σ p) (l p) z * graphPart α J X E v e Y f δ z w -
    (1 / 2 * (B (s z) w + I * B (s z) (I * w)) + δ * (m * τ) * w)
  -- it is enough to have the limits for `1` and `I`
  suffices hR : ∀ w, (w = 1 ∨ w = I) → Tendsto (R w) (𝓝[≠] p) (𝓝 0) by
    have h1 := (hR 1 (.inl rfl)).norm.add (hR I (.inr rfl)).norm
    rw [norm_zero, add_zero] at h1
    filter_upwards [h1.eventually_le_const hε] with z hz w
    let K : ℂ →L[ℝ] ℂ := endTurn v p (σ p) (l p) z • graphPart α J X E v e Y f δ z -
      ((1 / 2 : ℂ) • (B (s z) + I • (B (s z)).comp (I • .id ℝ ℂ)) + (δ * (m * τ) : ℂ) • .id ℝ ℂ)
    have hK (w : ℂ) : R w z = K w := by
      simp [K, R]
      ring
    have hL : K w = w.re • K 1 + w.im • K I := by
      have h1 : w = w.re • (1 : ℂ) + w.im • I := by simp
      conv_lhs => rw [h1, map_add, map_smul, map_smul]
    change ‖R w z‖ ≤ _
    rw [hK, hL, ← hK, ← hK]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, mul_comm ε]
    refine (add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_im_le_norm w) (norm_nonneg _))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg w)
  intro w hw
  -- the surface near the end
  have := hv.isCurve.2.1
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcover⟩ := exists_isNormalBox hα hn hJ hE hv
  have hev : ∀ᶠ z in 𝓝[≠] p, z ∈ v.interior ∧
      DifferentiableAt ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) ∧
      (normalDeriv α J E v e Y z (f z)).IsInvertible ∧
        curveDeriv (moved E v (frameSection α J v e f ())) z (Y z) =
          normalDeriv α J E v e Y z (f z) (1, (fieldJet Y f z).2.1) := by
    filter_upwards [eventually_mem_interior p, hf0.eventually (ball_mem_nhds 0 hr)] with z hz hfz
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    have h1 : ‖f (κ j ζ)‖ < r := (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 hfz)
    have h2 := ((hbox j).hasUniformDerivBounds_of_contDiffOn (hX.contDiffOn _)).1 ⟨ζ, hζ⟩
    have h3 := curveDeriv_moved (Y := Y)
      (((hbox j).contMDiffAt_constantMove hv.isCurve.2.2.2.2.1 hζ h1).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) 1
    rw [mul_one] at h3
    exact ⟨hz, (h2.contDiffAt (isOpen_ball.mem_nhds hfz)).differentiableAt (by simp),
      (hbox j).isInvertible_normalDeriv hζ h1, h3⟩
  have hN (g : v.Domain → ℂ) (hg : Tendsto g (𝓝[≠] p) (𝓝 0)) :=
    he.tendsto_normalStructure hα hn hJ hE hv hΨ hτ hΨJ hp hX hX₀ hg
  have hf1 : Tendsto f (𝓝[≠] p) (𝓝 0) := (continuous_fst.tendsto _).comp hf0
  -- the limits at one angle
  refine tendsto_of_forall_inf_comap isCompact_Icc (im_endCoordinate_mem v p (σ p)) fun t => ?_
  set F := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
  have hF : F ≤ 𝓝[≠] p := inf_le_left
  set c := exp (2 * Real.pi * l p * t * I)
  have hc : c * conj c = 1 := by
    rw [mul_conj', norm_exp]
    simp
  have hs : Tendsto s F (𝓝 t) := tendsto_comap.mono_left inf_le_right
  have hturn : Tendsto (endTurn v p (σ p) (l p)) F (𝓝 c) := by
    have h1 : Continuous fun s : ℝ => exp (2 * Real.pi * l p * s * I) := by fun_prop
    exact (h1.tendsto t).comp hs
  have hBt : Tendsto (fun z => B (s z)) F (𝓝 (B t)) := (hB.tendsto t).comp hs
  have hD : Tendsto (fun z => fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z)) F
      (𝓝 (-(conj c • (B t).comp (.fst ℝ ℂ (ℂ × ℂ))))) := by
    have h1 : Tendsto (fun z => endTurn v p (σ p) (l p) z • fderiv ℝ (graphTerm α J X E v e Y z)
        (fieldJet Y f z) + (B (s z)).comp (.fst ℝ ℂ (ℂ × ℂ))) F (𝓝 0) := by
      refine (Metric.tendsto_nhds.2 fun ε hε => ?_).mono_left hF
      filter_upwards [hfB _ (half_pos hε)] with z hz
      rw [dist_zero_right]
      exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hz).trans_lt (half_lt_self hε)
    have h2 : Tendsto (fun z => (B (s z)).comp (.fst ℝ ℂ (ℂ × ℂ))) F
        (𝓝 ((B t).comp (.fst ℝ ℂ (ℂ × ℂ)))) :=
      ((hB.clm_comp continuous_const).tendsto t).comp hs
    have h3 := ((continuous_conj.tendsto c).comp hturn).smul (h1.sub h2)
    rw [zero_sub, smul_neg] at h3
    refine h3.congr fun z => ?_
    have h4 : conj (endTurn v p (σ p) (l p) z) * endTurn v p (σ p) (l p) z = 1 := by
      rw [conj_mul', endTurn, norm_exp]
      simp
    rw [add_sub_cancel_right, smul_smul]
    exact (congrArg (· • _) h4).trans (one_smul ℂ _)
  let S (z : v.Domain) := normalStructure α J X E v e Y z (f z)
  have hS : Tendsto S F (𝓝 (I • .id ℝ (ℂ × ℂ))) := (hN f hf1).mono_left hF
  let j := graphTurn α J X E v e Y f
  have hj : Tendsto j F (𝓝 (I • .id ℝ ℂ)) :=
    tendsto_graphTurn_of_normalStructure hS (hf0.mono_left hF)
  have hr := (tendsto_graphTurn hα hn hJ hE hv hp hX hf hf0 hfX hN w).mono_left hF
  -- the height
  have hjet : Tendsto (fun z => ((1 : ℂ), (fieldJet Y f z).2.1)) F (𝓝 (1, 0)) :=
    tendsto_const_nhds.prodMk_nhds (((continuous_fst.comp continuous_snd).tendsto
      (0 : ℂ × ℂ × ℂ)).comp (hf0.mono_left hF))
  obtain ⟨Q, G, -, hG, hQG⟩ := he.exists_tubePlanes hα hn hJ hv hΨ hτ hΨJ hp hE hf1 t
  have hG1 {x : v.Domain → ℂ × ℂ} {x₀ : ℂ} (hx : Tendsto x F (𝓝 (x₀, 0))) :
      Tendsto (fun z => (normalDeriv α J E v e Y z (f z) (x z)).1) F (𝓝 (m * τ * c * x₀).re) := by
    have h1 := ((continuous_fst.comp isBoundedBilinearMap_apply.continuous).tendsto _).comp
      (hG.prodMk_nhds hx)
    rw [Function.comp_apply, cylinderFrame_apply, ofReal_mul, ofReal_natCast] at h1
    exact h1.congr' (hQG.mono fun z hz =>
      (one_mul _).symm.trans (congrArg Prod.fst (hz.2 (x z))).symm)
  let h (z : v.Domain) := curveDeriv (moved E v (frameSection α J v e f ())) z (Y z)
  have h1 : Tendsto (fun z => (h z).1) F (𝓝 (m * τ * c * 1).re) := by
    refine (hG1 hjet).congr' ?_
    filter_upwards [hev.filter_mono hF] with z ⟨_, _, _, hz⟩
    exact congrArg Prod.fst hz.symm
  have h2 : Tendsto (fun z => (X ((constantMove α J E v e (f z)).map z).2 (h z)).1) F
      (𝓝 (m * τ * c * I).re) := by
    have h2 := (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp (hS.prodMk_nhds hjet)
    have h3 : (I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (1, 0) = (I, 0) := by simp
    rw [h3] at h2
    refine (hG1 h2).congr' ?_
    filter_upwards [hev.filter_mono hF] with z ⟨_, _, hD, hz⟩
    exact congrArg Prod.fst ((hD.self_apply_inverse _).trans (congrArg (X _) hz.symm))
  -- the term is a continuous function of these quantities
  let Φ (x : ℂ × (ℂ × ℂ × ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × ℂ × ℝ × ℝ × (ℂ →L[ℝ] ℂ)) : ℂ :=
    x.1 * ((1 / 2 : ℝ) • (-x.2.1 (w, 0) - I * x.2.2.1 (I * -(x.2.1 (x.2.2.1 w, 0) +
      I * x.2.2.2.1))) + δ • (I * (x.2.2.2.2.2.1 • w - x.2.2.2.2.1 • x.2.2.1 w))) -
    (1 / 2 * (x.2.2.2.2.2.2 w + I * x.2.2.2.2.2.2 (I * w)) + δ * (m * τ) * w)
  have hΦ : Continuous Φ := by
    simp only [Φ]
    fun_prop
  have h3 := (hΦ.tendsto _).comp (hturn.prodMk_nhds (hD.prodMk_nhds (hj.prodMk_nhds
    (hr.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds hBt))))))
  have h0 : Φ (c, -(conj c • (B t).comp (.fst ℝ ℂ (ℂ × ℂ))), I • .id ℝ ℂ, 0, (m * τ * c * 1).re,
      (m * τ * c * I).re, B t) = 0 := by
    have h4 : conj c = c.re - c.im * I := by
      apply Complex.ext <;> simp
    simp [Φ]
    linear_combination (B t w / 2 + I * B t (I * w) / 2 + δ * m * τ * w) * hc -
      (c * conj c * I * B t (I * w) / 2 + c * c.re * δ * m * τ * w) * I_mul_I -
        δ * m * τ * w * c * h4
  rw [h0] at h3
  refine h3.congr' ?_
  filter_upwards [hev.filter_mono hF] with z ⟨hz, hd, _⟩
  have h4 : graphOperator α J X E v e Y f (fun _ => w) z =
      -fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z) (w, 0) := by
    have h4 := graphOperator_eq (fun _ => w) hz hd
    rw [mfderiv_const] at h4
    refine h4.trans (congrArg Neg.neg ?_)
    exact (congrArg (_ + I * ·) ((congrArg (· - 0) (map_zero (j z))).trans (sub_zero _))).trans
      (by simp)
  have h5 := graphOperator_eq (fun z => j z w) hz hd
  let P (w : ℂ) : ℂ := (1 / 2 : ℝ) • (graphOperator α J X E v e Y f (fun _ => w) z -
    I * j z (I * graphOperator α J X E v e Y f (fun z' => j z' w) z)) +
      δ • (I * ((X ((constantMove α J E v e (f z)).map z).2 (h z)).1 • w - (h z).1 • j z w))
  have h6 : graphPart α J X E v e Y f δ z w = P w := by
    change reCLM w • P 1 + imCLM w • P I = P w
    rcases hw with rfl | rfl <;> simp
  change _ = endTurn v p (σ p) (l p) z * graphPart α J X E v e Y f δ z w - _
  rw [h6]
  simp only [P, h4, h5]
  rfl

end EmbeddedContact
