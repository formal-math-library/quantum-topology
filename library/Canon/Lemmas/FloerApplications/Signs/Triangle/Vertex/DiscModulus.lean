/-
The coefficients of a chart family along a disc read after a nearly identical change of the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps

/-!
# A modulus of continuity for the coefficients along a disc

A chart family along a disc read at the image of a map of the strip has coefficients given by the
image, the abscissa of the structure and the derivative of the map, linearly in the last.  As the
family does not depend on late times, these data may be taken in a compact set, so where the map is
near the identity in the first derivative the coefficients and their derivatives in the value are
uniformly near those of the family.

## Main results

* `FarFloer.Signs.exists_readings_disc`: the coefficients as functions of these data.
* `FarFloer.Signs.exists_modulus_disc`: the modulus.
* `FarFloer.Signs.exists_bound_disc`: the bounds.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer (strip EndomorphismPath IsAlmostComplexPath)
open HeegaardFloer.PathCoefficients (coefficients contDiffOn_coefficients)

noncomputable section

namespace FarFloer.Signs

variable {A B G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set A} {O : Set B}
  {F : A × B → G} {K : Set (A × B)}

/-- The derivative in the second variable of a smooth function is smooth in both. -/
theorem contDiffOn_fderiv_section (hS : UniqueDiffOn ℝ S) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun z : A × B => fderiv ℝ (fun b => F (z.1, b)) z.2) (S ×ˢ O) ∧
      ∀ z ∈ S ×ˢ O, DifferentiableAt ℝ (fun b => F (z.1, b)) z.2 := by
  have hs : ∀ z ∈ S ×ˢ O, HasFDerivAt (fun b => F (z.1, b))
      ((fderivWithin ℝ F (S ×ˢ O) z).comp (ContinuousLinearMap.inr ℝ A B)) z.2 := fun z hz =>
    (((hF.differentiableOn (by simp)) z hz).hasFDerivWithinAt.comp (f := Prod.mk z.1) z.2
      (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
      (fun b hb => ⟨hz.1, hb⟩)).hasFDerivAt (hO.mem_nhds hz.2)
  exact ⟨((hF.fderivWithin (hS.prod hO.uniqueDiffOn) le_rfl).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ A B))).congr fun z hz => (hs z hz).fderiv,
    fun z hz => (hs z hz).differentiableAt⟩

/-- A smooth function and its derivative in the second variable are uniformly continuous on a
compact set. -/
theorem exists_modulus_section (hS : UniqueDiffOn ℝ S) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ O)) (hK : IsCompact K) (hKS : K ⊆ S ×ˢ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ K, ∀ z' ∈ K, dist z z' < η → ‖F z - F z'‖ ≤ ε ∧
      ‖fderiv ℝ (fun b => F (z.1, b)) z.2 - fderiv ℝ (fun b => F (z'.1, b)) z'.2‖ ≤ ε := by
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hF.continuousOn.mono hKS)) ε hε
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
    ((contDiffOn_fderiv_section hS hO hF).1.continuousOn.mono hKS)) ε hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun z hz z' hz' hzz => ?_⟩
  simp only [← dist_eq_norm]
  exact ⟨(h₁ z hz z' hz' (hzz.trans_le (min_le_left _ _))).le,
    (h₂ z hz z' hz' (hzz.trans_le (min_le_right _ _))).le⟩

/-- On a compact product with a convex second factor a smooth function and its derivative in the
second variable are bounded, and the derivative is Lipschitz there. -/
theorem exists_bound_section {K₁ : Set A} {C : Set B} (hS : UniqueDiffOn ℝ S) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ O)) (hK : IsCompact (K₁ ×ˢ C)) (hKS : K₁ ×ˢ C ⊆ S ×ˢ O)
    (hC : Convex ℝ C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ K₁, ∀ b ∈ C, ‖F (a, b)‖ ≤ c ∧
      ‖fderiv ℝ (fun b => F (a, b)) b‖ ≤ c ∧ ∀ b' ∈ C,
        ‖fderiv ℝ (fun b => F (a, b)) b - fderiv ℝ (fun b => F (a, b)) b'‖ ≤ c * ‖b - b'‖ := by
  obtain ⟨hG, -⟩ := contDiffOn_fderiv_section hS hO hF
  obtain ⟨hH, hGd⟩ := contDiffOn_fderiv_section hS hO hG
  obtain ⟨c₀, hc₀⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKS)
  obtain ⟨c₁, hc₁⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKS)
  obtain ⟨c₂, hc₂⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hKS)
  refine ⟨|c₀| + |c₁| + |c₂|, by positivity, fun a ha b hb => ?_⟩
  have h0 : ‖F (a, b)‖ ≤ c₀ := hc₀ (a, b) (mk_mem_prod ha hb)
  have h1 : ‖fderiv ℝ (fun b => F (a, b)) b‖ ≤ c₁ := hc₁ (a, b) (mk_mem_prod ha hb)
  refine ⟨?_, ?_, fun b' hb' => ?_⟩
  · linarith [le_abs_self c₀, abs_nonneg c₁, abs_nonneg c₂]
  · linarith [le_abs_self c₁, abs_nonneg c₀, abs_nonneg c₂]
  · set D : B → B →L[ℝ] G := fun v => fderiv ℝ (fun w => F (a, w)) v with hD
    have hd : ∀ v ∈ C, DifferentiableAt ℝ D v := fun v hv =>
      hGd (a, v) (hKS (mk_mem_prod ha hv))
    have hb₂ : ∀ v ∈ C, ‖fderiv ℝ D v‖ ≤ |c₀| + |c₁| + |c₂| := fun v hv => by
      have h2 : ‖fderiv ℝ D v‖ ≤ c₂ := hc₂ (a, v) (mk_mem_prod ha hv)
      linarith [le_abs_self c₂, abs_nonneg c₀, abs_nonneg c₁]
    exact hC.norm_image_sub_le_of_norm_fderiv_le hd hb₂ hb' hb

/-- Cutting the time shrinks distances. -/
theorem norm_clampTime_sub_le (R : ℝ) (p p' : ℝ × ℝ) :
    ‖GLUB.clampTime R p - GLUB.clampTime R p'‖ ≤ ‖p - p'‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · simpa [GLUB.clampTime] using norm_fst_le (p - p')
  · simp only [GLUB.clampTime, Prod.snd_sub, Real.norm_eq_abs]
    refine ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simpa [sub_self] using norm_snd_le (p - p')

variable {d : ℕ}

/-- Derivatives are unique on the strip times the abscissas and the derivatives. -/
theorem uniqueDiffOn_strip_prod : UniqueDiffOn ℝ
    (strip ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ →L[ℝ] ℝ × ℝ))) :=
  ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)

/-- The cut images, abscissas, derivatives of norm at most two and values fill a compact set. -/
theorem isCompact_readings (R r : ℝ) : IsCompact
    (((Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ Icc (0 : ℝ) 1 ×ˢ
      closedBall (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 2) ×ˢ closedBall (0 : Fin d → ℂ) r) :=
  ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))).prod (isCompact_closedBall _ _)

/-- The compact set lies in the domain of the readings. -/
theorem readings_subset {r ρ : ℝ} (R : ℝ) (hr : r < ρ) :
    ((Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ Icc (0 : ℝ) 1 ×ˢ
      closedBall (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 2) ×ˢ closedBall (0 : Fin d → ℂ) r ⊆
      (strip ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ ball 0 ρ :=
  fun _ hz => ⟨⟨⟨hz.1.1.1, mem_univ _⟩, hz.1.2.1, mem_univ _⟩, closedBall_subset_ball hr hz.2⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The coefficients after a map of the strip are two smooth functions of the cut image, the
abscissa of the structure, the derivative and the value. -/
theorem exists_readings_disc (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ∃ (a : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (b : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) → Fin d → ℂ),
      ContDiffOn ℝ ∞ a ((strip ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ b ((strip ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ ball 0 ρ) ∧
      ∀ (Θ : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s : ℝ), HasFDerivAt Θ L u →
        Θ u ∈ strip → s ∈ Icc (0 : ℝ) 1 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
          GLUB.chartA (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w) =
              a ((GLUB.clampTime (R + 1) (Θ u), s, L), w) ∧
            GLUB.chartB (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w) =
              b ((GLUB.clampTime (R + 1) (Θ u), s, L), w) := by
  -- the parameters: the image, the abscissa of the structure and the derivative
  set M : Set ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) := strip ×ˢ Icc (0 : ℝ) 1 ×ˢ univ with hM
  set B := ball (0 : Fin d → ℂ) ρ
  set S := M ×ˢ B
  set π : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) :=
    fun z => (z.1.1, z.2)
  have hπ : ContDiffOn ℝ ∞ π S := contDiff_fst.fst.contDiffOn.prodMk contDiff_snd.contDiffOn
  have hπV : MapsTo π S V := fun z hz => h.subset_source ⟨hz.1.1, hz.2⟩
  obtain ⟨hA, hB⟩ := contDiffOn_chartA_chartB_family h.isOpen_source h.contMDiffOn h.isInvertible
    hπ hπV (fun z => J z.1.2.1) fun x₀ => (contDiffOn_coefficients hJ.2 x₀).comp
      (contDiff_fst.fst.snd.fst.contDiffOn.prodMk contDiff_snd.contDiffOn)
      fun b hb => ⟨hb.1.1.2.1, hb.2⟩
  obtain ⟨-, hX⟩ := contDiffOn_chartA_chartB_family h.isOpen_source h.contMDiffOn h.isInvertible
    hπ hπV (fun _ (z : X) => (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) z)) fun x₀ => (contDiffOn_const
      (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr fun b _ => by
        refine ContinuousLinearMap.ext fun v => ?_
        exact map_zero (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm b.2))
  -- the two coefficients as functions of the parameters
  set a : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun z => GLUB.chartA Φ (fun _ => J z.1.2.1) (π z) with ha
  set ξ : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) → Fin d → ℂ :=
    fun z => GLUB.chartB Φ (fun _ (z : X) => (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) z)) (π z) with hξ
  set η' := fun z => a z (ξ z - GLUB.chartB Φ (fun _ => J z.1.2.1) (π z)) with hη'
  set b := fun z => ((z.1.2.2 (1, 0)).1 • ξ z + (z.1.2.2 (1, 0)).2 • η' z) +
    a z ((z.1.2.2 (0, 1)).1 • ξ z + (z.1.2.2 (0, 1)).2 • η' z) with hb
  have hη'C : ContDiffOn ℝ ∞ η' S := hA.clm_apply (hX.sub hB)
  have hL : ∀ e : ℝ × ℝ, ContDiffOn ℝ ∞
      (fun z : ((ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) × (Fin d → ℂ) => z.1.2.2 e) S := fun e =>
    (contDiff_fst.snd.snd.clm_apply contDiff_const).contDiffOn
  have hbC : ContDiffOn ℝ ∞ b S :=
    (((hL _).fst.smul hX).add ((hL _).snd.smul hη'C)).add
      (hA.clm_apply (((hL _).fst.smul hX).add ((hL _).snd.smul hη'C)))
  -- the two coefficients after a map
  have hread : ∀ (Θ : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s : ℝ),
      HasFDerivAt Θ L u → Θ u ∈ strip → s ∈ Icc (0 : ℝ) 1 → ∀ w ∈ B,
        GLUB.chartA (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w) = a ((Θ u, s, L), w) ∧
        GLUB.chartB (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w) = b ((Θ u, s, L), w) := by
    intro Θ u L s hΘ hu hs w hw
    have hm : (Θ u, w) ∈ V := h.subset_source ⟨hu, hw⟩
    have hi := h.isInvertible _ hm
    obtain ⟨e₁, e₂⟩ := chart_coefficients_of_eventuallyEq_comp
      (Φ' := fun z => Φ (Θ z.1, z.2)) (q := (u, w)) hΘ.differentiableAt
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
      hi (EventuallyEq.refl _ _) (J s)
    refine ⟨e₁, e₂.trans ?_⟩
    rw [hΘ.fderiv]
    set β := fun e : ℝ × ℝ =>
      (GLUB.fibreDeriv Φ (Θ u, w)).inverse (GLUB.baseDeriv Φ (Θ u, w) e) with hβ
    have hlin : ∀ e : ℝ × ℝ, β e = e.1 • β (1, 0) + e.2 • β (0, 1) := fun e => by
      simp only [hβ, ← map_smul, ← map_add]
      congr 2
      simp
    have hsq : ∀ z, a ((Θ u, s, L), w) (a ((Θ u, s, L), w) z) = -z :=
      GLUB.chartA_chartA (q := (Θ u, w)) (fun _ _ => hJ.1 _ hs) hu.1 hi
    have hξ0 : ξ ((Θ u, s, L), w) = β (1, 0) := by
      simp only [hξ, π, GLUB.chartB, GLUB.flatPath, hβ]
      congr 1
      exact add_zero _
    have hB1 : GLUB.chartB Φ (fun _ => J s) (Θ u, w) =
        β (1, 0) + a ((Θ u, s, L), w) (β (0, 1)) := by
      simp only [hβ, ha, π, GLUB.chartB, GLUB.chartA, ContinuousLinearMap.comp_apply, map_add,
        hi.self_apply_inverse]
    have hη0 : η' ((Θ u, s, L), w) = β (0, 1) := by
      simp only [hη', π, hξ0, hB1, sub_add_cancel_left, map_neg, hsq, neg_neg]
    change β (L (1, 0)) + a ((Θ u, s, L), w) (β (L (0, 1))) = _
    simp only [hb, hξ0, hη0, hlin (L (1, 0)), hlin (L (0, 1))]
  -- the cut time
  have hclamp : ∀ (p : ℝ × ℝ) (s : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ), p ∈ strip → ∀ w ∈ B,
      a ((p, s, L), w) = a ((GLUB.clampTime (R + 1) p, s, L), w) ∧
      b ((p, s, L), w) = b ((GLUB.clampTime (R + 1) p, s, L), w) := by
    intro p s L hp w hw
    have hc : ∀ P, GLUB.chartA Φ (fun _ => P) (p, w) =
          GLUB.chartA Φ (fun _ => P) (GLUB.clampTime (R + 1) p, w) ∧
        GLUB.chartB Φ (fun _ => P) (p, w) =
          GLUB.chartB Φ (fun _ => P) (GLUB.clampTime (R + 1) p, w) := fun P =>
      GLUB.chart_coefficients_eq_clamp_of_ends h.time_nonneg h.isOpen_source h.contMDiffOn
        h.static_pos h.static_neg (h.subset_source ⟨hp, hw⟩)
    simp only [hb, hη', hξ, ha, π, (hc (J s)).1, (hc (J s)).2,
      (hc fun z => (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin d → ℂ) z)).2, and_self]
  exact ⟨a, b, hA, hbC, fun Θ u L s hΘ hu hs w hw =>
    ⟨(hread Θ u L s hΘ hu hs w hw).1.trans (hclamp _ _ _ hu w hw).1,
      (hread Θ u L s hΘ hu hs w hw).2.trans (hclamp _ _ _ hu w hw).2⟩⟩

/-- **The modulus along a disc.**  Where a map of the strip and its derivative are near a point and
the identity and the abscissa of the structure near that of the point, the coefficients of a chart
family along a disc read after the map, with their derivatives in the value, are uniformly near
those of the family at the point. -/
theorem exists_modulus_disc (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (Θ : ℝ × ℝ → ℝ × ℝ) (u q : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s : ℝ),
      HasFDerivAt Θ L u → Θ u ∈ strip → q ∈ strip → s ∈ Icc (0 : ℝ) 1 → |s - q.1| ≤ η →
      ‖Θ u - q‖ ≤ η → ‖L - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ η →
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖GLUB.chartA (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, v) -
            GLUB.chartA Φ J (q, v)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => GLUB.chartA (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w)) v -
            fderiv ℝ (fun w => GLUB.chartA Φ J (q, w)) v‖ ≤ ε ∧
        ‖GLUB.chartB (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, v) -
            GLUB.chartB Φ J (q, v)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => GLUB.chartB (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w)) v -
            fderiv ℝ (fun w => GLUB.chartB Φ J (q, w)) v‖ ≤ ε := by
  obtain ⟨a, b, ha, hb, hread⟩ := exists_readings_disc h hJ
  have hM := uniqueDiffOn_strip_prod
  have hK := isCompact_readings (d := d) R r
  have hKS := readings_subset (d := d) R hr
  obtain ⟨η₁, hη₁, H₁⟩ := exists_modulus_section hM isOpen_ball ha hK hKS hε
  obtain ⟨η₂, hη₂, H₂⟩ := exists_modulus_section hM isOpen_ball hb hK hKS hε
  refine ⟨min (min η₁ η₂) 2 / 2, by positivity, fun Θ u q L s hΘ hu hq hs hsq hd hL v hv => ?_⟩
  have hη1 : min (min η₁ η₂) 2 / 2 ≤ 1 := by linarith [min_le_right (min η₁ η₂) 2]
  have hR : 0 ≤ R + 1 := by linarith [h.time_nonneg]
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set z := ((GLUB.clampTime (R + 1) (Θ u), s, L), v) with hz
  set z' := ((GLUB.clampTime (R + 1) q, q.1, ContinuousLinearMap.id ℝ (ℝ × ℝ)), v) with hz'
  have hL2 : ‖L‖ ≤ 2 := by
    linarith [norm_le_norm_add_norm_sub' L (ContinuousLinearMap.id ℝ (ℝ × ℝ))]
  have hzK : z ∈ _ := mk_mem_prod (mk_mem_prod (GLUB.clampTime_mem hR hu.1)
    (mk_mem_prod hs (mem_closedBall_zero_iff.2 hL2))) hv
  have hzK' : z' ∈ _ := mk_mem_prod (mk_mem_prod (GLUB.clampTime_mem hR hq.1)
    (mk_mem_prod hq.1 (mem_closedBall_zero_iff.2 (hid.trans one_le_two)))) hv
  have hzz : dist z z' < min η₁ η₂ := by
    refine lt_of_le_of_lt ?_ (half_lt_self (lt_min hη₁ hη₂))
    have hle : min (min η₁ η₂) 2 / 2 ≤ min η₁ η₂ / 2 := by linarith [min_le_left (min η₁ η₂) 2]
    refine le_trans ?_ hle
    rw [dist_eq_norm]
    simp only [hz, hz', Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_le_iff,
      Real.norm_eq_abs]
    exact ⟨⟨(norm_clampTime_sub_le _ _ _).trans hd, hsq, hL⟩,
      (norm_nonneg _).trans hd⟩
  obtain ⟨hA₁, hA₂⟩ := H₁ z hzK z' hzK' (hzz.trans_le (min_le_left _ _))
  obtain ⟨hB₁, hB₂⟩ := H₂ z hzK z' hzK' (hzz.trans_le (min_le_right _ _))
  have hvB : v ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hr hv
  have hBn : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 v := isOpen_ball.mem_nhds hvB
  have hl := hread Θ u L s hΘ hu hs
  -- the right side: the identity
  have hr' : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      GLUB.chartA Φ J (q, w) = a (z'.1, w) ∧ GLUB.chartB Φ J (q, w) = b (z'.1, w) := fun w hw => by
    simp only [hz']
    exact hread id q _ q.1 (hasFDerivAt_id q) hq hq.1 w hw
  rw [(hl v hvB).1, (hl v hvB).2, (hr' v hvB).1, (hr' v hvB).2,
    (eventuallyEq_of_mem hBn fun w hw => (hl w hw).1).fderiv_eq,
    (eventuallyEq_of_mem hBn fun w hw => (hl w hw).2).fderiv_eq,
    (eventuallyEq_of_mem hBn fun w hw => (hr' w hw).1).fderiv_eq,
    (eventuallyEq_of_mem hBn fun w hw => (hr' w hw).2).fderiv_eq]
  exact ⟨hA₁, hA₂, hB₁, hB₂⟩

/-- **The bounds along a disc.**  After maps of the strip with derivative at most two the
coefficients of a chart family along a disc and their derivatives in the value are uniformly
bounded, and these derivatives are uniformly Lipschitz. -/
theorem exists_bound_disc (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Θ : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s : ℝ),
      HasFDerivAt Θ L u → Θ u ∈ strip → s ∈ Icc (0 : ℝ) 1 → ‖L‖ ≤ 2 →
      let A := fun w => GLUB.chartA (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w)
      let b := fun w => GLUB.chartB (fun z => Φ (Θ z.1, z.2)) (fun _ => J s) (u, w)
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ‖A v‖ ≤ B ∧ ‖fderiv ℝ A v‖ ≤ B ∧ ‖b v‖ ≤ B ∧
        ‖fderiv ℝ b v‖ ≤ B ∧ ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
          ‖fderiv ℝ A v - fderiv ℝ A v'‖ ≤ B * ‖v - v'‖ ∧
            ‖fderiv ℝ b v - fderiv ℝ b v'‖ ≤ B * ‖v - v'‖ := by
  obtain ⟨a, b, ha, hb, hread⟩ := exists_readings_disc h hJ
  obtain ⟨c₁, hc₁, H₁⟩ := exists_bound_section uniqueDiffOn_strip_prod isOpen_ball ha
    (isCompact_readings R r) (readings_subset R hr) (convex_closedBall _ _)
  obtain ⟨c₂, hc₂, H₂⟩ := exists_bound_section uniqueDiffOn_strip_prod isOpen_ball hb
    (isCompact_readings R r) (readings_subset R hr) (convex_closedBall _ _)
  refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, fun Θ u L s hΘ hu hs hL => ?_⟩
  intro A b' v hv
  have hl := hread Θ u L s hΘ hu hs
  have hp : ((GLUB.clampTime (R + 1) (Θ u), s, L) : (ℝ × ℝ) × ℝ × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) ∈ _ :=
    mk_mem_prod (GLUB.clampTime_mem (by linarith [h.time_nonneg]) hu.1)
      (mk_mem_prod hs (mem_closedBall_zero_iff.2 hL))
  have hB : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := fun w hw =>
    isOpen_ball.mem_nhds (closedBall_subset_ball hr hw)
  have eA : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, fderiv ℝ A w = fderiv ℝ _ w := fun w hw =>
    (eventuallyEq_of_mem (hB w hw) fun z hz => (hl z hz).1).fderiv_eq
  have eB : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, fderiv ℝ b' w = fderiv ℝ _ w := fun w hw =>
    (eventuallyEq_of_mem (hB w hw) fun z hz => (hl z hz).2).fderiv_eq
  obtain ⟨p₁, p₂, p₃⟩ := H₁ _ hp v hv
  obtain ⟨q₁, q₂, q₃⟩ := H₂ _ hp v hv
  refine ⟨?_, ?_, ?_, ?_, fun v' hv' => ⟨?_, ?_⟩⟩
  · exact (congrArg norm (hl v (closedBall_subset_ball hr hv)).1).trans_le (by linarith)
  · rw [eA v hv]
    linarith
  · exact (congrArg norm (hl v (closedBall_subset_ball hr hv)).2).trans_le (by linarith)
  · rw [eB v hv]
    linarith
  · rw [eA v hv, eA v' hv']
    nlinarith [p₃ v' hv', mul_nonneg hc₂ (norm_nonneg (v - v'))]
  · rw [eB v hv, eB v' hv']
    nlinarith [q₃ v' hv', mul_nonneg hc₁ (norm_nonneg (v - v'))]

end FarFloer.Signs

end
