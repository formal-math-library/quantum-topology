/-
The equation of the holomorphic curves near a given one, for near almost complex structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphBounds
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ChartEndomorphisms

/-!
# The equation of near curves for near structures

The holomorphic curves near an immersed curve are the solutions of an equation
`df(Y) + i df(iY) = R (z, f, df)`, and the derivative of `R` at zero is that of the normal operator
of the curve.  For almost complex structures near the given one the derivatives of `R` near zero are
still near it, uniformly over the whole surface.

## Main results

* `EmbeddedContact.IsNormalBox.exists_norm_fderiv_graphTerm_sub_le`: the derivative of `R` depends
  continuously on the structure.
* `EmbeddedContact.exists_forall_norm_fderiv_graphTerm_add_le`: **the linear part** of the equation.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter FloerAnalysis HeegaardFloer Manifold3
open Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The term of the equation for planes is affine in the structure. -/
private theorem planeTerm_eq_add {c : ℝ} (hc : c ≠ 0) (S S' : ℂ × ℂ →L[ℝ] ℂ × ℂ) (P : ℂ × ℂ) :
    planeTerm S' P = planeTerm S P + c • (planeTerm (c⁻¹ • (S' - S)) P - (P.1 + I * P.2)) := by
  have h : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [planeTerm, real_smul, smul_apply, sub_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
  push_cast
  field_simp
  ring

/-- Differences in units of their size. -/
private theorem norm_inv_smul_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : V → W} {y : V} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (h : ‖f y - g y‖ ≤ c ∧ ‖fderiv ℝ f y - fderiv ℝ g y‖ ≤ c) :
    ‖(c⁻¹ • (f - g)) y‖ ≤ 1 ∧ ‖fderiv ℝ (c⁻¹ • (f - g)) y‖ ≤ 1 := by
  rwa [fderiv_const_smul (hf.sub hg), fderiv_sub hf hg, Pi.smul_apply, norm_smul, norm_smul,
    norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_one₀ hc, inv_mul_le_one₀ hc]

/-- Maps whose difference is a linear function of that of two other maps. -/
private theorem norm_sub_le_of_eq_add {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] {f f' : V → W}
    {g g' : V → G} {y : V} {c : ℝ} {Φ : G →L[ℝ] W} (hΦ : ∀ L, ‖Φ L‖ ≤ ‖L‖)
    (h : ∀ y, f' y = f y + Φ (g' y - g y)) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (hg' : DifferentiableAt ℝ g' y)
    (hc : ‖g' y - g y‖ ≤ c ∧ ‖fderiv ℝ g' y - fderiv ℝ g y‖ ≤ c) :
    ‖f' y - f y‖ ≤ c ∧ ‖fderiv ℝ f' y - fderiv ℝ f y‖ ≤ c := by
  have h1 := (hf.hasFDerivAt.add (Φ.hasFDerivAt.comp y
    (hg'.hasFDerivAt.sub hg.hasFDerivAt))).congr_of_eventuallyEq (.of_forall h)
  rw [h, h1.fderiv, add_sub_cancel_left, add_sub_cancel_left]
  exact ⟨(hΦ _).trans hc.1, ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hc.1)
    fun a => (hΦ _).trans (ContinuousLinearMap.le_of_opNorm_le _ hc.2 a)⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {v : Parametrisation M} {e : v.Domain → ℝ × Space} {E : TangentBundle (𝓡 3) M → M}
  {Y : v.Domain → ℂ} {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ}

/-- **The derivatives of the equations** depend continuously on the structure. -/
theorem IsNormalBox.exists_norm_fderiv_graphTerm_sub_le (h : IsNormalBox α J E v e Y r x₀ κ Ω) :
    ∃ K, 0 ≤ K ∧ ∃ C, IsCompact C ∧ C ⊆ (extChartAt (𝓡 3) x₀).target ∧
      ∀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space,
        ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target →
        ContDiffOn ℝ ∞ (chartStructure X' x₀) (extChartAt (𝓡 3) x₀).target → ∀ ε > 0,
        (∀ y ∈ C, ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ ≤ ε ∧
          ‖fderiv ℝ (chartStructure X' x₀) y - fderiv ℝ (chartStructure X x₀) y‖ ≤ ε) →
        ∀ ζ ∈ Ω, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r →
          let R := graphTerm α J X E v e Y (κ ζ)
          let R' := graphTerm α J X' E v e Y (κ ζ)
          DifferentiableAt ℝ R q → DifferentiableAt ℝ R' q ∧
            ‖fderiv ℝ R' q - fderiv ℝ R q‖ ≤ K * ε := by
  obtain ⟨U, hU, hUc, hUT, hm⟩ := h.exists_isOpen
  let 𝒳 := {X : M → ℝ × Space →L[ℝ] ℝ × Space //
    ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target ∧
      ∀ y ∈ U, ‖chartStructure X x₀ y‖ ≤ 1 ∧ ‖fderiv ℝ (chartStructure X x₀) y‖ ≤ 1}
  have h1 : HasUniformDerivBounds 1 (fun X : 𝒳 => chartStructure X.1 x₀) U :=
    hasUniformDerivBounds_one hU (K := 1) (fun X => (X.2.1.mono (subset_closure.trans hUT)).of_le
      (by simp)) (fun X y hy => (X.2.2 y hy).1) fun X y hy => (X.2.2 y hy).2
  obtain ⟨K, hK0, hK⟩ := h.exists_graphTerm_bounds (fun X : 𝒳 => X.2.1)
    (h.hasUniformDerivBounds_normalStructure hU h1 hm)
  let A : ℂ × ℂ × ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (I • ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (.snd ℝ ℂ (ℂ × ℂ))
  refine ⟨K + ‖A‖, by positivity, closure U, hUc, hUT, fun X X' hX hX' ε hε hXX ζ hζ q hq => ?_⟩
  intro R R' hR
  let B (x : M) : ℝ × Space →L[ℝ] ℝ × Space := ε⁻¹ • (X' x - X x)
  have h2 : chartStructure B x₀ = ε⁻¹ • (chartStructure X' x₀ - chartStructure X x₀) := by
    ext1 y
    simp [chartStructure, B]
  have h3 (w : ℂ) : normalStructure α J B E v e Y (κ ζ) w =
      ε⁻¹ • (normalStructure α J X' E v e Y (κ ζ) w - normalStructure α J X E v e Y (κ ζ) w) := by
    simp [normalStructure, B]
  have hB : B ∈ {X : M → ℝ × Space →L[ℝ] ℝ × Space |
    ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target ∧
      ∀ y ∈ U, ‖chartStructure X x₀ y‖ ≤ 1 ∧ ‖fderiv ℝ (chartStructure X x₀) y‖ ≤ 1} := by
    rw [mem_ofPred_eq, h2]
    refine ⟨(hX'.sub hX).const_smul ε⁻¹, fun y hy => ?_⟩
    have hy' := subset_closure hy
    have h4 {X : M → ℝ × Space →L[ℝ] ℝ × Space}
        (hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target) :
        DifferentiableAt ℝ (chartStructure X x₀) y :=
      (hX.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hUT hy'))).differentiableAt (by simp)
    exact norm_inv_smul_sub_le hε (h4 hX') (h4 hX) (hXX y hy')
  have h4 := hK ⟨B, hB⟩ ζ hζ q hq
  have h5 (q : ℂ × ℂ × ℂ) : R' q = R q + ε • (graphTerm α J B E v e Y (κ ζ) q - A q) := by
    have h6 := planeTerm_eq_add hε.ne' (normalStructure α J X E v e Y (κ ζ) q.1)
      (normalStructure α J X' E v e Y (κ ζ) q.1) q.2
    rw [← h3] at h6
    exact h6
  have h6 : HasFDerivAt R' _ q := (hR.hasFDerivAt.add ((h4.1.hasFDerivAt.sub
    A.hasFDerivAt).const_smul ε)).congr_of_eventuallyEq (.of_forall h5)
  refine ⟨h6.differentiableAt, ?_⟩
  rw [h6.fderiv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_left h4.2.1 _)) hε.le

/-- The structures of the symplectisation are as near as those on the contact planes. -/
private theorem norm_chartStructure_sub_le {J J' : EndomorphismField (𝓡 3) M} {y : Space} {c : ℝ}
    (hJ : DifferentiableAt ℝ (chartEndomorphism J x₀) y)
    (hJ' : DifferentiableAt ℝ (chartEndomorphism J' x₀) y)
    (hX : DifferentiableAt ℝ (chartStructure (complexStructure α J) x₀) y)
    (h : ‖chartEndomorphism J' x₀ y - chartEndomorphism J x₀ y‖ ≤ c ∧
      ‖fderiv ℝ (chartEndomorphism J' x₀) y - fderiv ℝ (chartEndomorphism J x₀) y‖ ≤ c) :
    let S (J : EndomorphismField (𝓡 3) M) := chartStructure (complexStructure α J) x₀
    ‖S J' y - S J y‖ ≤ c ∧ ‖fderiv ℝ (S J') y - fderiv ℝ (S J) y‖ ≤ c := by
  intro S
  let Φ : (Space →L[ℝ] Space) →L[ℝ] ℝ × Space →L[ℝ] ℝ × Space :=
    (ContinuousLinearMap.compL ℝ _ _ _ (.inr ℝ ℝ Space)).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip (.snd ℝ ℝ Space))
  have hΦ (L) : ‖Φ L‖ ≤ ‖L‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun w => by
    have h1 : Φ L w = (0, L w.2) := rfl
    rw [h1, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (L.le_opNorm w.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg L))
  exact norm_sub_le_of_eq_add hΦ (fun y => eq_add_of_sub_eq' (ContinuousLinearMap.ext fun w =>
    structureInChart_sub_apply J J' x₀ y w)) hX hJ hJ' h

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The linear part** of the equation of the complex surfaces near a curve, for the structures
near a given one. -/
theorem exists_forall_norm_fderiv_graphTerm_add_le (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hv : IsFramedCurve α J.1 v σ l e X T A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < δ →
      let R := graphTerm α J.1 (complexStructure α J'.1) E v e X z
      DifferentiableAt ℝ R q ∧ ∀ q', ‖fderiv ℝ R q q' + T z q'.1‖ ≤ ε * ‖q'‖ := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn J.2 hE hv
  obtain ⟨K₀, r₀, hK₀, hr₀, h0⟩ := exists_norm_fderiv_graphTerm_add_le hα hn J.2 hE hv
  choose K hK C hC hCT hd using fun j => (hbox j).exists_norm_fderiv_graphTerm_sub_le
  obtain ⟨K₁, hK₁⟩ := (finite_range K).bddAbove
  obtain ⟨ε₁, hε₁, hKε₁⟩ := exists_pos_mul_lt (half_pos hε) K₁
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt (half_pos hε) K₀
  refine ⟨min δ (min r r₀), by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun j =>
    eventually_norm_chartEndomorphism_sub_le J (hC j) (hCT j) hε₁] with J' hJ' z hz q hq
  intro R
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  have hs (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :=
    (isStableStructure_of_isContactForm hα J.2).contDiffOn_chartStructure (x₀ j)
  obtain ⟨h1, h2⟩ := h0 _ hz q (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set R₀ := graphTerm α J.1 (complexStructure α J.1) E v e X (κ j ζ)
  have h3 := hd j (complexStructure α J.1) (complexStructure α J'.1) (hs J) (hs J') ε₁ hε₁
    (fun y hy => ?_) ζ hζ q (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))) h1
  · refine ⟨h3.1, fun q' => ?_⟩
    have h4 : fderiv ℝ R q q' + T (κ j ζ) q'.1 = (fderiv ℝ R q - fderiv ℝ R₀ q) q' +
        (fderiv ℝ R₀ q + (T (κ j ζ)).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) q' := by
      simp
      ring
    rw [h4]
    refine (norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ h3.2 q')
      (ContinuousLinearMap.le_of_opNorm_le _ h2 q')).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg q')
    have h5 := mul_le_mul_of_nonneg_right (hK₁ (mem_range_self j)) hε₁.le
    have h6 := mul_le_mul_of_nonneg_left (hq.le.trans (min_le_left _ _)) hK₀
    linarith
  · have h4 {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} :
        DifferentiableAt ℝ (chartEndomorphism J.1 (x₀ j)) y :=
      ((J.2.1 (x₀ j)).contDiffAt ((isOpen_extChartAt_target (x₀ j)).mem_nhds
        (hCT j hy))).differentiableAt (by simp)
    exact norm_chartStructure_sub_le h4 h4 (((hs J).contDiffAt ((isOpen_extChartAt_target
      (x₀ j)).mem_nhds (hCT j hy))).differentiableAt (by simp)) (hJ' j y hy)

end EmbeddedContact
