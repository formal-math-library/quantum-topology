/-
The equation of the complex surfaces near a holomorphic curve has bounded coefficients.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds
import Canon.Lemmas.EmbeddedContact.Nearby.GraphRemainder
import Canon.Lemmas.EmbeddedContact.Nearby.TameTerm

/-!
# Bounds for the equation of complex surfaces

We change the almost complex structure of a symplectisation in thin tubes about closed orbits.  The
complex surfaces near a holomorphic curve are still the solutions of equations
`df(Y) + i df(iY) = R (z, f, df)`, where `R` and its first derivatives are bounded, with the same
constants for all changes, and `R` depends only a little on the derivative of `f`.

## Main results

* `EmbeddedContact.exists_forall_isTameTerm`: the terms of the equations are tame.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Manifold Manifold3 Metric Set
open EmbeddedContact.Flat (IsContactTube)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The derivative of the term of the equation for planes, in the plane. -/
def planeSlope (y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ := fderiv ℝ (planeTerm y.1) y.2

theorem hasFDerivAt_planeTerm_snd (y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ) :
    HasFDerivAt (planeTerm y.1) ((fderiv ℝ (fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ =>
      planeTerm y.1 y.2) y).comp (.inr ℝ _ _)) y.2 :=
  HasFDerivAt.comp (f := fun P => (y.1, P)) y.2
    (contDiff_planeTerm.differentiable one_ne_zero y).hasFDerivAt
    (hasFDerivAt_prodMk_right y.1 y.2)

theorem contDiff_planeSlope {n : ℕ∞} : ContDiff ℝ n planeSlope := by
  rw [show planeSlope = fun y => _ from funext fun y => (hasFDerivAt_planeTerm_snd y).fderiv]
  exact (contDiff_planeTerm.fderiv_right (n := ∞) (by exact_mod_cast le_top)).clm_comp
    contDiff_const

theorem planeSlope_eq_zero {S : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hS : ∀ x, S x = (I * x.1, I * x.2))
    (P : ℂ × ℂ) : planeSlope (S, P) = 0 := by
  have h : planeTerm S = fun _ => 0 := funext fun P => by
    simp only [planeTerm, hS, mul_one, I_re, I_im, ofReal_zero, ofReal_one]
    linear_combination P.1 * I_mul_I
  rw [planeSlope, h]
  exact fderiv_const_apply 0

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The slope of the equation in the derivative. -/
theorem fderiv_graphTerm_snd {X : M → ℝ × Space →L[ℝ] ℝ × Space} {z : v.Domain} {q : ℂ × ℂ × ℂ}
    (h : DifferentiableAt ℝ (graphTerm α J X E v e Y z) q) (P : ℂ × ℂ) :
    fderiv ℝ (graphTerm α J X E v e Y z) q (0, P) =
      planeSlope (normalStructure α J X E v e Y z q.1, q.2) P :=
  (DFunLike.congr_fun (HasFDerivAt.comp (f := fun P => (q.1, P)) q.2 h.hasFDerivAt
    (hasFDerivAt_prodMk_right q.1 q.2)).fderiv P).symm

section Boxes

variable {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ} (h : IsNormalBox α J E v e Y r x₀ κ Ω)
include h

/-- The terms of the equations are smooth in coordinates. -/
theorem IsNormalBox.contDiffOn_graphTerm {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ × ℂ × ℂ => graphTerm α J X E v e Y (κ x.1) x.2)
      (Ω ×ˢ ball 0 r) := by
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℂ × ℂ × ℂ => (x.1, x.2.1) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun x : ℂ × ℂ × ℂ × ℂ => x.2.2 := by fun_prop
  exact contDiff_planeTerm.comp_contDiffOn (((h.contDiffOn_normalStructure hX).comp h1.contDiffOn
    fun x hx => ⟨hx.1, mem_ball_zero_iff.2 ((norm_fst_le x.2).trans_lt
      (mem_ball_zero_iff.1 hx.2))⟩).prodMk h2.contDiffOn)

/-- The terms of the equations are smooth. -/
theorem IsNormalBox.contMDiffAt_graphTerm {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target) {ζ : ℂ} (hζ : ζ ∈ Ω)
    {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun x : v.Domain × ℂ × ℂ × ℂ => graphTerm α J X E v e Y x.1 x.2) (κ ζ, q) := by
  obtain ⟨b, hκ, -⟩ := h.exists_isCoordinate
  obtain ⟨Φ, hΦ, hΦs, hΦκ⟩ := hκ.exists_inverse hζ
  have h1 := ((h.contDiffOn_graphTerm hX).contDiffAt ((hκ.isOpen.prod isOpen_ball).mem_nhds
    (show (ζ, q) ∈ _ from ⟨hζ, mem_ball_zero_iff.2 hq⟩))).contMDiffAt
  rw [← hΦ] at h1
  have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ × ℂ × ℂ) ∞
      (fun x : v.Domain × ℂ × ℂ × ℂ => (Φ x.1, x.2)) (κ ζ, q) :=
    (ContMDiffAt.comp (κ ζ, q) hΦs contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine (ContMDiffAt.comp (κ ζ, q) h1 h2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hΦκ] with x hx
  change _ = graphTerm α J X E v e Y (κ (Φ x.1)) x.2
  rw [hx]

/-- Bounds for the terms of the equations, with the same constant for a family of structures. -/
theorem IsNormalBox.exists_graphTerm_bounds {ι : Type*} {X : ι → M → ℝ × Space →L[ℝ] ℝ × Space}
    (hXs : ∀ i, ContDiffOn ℝ ∞ (chartStructure (X i) x₀) (extChartAt (𝓡 3) x₀).target)
    (hX : HasUniformDerivBounds 1 (fun i (x : ℂ × ℂ) =>
      normalStructure α J (X i) E v e Y (κ x.1) x.2) (Ω ×ˢ ball 0 r)) :
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ ζ ∈ Ω, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r →
      let R (z : v.Domain) := graphTerm α J (X i) E v e Y z
      let dR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) (κ ζ)
      DifferentiableAt ℝ (R (κ ζ)) q ∧ ‖fderiv ℝ (R (κ ζ)) q‖ ≤ K ∧
      (∀ q', ‖q'‖ < r → ∀ P, ‖fderiv ℝ (R (κ ζ)) q (0, P) - fderiv ℝ (R (κ ζ)) q' (0, P)‖ ≤
        K * ‖q - q'‖ * ‖P‖) ∧ ‖dR (Y (κ ζ))‖ ≤ K ∧ ‖dR (I * Y (κ ζ))‖ ≤ K := by
  obtain ⟨b, hκ, hb⟩ := h.exists_isCoordinate
  have hB : IsOpen (Ω ×ˢ ball (0 : ℂ × ℂ × ℂ) r) := hκ.isOpen.prod isOpen_ball
  obtain ⟨K₁, hK₁0, hK₁⟩ :=
    (h.hasUniformDerivBounds_graphTerm hX).exists_norm_fderivWithin_le le_rfl hB.uniqueDiffOn
  have hS := h.hasUniformDerivBounds_comp contDiff_planeSlope hX
  obtain ⟨K₂, hK₂0, hK₂⟩ := hS.exists_norm_fderivWithin_le le_rfl hB.uniqueDiffOn
  obtain ⟨K₃, hK₃⟩ : ∃ K, ∀ ζ ∈ Ω, ‖(conj (b ζ))⁻¹‖ ≤ K := by
    obtain ⟨B, hB, hB', hbB⟩ := hb.exists_isCompact
    obtain ⟨K, hK⟩ := hB'.exists_bound_of_continuousOn (f := fun z : ℂ => z⁻¹)
      (continuousOn_inv₀.mono hB)
    exact ⟨K, fun ζ hζ => by simpa using hK _ (hbB hζ)⟩
  refine ⟨max K₁ (max K₂ (K₁ * K₃)), hK₁0.trans (le_max_left _ _), fun i ζ hζ q hq => ?_⟩
  intro R dR
  have hmem {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) : (ζ, q) ∈ Ω ×ˢ ball (0 : ℂ × ℂ × ℂ) r :=
    ⟨hζ, mem_ball_zero_iff.2 hq⟩
  let F (x : ℂ × ℂ × ℂ × ℂ) : ℂ := graphTerm α J (X i) E v e Y (κ x.1) x.2
  have hF {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) : HasFDerivAt F (fderiv ℝ F (ζ, q)) (ζ, q) :=
    (((h.contDiffOn_graphTerm (hXs i)).contDiffAt (hB.mem_nhds (hmem hq))).differentiableAt
      (by simp)).hasFDerivAt
  have hD : ‖fderiv ℝ F (ζ, q)‖ ≤ K₁ := by
    rw [← fderivWithin_of_isOpen hB (hmem hq)]
    exact hK₁ i _ (hmem hq)
  have hR {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) :
      HasFDerivAt (R (κ ζ)) ((fderiv ℝ F (ζ, q)).comp (.inr ℝ ℂ (ℂ × ℂ × ℂ))) q :=
    HasFDerivAt.comp (f := fun q => (ζ, q)) q (hF hq) (hasFDerivAt_prodMk_right ζ q)
  refine ⟨(hR hq).differentiableAt, ?_, fun q' hq' P => ?_, ?_⟩
  · rw [(hR hq).fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _))).trans (hD.trans (le_max_left _ _))
  · rw [fderiv_graphTerm_snd (hR hq).differentiableAt,
      fderiv_graphTerm_snd (hR hq').differentiableAt, ← sub_apply]
    refine ContinuousLinearMap.le_of_opNorm_le _ ?_ P
    let S (x : ℂ × ℂ × ℂ × ℂ) := planeSlope (normalStructure α J (X i) E v e Y (κ x.1) x.2.1, x.2.2)
    have h1 (p : ℂ × ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ × ℂ) r) : HasFDerivWithinAt
        (fun p => S (ζ, p)) ((fderiv ℝ S (ζ, p)).comp (.inr ℝ ℂ (ℂ × ℂ × ℂ))) (ball 0 r) p :=
      (HasFDerivAt.comp (f := fun q => (ζ, q)) p ((((hS.1 i).contDiffAt (hB.mem_nhds
        ⟨hζ, hp⟩)).differentiableAt (by simp)).hasFDerivAt)
          (hasFDerivAt_prodMk_right ζ p)).hasFDerivWithinAt
    refine ((convex_ball 0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le h1 (fun p hp => ?_)
      (mem_ball_zero_iff.2 hq') (mem_ball_zero_iff.2 hq)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left K₂ _).trans (le_max_right K₁ _)) (norm_nonneg _))
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _))).trans ?_
    rw [← fderivWithin_of_isOpen hB ⟨hζ, hp⟩]
    exact hK₂ i _ ⟨hζ, hp⟩
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) (κ ζ) :=
      ((h.contMDiffAt_graphTerm (hXs i) hζ hq).comp (f := fun z => (z, q)) (κ ζ)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have h2 := (h1.hasMFDerivAt.comp ζ ((hκ.contMDiffOn.contMDiffAt
      (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h3 : HasFDerivAt (fun ζ => F (ζ, q)) ((fderiv ℝ F (ζ, q)).comp (.inl ℝ ℂ (ℂ × ℂ × ℂ))) ζ :=
      HasFDerivAt.comp (f := fun ζ => (ζ, q)) ζ (hF hq) (hasFDerivAt_prodMk_left ζ q)
    have h4 (u : ℂ) : fderiv ℝ F (ζ, q) (u, 0) = dR (u * (conj (b ζ) * Y (κ ζ))) := by
      rw [← hκ.mfderiv_apply hζ]
      have h5 := h3.fderiv
      rw [← mfderiv_eq_fderiv] at h5
      exact (DFunLike.congr_fun h5 u).symm.trans (DFunLike.congr_fun h2 u)
    have h5 (a : ℂ) (ha : ‖a‖ = 1) : ‖dR (a * Y (κ ζ))‖ ≤ max K₁ (max K₂ (K₁ * K₃)) := by
      have h6 := h4 (a * (conj (b ζ))⁻¹)
      rw [mul_assoc, inv_mul_cancel_left₀ ((map_ne_zero conj).2 (hκ.ne_zero hζ))] at h6
      rw [← h6]
      refine (ContinuousLinearMap.le_of_opNorm_le _ hD _).trans ((mul_le_mul_of_nonneg_left ?_
        hK₁0).trans ((le_max_right _ _).trans (le_max_right _ _)))
      simpa [ha] using hK₃ ζ hζ
    exact ⟨by simpa using h5 1 norm_one, h5 I norm_I⟩

/-- The structures in these coordinates depend on those in the chart. -/
theorem IsNormalBox.exists_norm_normalStructure_sub_le : ∃ K, 0 ≤ K ∧
    ∀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space, ∀ ζ ∈ Ω, ∀ w : ℂ, ‖w‖ < r →
      let y := (normalDerivInChart α J E v e Y x₀ (κ ζ) w).1
      ‖normalStructure α J X' E v e Y (κ ζ) w - normalStructure α J X E v e Y (κ ζ) w‖ ≤
        K * ‖chartStructure X' x₀ y - chartStructure X x₀ y‖ := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.isBoundedMap.1.exists_norm_le
  obtain ⟨K₂, hK₂0, hK₂⟩ := h.isBoundedMap_inverse.1.exists_norm_le
  refine ⟨K₂ * K₁, by positivity, fun X X' ζ hζ w hw => ?_⟩
  intro y
  have hx : (ζ, w) ∈ Ω ×ˢ ball (0 : ℂ) r := ⟨hζ, mem_ball_zero_iff.2 hw⟩
  rw [h.normalStructure_eq hζ hw, h.normalStructure_eq hζ hw, ← ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.sub_comp]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK₂ () _ hx)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le _).trans (hK₁ () _ hx)) (norm_nonneg _))) (norm_nonneg _) hK₂0)).trans_eq ?_
  ring

/-- Near the curve the coordinates are nearly complex, for structures near that of the
symplectisation. -/
theorem IsNormalBox.exists_norm_normalStructure_sub_smul_le (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hvJ : ∀ ζ ∈ Ω, v.IsHolomorphicAt α J (κ ζ)) : ∃ K, 0 ≤ K ∧
      ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, ∀ ζ ∈ Ω, ∀ w : ℂ, ‖w‖ < r →
        let y := (normalDerivInChart α J E v e Y x₀ (κ ζ) w).1
        ‖normalStructure α J X E v e Y (κ ζ) w - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤
          K * (‖chartStructure X x₀ y - chartStructure (complexStructure α J) x₀ y‖ + ‖w‖) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.exists_norm_normalStructure_sub_le
  have hN := h.hasUniformDerivBounds_normalStructure_of_contDiffOn (ι := Unit)
    ((isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure x₀)
  obtain ⟨K₂, hK₂0, hK₂⟩ := hN.exists_norm_fderivWithin_le le_top h.isOpen.uniqueDiffOn
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁0, fun X ζ hζ w hw => ?_⟩
  intro y
  have hr : 0 < r := (norm_nonneg w).trans_lt hw
  let N (w : ℂ) := normalStructure α J (complexStructure α J) E v e Y (κ ζ) w
  have h1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : HasFDerivWithinAt N ((fderivWithin ℝ (fun x : ℂ × ℂ =>
      normalStructure α J (complexStructure α J) E v e Y (κ x.1) x.2) (Ω ×ˢ ball 0 r) (ζ, w)).comp
        (.inr ℝ ℂ ℂ)) (ball 0 r) w :=
    (((hN.1 ()).differentiableOn (by simp) (ζ, w) ⟨hζ, hw⟩).hasFDerivWithinAt).comp
      (f := fun w => (ζ, w)) w (hasFDerivAt_prodMk_right ζ w).hasFDerivWithinAt fun w hw => ⟨hζ, hw⟩
  have h2 : ‖N w - N 0‖ ≤ K₂ * ‖w - 0‖ :=
    (convex_ball 0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le h1 (fun w hw =>
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ _ _))).trans (hK₂ () _ ⟨hζ, hw⟩))
        (mem_ball_self hr) (mem_ball_zero_iff.2 hw)
  have h3 : N 0 = I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := ContinuousLinearMap.ext fun x =>
    normalStructure_zero hα hJ hE (hvJ ζ hζ) (h.isInvertible_normalDeriv hζ
      (norm_zero.trans_lt hr)) x
  rw [h3, sub_zero] at h2
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (N w) _).trans (add_le_add
    ((hK₁ (complexStructure α J) X ζ hζ w hw).trans ?_) (h2.trans ?_))
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Near the curve the slope of the equation in the derivative is small, for structures near that of
the symplectisation. -/
theorem IsNormalBox.exists_norm_planeSlope_le (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hvJ : ∀ ζ ∈ Ω, v.IsHolomorphicAt α J (κ ζ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, ∀ ζ ∈ Ω, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r → ‖q‖ < δ →
      let y := (normalDerivInChart α J E v e Y x₀ (κ ζ) q.1).1
      ‖chartStructure X x₀ y - chartStructure (complexStructure α J) x₀ y‖ ≤ δ →
        ‖planeSlope (normalStructure α J X E v e Y (κ ζ) q.1, q.2)‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_normalStructure_sub_smul_le hα hJ hE hvJ
  let S₀ : ℂ × ℂ →L[ℝ] ℂ × ℂ := I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  obtain ⟨δ', hδ', h1⟩ := Metric.continuous_iff.1 (contDiff_planeSlope (n := 0)).continuous
    (S₀, 0) ε hε
  obtain ⟨δ, hδ, h2⟩ := exists_pos_mul_lt hδ' (K * 2 + 1)
  refine ⟨δ, hδ, fun X ζ hζ q hqr hqδ => ?_⟩
  intro y hy
  have h3 := h1 (normalStructure α J X E v e Y (κ ζ) q.1, q.2) ?_
  · rw [planeSlope_eq_zero (S := S₀) (fun x => rfl), dist_zero_right] at h3
    exact h3.le
  · have h4 := mul_le_mul_of_nonneg_left (add_le_add hy ((norm_fst_le q).trans hqδ.le)) hK0
    rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]
    refine max_lt (((hK X ζ hζ q.1 ((norm_fst_le q).trans_lt hqr)).trans h4).trans_lt ?_) ?_
    · linarith
    · nlinarith [norm_snd_le q, mul_nonneg hK0 hδ.le]

end Boxes

/-- Bounds of first order on an open set. -/
theorem hasUniformDerivBounds_one {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ι → V → W} {s : Set V} (hs : IsOpen s) {K : ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) s) (h0 : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ K)
    (h1 : ∀ i, ∀ x ∈ s, ‖fderiv ℝ (f i) x‖ ≤ K) : HasUniformDerivBounds 1 f s := by
  refine ⟨hf, fun k hk => ⟨K, fun i x hx => ?_⟩⟩
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 (by exact_mod_cast hk : k ≤ 1)
  · rw [norm_iteratedFDerivWithin_zero]
    exact h0 i x hx
  · rw [norm_iteratedFDerivWithin_one _ (hs.uniqueDiffOn x hx), fderivWithin_of_isOpen hs hx]
    exact h1 i x hx

variable {ι : Type*} {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **The equations of complex surfaces** near a holomorphic curve have bounded coefficients, for
all structures that differ from that of the symplectisation only in thin tubes. -/
theorem exists_forall_isTameTerm [Finite ι] [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K r δ₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X →
      ∀ δ ∈ Ioc 0 δ₀, ∀ η : ℝ, IsTubeChange Ψ C η δ (complexStructure α J) X →
        IsTameTerm v Y K ε r (graphTerm α J X E v e Y) := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  have hstable := isStableStructure_of_isContactForm hα hJ
  have hJs : IsInvariantStructure (complexStructure α J) :=
    ⟨hstable.contDiffOn_chartStructure, complexStructure_apply_apply hstable⟩
  choose U hU hUc hUT hmU using fun j => (hbox j).exists_isOpen
  choose K δ hδ hK using fun j => exists_chartStructure_bound hα hJ hτ hΨ C (x₀ j) (hUc j) (hUT j)
  have hsmall {c d : Fin n → ℝ} (hd : ∀ j, 0 < d j) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, c j * s ≤ d j :=
    Filter.eventually_all.2 fun j => (((continuous_const.mul continuous_id).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds).eventually_le_const (hd j)
  obtain ⟨δ₁, hδ₁, hδ₁0 : 0 < δ₁⟩ := ((hsmall (c := 1) hδ).and self_mem_nhdsWithin).exists
  simp only [Pi.one_apply, one_mul] at hδ₁
  let 𝒳 := {X : M → ℝ × Space →L[ℝ] ℝ × Space // IsInvariantStructure X ∧
    ∃ δ ∈ Ioc 0 δ₁, ∃ η, IsTubeChange Ψ C η δ (complexStructure α J) X}
  have hX (j : Fin n) (X : M → ℝ × Space →L[ℝ] ℝ × Space) (hX : IsInvariantStructure X) {δ η : ℝ}
      (hδ : δ ∈ Ioc 0 δ₁) (h : IsTubeChange Ψ C η δ (complexStructure α J) X) (y : Space)
      (hy : y ∈ U j) :=
    hK j _ X hJs hX δ ⟨hδ.1, hδ.2.trans (hδ₁ j)⟩ δ ⟨hδ.1, le_rfl⟩ 0 η (.inl rfl) h y
      (subset_closure hy)
  have hb (j : Fin n) : HasUniformDerivBounds 1 (fun X : 𝒳 => chartStructure X.1 (x₀ j)) (U j) := by
    refine hasUniformDerivBounds_one (hU j) (K := K j) (fun X => ((X.2.1.contDiffOn _).mono
      (subset_closure.trans (hUT j))).of_le (by simp)) ?_ ?_ <;> rintro ⟨X, h, δ, hδ, η, h'⟩ y hy
    exacts [(hX j X h hδ h' y hy).1, (hX j X h hδ h' y hy).2.1]
  choose K' hK'0 hK' using fun j => (hbox j).exists_graphTerm_bounds
    (fun X : 𝒳 => X.2.1.contDiffOn (x₀ j))
      ((hbox j).hasUniformDerivBounds_normalStructure (hU j) (hb j) (hmU j))
  choose δ' hδ' hs using fun j => (hbox j).exists_norm_planeSlope_le hα hJ hE (fun ζ hζ =>
    let ⟨_, hκ, _⟩ := (hbox j).exists_isCoordinate
    hv.isCurve.2.2.2.2.2.1 _ (hκ.mem_interior hζ)) hε
  obtain ⟨K₀, hK₀⟩ := (finite_range K').bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₀
  obtain ⟨r₁, ⟨hr₁, hr₁r : r₁ ≤ r⟩, hr₁0 : 0 < r₁⟩ := (((hsmall (c := 1) hδ').and
    ((eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨δ₀, ⟨hδ₀, hδ₀₁ : δ₀ ≤ δ₁⟩, hδ₀0 : 0 < δ₀⟩ := (((hsmall (c := K) hδ').and
    ((eventually_le_nhds hδ₁0).filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
  simp only [Pi.one_apply, one_mul] at hr₁
  refine ⟨K₀, r₁, δ₀, hr₁0, hδ₀0, fun X hXs δ hδ η h => ?_⟩
  have hδ₁' : δ ∈ Ioc 0 δ₁ := ⟨hδ.1, hδ.2.trans hδ₀₁⟩
  have hb' (z : v.Domain) (hz : z ∈ v.interior) : ∃ j, ∃ ζ ∈ Ω j, κ j ζ = z :=
    mem_iUnion.1 (hcov hz)
  have hK₁ (j : Fin n) {ζ : ℂ} (hζ : ζ ∈ Ω j) (q : ℂ × ℂ × ℂ) (hq : ‖q‖ < r₁) :=
    hK' j ⟨X, hXs, δ, hδ₁', η, h⟩ ζ hζ q (hq.trans_le hr₁r)
  refine ⟨fun x hx => ?_, fun z q hz hq => ?_, fun z q P hz hq => ?_, fun z q q' P hz hq hq' => ?_,
    fun z q hz hq => ?_⟩
  · obtain ⟨j, ζ, hζ, hζx⟩ := hb' x.1 hx.1
    have h1 := (hbox j).contMDiffAt_graphTerm (hXs.contDiffOn _) hζ
      ((mem_ball_zero_iff.1 hx.2).trans_le hr₁r)
    rw [hζx] at h1
    exact h1.contMDiffWithinAt
  · obtain ⟨j, ζ, hζ, rfl⟩ := hb' z hz
    exact (hK₁ j hζ q hq).2.1.trans (hK₀ j)
  · obtain ⟨j, ζ, hζ, rfl⟩ := hb' z hz
    rw [fderiv_graphTerm_snd (hK₁ j hζ q hq).1]
    obtain ⟨h1, -, h2, -⟩ := hX j X hXs hδ₁' h _
      (hmU j (ζ, q.1) ⟨hζ, mem_ball_zero_iff.2 ((norm_fst_le q).trans_lt (hq.trans_le hr₁r))⟩)
    exact ContinuousLinearMap.le_of_opNorm_le _ (hs j X ζ hζ q (hq.trans_le hr₁r)
      (hq.trans_le (hr₁ j)) (h2.trans ((mul_le_mul_of_nonneg_left hδ.2
        ((norm_nonneg _).trans h1)).trans (hδ₀ j)))) P
  · obtain ⟨j, ζ, hζ, rfl⟩ := hb' z hz
    exact ((hK₁ j hζ q hq).2.2.1 q' (hq'.trans_le hr₁r) P).trans (by gcongr; exact hK₀ j)
  · obtain ⟨j, ζ, hζ, rfl⟩ := hb' z hz
    exact ⟨(hK₁ j hζ q hq).2.2.2.1.trans (hK₀ j), (hK₁ j hζ q hq).2.2.2.2.trans (hK₀ j)⟩

end EmbeddedContact
