/-
Local functionals that make a surjective operator with one-dimensional kernel bijective.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local functionals on a space of jets

The linearised equation at a disc of index one is onto with kernel spanned by the derivative of
the translations.  A functional that does not vanish on that derivative makes it bijective; such
a functional can be the integral of the value against a weight supported in a bounded window.
The last part differentiates a family of solutions of a quasilinear equation in its parameter: the
derivative solves the linearised equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

/-- A surjective operator with kernel spanned by `k` becomes an isomorphism when a functional not
vanishing at `k` is added. -/
theorem exists_augmented_equiv {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D : W →L[ℝ] Y)
    (hD : Function.Surjective D) {k : W} (hk : D k = 0) (hker : ∀ w, D w = 0 → ∃ c : ℝ, w = c • k)
    (l : W →L[ℝ] ℝ) (hl : l k ≠ 0) : ∃ e : W ≃L[ℝ] Y × ℝ, ∀ w, e w = (D w, l w) := by
  have hinj : LinearMap.ker ((D.prod l : W →L[ℝ] Y × ℝ) : W →ₗ[ℝ] Y × ℝ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 (show (D w, l w) = 0 from hw)
    obtain ⟨c, rfl⟩ := hker w h₁
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hl] at h₂
    rw [h₂, zero_smul]
  have hsurj : LinearMap.range ((D.prod l : W →L[ℝ] Y × ℝ) : W →ₗ[ℝ] Y × ℝ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨w, hw⟩ := hD y.1
    refine ⟨w + ((y.2 - l w) / l k) • k, Prod.ext ?_ ?_⟩
    · show D (w + _ • k) = y.1
      rw [map_add, map_smul, hk, smul_zero, add_zero, hw]
    · show l (w + _ • k) = y.2
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, add_sub_cancel]
  exact ⟨ContinuousLinearEquiv.ofBijective (D.prod l) hinj hsurj, fun w => rfl⟩

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J : GLUB.Jets μ p V W) {ψ : Ω → V →L[ℝ] ℝ}

/-- An integrable weight paired with the value of a jet is integrable. -/
theorem integrable_weight_val (hψ : Integrable ψ μ) (w : W) :
    Integrable (fun ω => ψ ω (J.val w ω)) μ := by
  refine (hψ.norm.const_mul (J.supConst * ‖w‖)).mono'
    (GLUB.aestronglyMeasurable_operator_apply hψ.1 (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [J.ae_norm_val_le w] with ω hω
  calc ‖ψ ω (J.val w ω)‖ ≤ ‖ψ ω‖ * ‖J.val w ω‖ := (ψ ω).le_opNorm _
    _ ≤ ‖ψ ω‖ * (J.supConst * ‖w‖) := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The functional `w ↦ ∫ ψ (val w)` of an integrable weight `ψ`. -/
def localPairing (ψ : Ω → V →L[ℝ] ℝ) (hψ : Integrable ψ μ) : W →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => ∫ ω, ψ ω (J.val w ω) ∂μ
      map_add' := fun u v => by
        rw [← integral_add (integrable_weight_val J hψ u) (integrable_weight_val J hψ v)]
        refine integral_congr_ae ?_
        rw [map_add]
        filter_upwards [Lp.coeFn_add (J.val u) (J.val v)] with ω h
        rw [h, Pi.add_apply, map_add]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul r (J.val u)] with ω h
        rw [h, Pi.smul_apply, map_smul] }
    (J.supConst * ∫ ω, ‖ψ ω‖ ∂μ) fun w => by
      rw [mul_right_comm]
      show ‖∫ ω, ψ ω (J.val w ω) ∂μ‖ ≤ _
      refine (norm_integral_le_of_norm_le (hψ.norm.const_mul (J.supConst * ‖w‖)) ?_).trans_eq
        (integral_const_mul _ _)
      filter_upwards [J.ae_norm_val_le w] with ω hω
      calc ‖ψ ω (J.val w ω)‖ ≤ ‖ψ ω‖ * ‖J.val w ω‖ := (ψ ω).le_opNorm _
        _ ≤ ‖ψ ω‖ * (J.supConst * ‖w‖) := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
        _ = _ := mul_comm _ _

/-- The value of the functional. -/
theorem localPairing_apply (hψ : Integrable ψ μ) (w : W) :
    localPairing J ψ hψ w = ∫ ω, ψ ω (J.val w ω) ∂μ := rfl

/-- The functional sees only the values on the window that carries its weight. -/
theorem localPairing_congr (hψ : Integrable ψ μ) {K : Set Ω} (hK : ∀ ω ∉ K, ψ ω = 0) {u v : W}
    (h : ∀ᵐ ω ∂μ, ω ∈ K → J.val u ω = J.val v ω) :
    localPairing J ψ hψ u = localPairing J ψ hψ v := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  by_cases hm : ω ∈ K
  · rw [hω hm]
  · simp [hK ω hm]

end Pairing

section Derivative

variable {P V H F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative in the parameter of values satisfying a quasilinear equation satisfies the
linearised equation. -/
theorem quasilinearDeriv_eq_zero {A : V → H →L[ℝ] F} {B : V → F} {DA : V → V →L[ℝ] H →L[ℝ] F}
    {DB : V → V →L[ℝ] F} {x : ℝ → V} {g : ℝ → F} {h : ℝ → H} {k : V} {kg : F} {kh : H}
    (hA : HasFDerivAt A (DA (x 0)) (x 0)) (hB : HasFDerivAt B (DB (x 0)) (x 0))
    (hx : HasDerivAt x k 0) (hg : HasDerivAt g kg 0) (hh : HasDerivAt h kh 0)
    (heq : ∀ᶠ c in 𝓝 0, GLUB.quasilinear A B (x c) (g c) (h c) = 0) :
    GLUB.quasilinearDeriv A DA DB (x 0) (h 0) k kg kh = 0 := by
  have hd := (hg.add ((hA.comp_hasDerivAt 0 hx).clm_apply hh)).add (hB.comp_hasDerivAt 0 hx)
  have hz := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq heq)
  rw [← hz, GLUB.quasilinearDeriv, Function.comp_apply]
  abel

/-- For a twice differentiable family `Ξ (c, ·)` of solutions on the domain, the derivative
`k` in `c` at `0` solves the linearised equation, in two directions `e₁`, `e₂` of the domain. -/
theorem quasilinearDeriv_family_eq_zero {A : V → V →L[ℝ] V} {B : V → V}
    {DA : V → V →L[ℝ] V →L[ℝ] V} {DB : V → V →L[ℝ] V} {Ξ : ℝ × P → V} {z e₁ e₂ : P}
    (hΞ : ContDiffAt ℝ 2 Ξ (0, z))
    (hA : HasFDerivAt A (DA (Ξ (0, z))) (Ξ (0, z))) (hB : HasFDerivAt B (DB (Ξ (0, z))) (Ξ (0, z)))
    (heq : ∀ᶠ c in 𝓝 (0 : ℝ), GLUB.quasilinear A B (Ξ (c, z))
      (fderiv ℝ (fun q => Ξ (c, q)) z e₁) (fderiv ℝ (fun q => Ξ (c, q)) z e₂) = 0) :
    GLUB.quasilinearDeriv A DA DB (Ξ (0, z)) (fderiv ℝ (fun q => Ξ (0, q)) z e₂)
      (fderiv ℝ Ξ (0, z) (1, 0))
      (fderiv ℝ (fun q => fderiv ℝ Ξ (0, q) (1, 0)) z e₁)
      (fderiv ℝ (fun q => fderiv ℝ Ξ (0, q) (1, 0)) z e₂) = 0 := by
  have hline : HasDerivAt (fun c : ℝ => (c, z)) ((1 : ℝ), (0 : P)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ 2 Ξ q := hΞ.eventually (by simp)
  have hincl : ∀ q : ℝ × P,
      HasFDerivAt (fun r : P => (q.1, r)) (ContinuousLinearMap.inr ℝ ℝ P) q.2 := fun q =>
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hpart : ∀ q : ℝ × P, ContDiffAt ℝ 2 Ξ q → ∀ e : P,
      fderiv ℝ (fun r => Ξ (q.1, r)) q.2 e = fderiv ℝ Ξ q (0, e) := fun q hq e => by
    have hdiff : HasFDerivAt Ξ (fderiv ℝ Ξ q) (q.1, q.2) :=
      (hq.differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun r => Ξ (q.1, r))
        ((fderiv ℝ Ξ q).comp (ContinuousLinearMap.inr ℝ ℝ P)) q.2 :=
      hdiff.comp (g := Ξ) q.2 (hincl q)
    rw [h.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hD2 : HasFDerivAt (fderiv ℝ Ξ) (fderiv ℝ (fderiv ℝ Ξ) (0, z)) (0, z) :=
    ((hΞ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ Ξ (0, z) := hΞ.isSymmSndFDerivAt (by simp)
  have hmixed : ∀ e : P, HasDerivAt (fun c : ℝ => fderiv ℝ Ξ (c, z) (0, e))
      (fderiv ℝ (fun q => fderiv ℝ Ξ (0, q) (1, 0)) z e) 0 := fun e => by
    have h1 : HasDerivAt (fun c : ℝ => fderiv ℝ Ξ (c, z) (0, e))
        (fderiv ℝ (fderiv ℝ Ξ) (0, z) (1, 0) (0, e)) 0 := by
      have h := (hD2.comp_hasDerivAt (l := fderiv ℝ Ξ) (0 : ℝ) hline).clm_apply
        (hasDerivAt_const (0 : ℝ) ((0 : ℝ), e))
      simpa using h
    have hq : HasFDerivAt (fun q : P => fderiv ℝ Ξ (0, q))
        ((fderiv ℝ (fderiv ℝ Ξ) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ P)) z :=
      hD2.comp (g := fderiv ℝ Ξ) z (hincl (0, z))
    have h2 := hq.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : P)) z)
    rw [h2.fderiv]
    rw [hsymm.eq] at h1
    simpa using h1
  refine quasilinearDeriv_eq_zero (x := fun c => Ξ (c, z))
    (g := fun c => fderiv ℝ (fun q => Ξ (c, q)) z e₁)
    (h := fun c => fderiv ℝ (fun q => Ξ (c, q)) z e₂) hA hB
    ((hΞ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline) ?_ ?_ heq
  · exact (hmixed e₁).congr_of_eventuallyEq
      ((hline.continuousAt.eventually hnear).mono fun c hc => hpart (c, z) hc e₁)
  · exact (hmixed e₂).congr_of_eventuallyEq
      ((hline.continuousAt.eventually hnear).mono fun c hc => hpart (c, z) hc e₂)

end Derivative

end FloerAnalysis.GLUA
