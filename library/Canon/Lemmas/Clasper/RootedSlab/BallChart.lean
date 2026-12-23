/-
A chart of a box extended to the whole model.
-/
import Canon.Lemmas.Clasper.RootedSlab.PlaneSqueeze
import Canon.Lemmas.Clasper.HopfClasp.Calculus

/-!
# A box chart on the whole model

A positive chart `j` of a box `(a, b) × U`, with `U` star-shaped, agrees on a compact part of the
box with a positive embedding of the whole model `ℝ × ℂ` into the image of the box which keeps
vertical lines vertical: the composite of `j` with a squeeze of the heights and one of the plane.

## Main results

* `Clasper.exists_ballChart_eqOn`: the embedding.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The product of an increasing map of the line and a positive map of the plane is positive. -/
theorem smoothPosAt_productMap {τ : ℝ → ℝ} {θ : ℂ → ℂ} {q : ℝ × ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hτ' : 0 < deriv τ q.1) (hθ : ContDiff ℝ ∞ θ) (hθ' : 0 < (fderiv ℝ θ q.2).det) :
    SmoothPosAt (Prod.map τ θ) q := by
  refine ⟨(hτ.prodMap hθ).contDiffAt, ?_⟩
  have h := (hτ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt.prodMap q
    (hθ.differentiable (by simp) q.2).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  refine mul_pos ?_ hθ'
  have e : (ContinuousLinearMap.toSpanSingleton ℝ (deriv τ q.1) : ℝ →ₗ[ℝ] ℝ) =
      deriv τ q.1 • LinearMap.id := by ext; simp
  rw [e, LinearMap.det_smul, LinearMap.det_id]
  simpa using hτ'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **A box chart on the whole model.**  On `[-h, h] × A` a chart of a box `(-a, a) × U` agrees
with a positive embedding of the whole model into its image which sends vertical lines into
vertical lines, each of those over `A` into itself. -/
theorem exists_ballChart_eqOn {o : Manifold.Orientation I M} {j : ℝ × ℂ → M} {h a : ℝ}
    (hh : 0 ≤ h) (ha : h < a) {U : Set ℂ} {c : ℂ} (hU : IsOpen U) (hstar : StarConvex ℝ c U)
    (hcU : c ∈ U) (hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ j (Ioo (-a) a ×ˢ U))
    (hinj : InjOn j (Ioo (-a) a ×ˢ U))
    (hor : ∀ q ∈ Ioo (-a) a ×ˢ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o j q)
    {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ (J : ℝ × ℂ → M) (τ : ℝ → ℝ) (R : ℂ → ℂ), ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ J ∧ Injective J ∧
      (∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o J q) ∧
      (∀ q, J q = j (τ q.1, R q.2) ∧ (τ q.1, R q.2) ∈ Ioo (-a) a ×ˢ U) ∧ Injective R ∧
      EqOn R id A ∧ EqOn τ id (Icc (-h) h) := by
  obtain ⟨R, hR, hRi, hR', hRr, hRA⟩ := exists_planeSqueeze_starConvex hU hstar hcU hA hAU
  set η := (a - h) / 2 with hη
  have hη0 : 0 < η := by linarith
  set τ := capBetween h η with hτdef
  have hτ : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun x =>
    ((contDiffAt_capAbove η contDiffAt_const contDiffAt_id).sub
      (contDiffAt_capAbove η contDiffAt_const contDiffAt_id.neg)).sub contDiffAt_id
  have hτ' : ∀ x, 0 < deriv τ x := fun x => by
    obtain ⟨d, hd, h'⟩ := exists_hasDerivAt_capBetween hh hη0 x
    rwa [h'.deriv]
  set P : ℝ × ℂ → ℝ × ℂ := Prod.map τ R with hP
  have hW : IsOpen (Ioo (-a) a ×ˢ U) := isOpen_Ioo.prod hU
  have hPm : ∀ q, P q ∈ Ioo (-a) a ×ˢ U := fun q => by
    have h1 : |capBetween h η q.1| < a :=
      (abs_capBetween_le hh hη0).1.trans_lt (by linarith)
    exact ⟨abs_lt.1 h1, hRr (mem_range_self q.2)⟩
  have hPs : ∀ q, SmoothPosAt P q := fun q => smoothPosAt_productMap hτ (hτ' _) hR (hR' _)
  have hjd : ∀ q, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ j (P q) := fun q =>
    hj.contMDiffAt (hW.mem_nhds (hPm q))
  exact ⟨j ∘ P, τ, R, fun q => (hjd q).comp q (hPs q).contMDiffAt,
    fun q q' e => ((strictMono_of_deriv_pos hτ').injective.prodMap hRi)
      (hinj (hPm q) (hPm q') e),
    fun q => Manifold.Orientation.PreservesAt.comp (hor _ (hPm q)) (hPs q).preservesAt
      ((hjd q).mdifferentiableAt (by simp)) ((hPs q).contMDiffAt.mdifferentiableAt (by simp)),
    fun q => ⟨rfl, hPm q⟩, hRi, hRA, fun x hx => capBetween_of_abs_le hη0 (abs_le.2 hx)⟩

end Clasper
