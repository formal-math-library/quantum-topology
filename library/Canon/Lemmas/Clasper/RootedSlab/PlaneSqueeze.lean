/-
The plane squeezed into a star-shaped region, fixing a compact set.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Profile
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.Lemmas.Knot.AmbientIsotopyDet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squeezing the plane into a region

An open planar region which is star-shaped about one of its points receives a positive embedding
of the plane that fixes a given compact subset pointwise.

## Main results

* `Clasper.exists_planeSqueeze_starConvex`: the embedding of the plane.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The embedding of the plane into a square about `c` which is the identity on a smaller
square. -/
def squareSqueeze (c : ℂ) (a η : ℝ) (z : ℂ) : ℂ :=
  c + ⟨capBetween a η (z - c).re, capBetween a η (z - c).im⟩

variable {a η : ℝ}

/-- The squeeze into a square is smooth. -/
theorem contDiff_squareSqueeze (c : ℂ) (a η : ℝ) : ContDiff ℝ ∞ (squareSqueeze c a η) := by
  have hcap : ContDiff ℝ ∞ (capBetween a η) := contDiff_iff_contDiffAt.2 fun x =>
    ((contDiffAt_capAbove η contDiffAt_const contDiffAt_id).sub
      (contDiffAt_capAbove η contDiffAt_const contDiffAt_id.neg)).sub contDiffAt_id
  have hz : ContDiff ℝ ∞ fun z : ℂ => z - c := contDiff_id.sub contDiff_const
  exact contDiff_const.add (Complex.equivRealProdCLM.symm.contDiff.comp
    ((hcap.comp (Complex.reCLM.contDiff.comp hz)).prodMk
      (hcap.comp (Complex.imCLM.contDiff.comp hz))))

/-- The squeeze into a square has positive Jacobian. -/
theorem det_fderiv_squareSqueeze_pos (c : ℂ) (ha : 0 ≤ a) (hη : 0 < η) (z : ℂ) :
    0 < (fderiv ℝ (squareSqueeze c a η) z).det := by
  obtain ⟨u, hu, hud⟩ := exists_hasDerivAt_capBetween ha hη (z - c).re
  obtain ⟨v, hv, hvd⟩ := exists_hasDerivAt_capBetween ha hη (z - c).im
  have hz : HasFDerivAt (fun w : ℂ => w - c) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const c
  have h : HasFDerivAt (squareSqueeze c a η) ((Complex.equivRealProdCLM.symm :
      ℝ × ℝ →L[ℝ] ℂ).comp ((u • Complex.reCLM).prod (v • Complex.imCLM))) z :=
    ((Complex.equivRealProdCLM.symm.hasFDerivAt).comp z
      ((HasDerivAt.comp_hasFDerivAt (h₂ := capBetween a η) z hud
          (Complex.reCLM.hasFDerivAt.comp z hz)).prodMk
        (HasDerivAt.comp_hasFDerivAt (h₂ := capBetween a η) z hvd
          (Complex.imCLM.hasFDerivAt.comp z hz)))).const_add c
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mul_pos hu hv]

/-- The squeeze into a square is injective. -/
theorem squareSqueeze_injective (c : ℂ) (ha : 0 ≤ a) (hη : 0 < η) :
    Injective (squareSqueeze c a η) := by
  have hm : StrictMono (capBetween a η) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capBetween ha hη x
    rwa [h.deriv]
  intro z w e
  simp only [squareSqueeze, add_right_inj, Complex.ext_iff] at e
  exact sub_left_inj.1 (Complex.ext (hm.injective e.1) (hm.injective e.2))

/-- The squeeze into a square fixes the points near the centre. -/
theorem squareSqueeze_eq_self (c : ℂ) (hη : 0 < η) {z : ℂ} (hz : ‖z - c‖ ≤ a) :
    squareSqueeze c a η z = z := by
  rw [squareSqueeze, capBetween_of_abs_le hη ((Complex.abs_re_le_norm _).trans hz),
    capBetween_of_abs_le hη ((Complex.abs_im_le_norm _).trans hz), Complex.eta, add_sub_cancel]

/-- The values of the squeeze into a square stay near the centre. -/
theorem norm_squareSqueeze_sub_le (c : ℂ) (ha : 0 ≤ a) (hη : 0 < η) (z : ℂ) :
    ‖squareSqueeze c a η z - c‖ ≤ 2 * (a + η) := by
  rw [squareSqueeze, add_sub_cancel_left]
  have h1 := (abs_capBetween_le (x := (z - c).re) ha hη).1
  have h2 := (abs_capBetween_le (x := (z - c).im) ha hη).1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  show |capBetween a η (z - c).re| + |capBetween a η (z - c).im| ≤ _
  linarith

/-- **The plane squeezed into a region.**  A positive embedding of the plane into an open set
star-shaped about one of its points fixes a given compact subset pointwise. -/
theorem exists_planeSqueeze_starConvex {U A : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hstar : StarConvex ℝ c U)
    (hcU : c ∈ U) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ R : ℂ → ℂ, ContDiff ℝ ∞ R ∧ Injective R ∧ (∀ z, 0 < (fderiv ℝ R z).det) ∧
      range R ⊆ U ∧ EqOn R id A := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU c hcU
  obtain ⟨ψ, hsupp, hψ⟩ := SupportedIsotopy.exists_compress hU hstar hA hAU
    (ball_mem_nhds c (show 0 < r / 8 by linarith))
  set S := squareSqueeze c (r / 8) (r / 8) with hS
  have hψs : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ.invFun p.1 p.2 := by
    have h := ψ.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hψs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ.toFun p.1 p.2 := by
    have h := ψ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have h1 : ContDiff ℝ ∞ (ψ.invFun 1) := hψs.comp (contDiff_const.prodMk contDiff_id)
  have h3 : ContDiff ℝ ∞ (ψ.toFun 1) := hψs'.comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiff ℝ ∞ S := contDiff_squareSqueeze _ _ _
  refine ⟨fun z => ψ.invFun 1 (S (ψ.toFun 1 z)), h1.comp (h2.comp h3), fun z z' e => ?_,
    fun z => ?_, ?_, fun z hz => ?_⟩
  · exact LeftInverse.injective (ψ.left_inv 1) (squareSqueeze_injective c (by linarith)
      (by linarith) (LeftInverse.injective (ψ.right_inv 1) e))
  · rw [show (fun z => ψ.invFun 1 (S (ψ.toFun 1 z))) = ψ.invFun 1 ∘ S ∘ ψ.toFun 1 from rfl,
      fderiv_comp z ((h1.differentiable (by simp)) _) ((h2.comp h3).differentiable (by simp) z),
      fderiv_comp z ((h2.differentiable (by simp)) _) ((h3.differentiable (by simp)) z)]
    refine lt_of_lt_of_eq ?_ (LinearMap.det_comp _ _).symm
    refine mul_pos (Knot.det_fderiv_pos_of_isotopy hψs hψs' ψ.right_inv ψ.invFun_zero 1 _) ?_
    refine lt_of_lt_of_eq ?_ (LinearMap.det_comp _ _).symm
    exact mul_pos (det_fderiv_squareSqueeze_pos c (by linarith) (by linarith) _)
      (Knot.det_fderiv_pos_of_isotopy hψs' hψs ψ.left_inv ψ.map_zero 1 _)
  · rintro _ ⟨z, rfl⟩
    by_cases hs : S (ψ.toFun 1 z) ∈ ψ.support
    · exact hsupp (ψ.mapsTo_support_inv 1 hs)
    · show ψ.invFun 1 _ ∈ U
      rw [ψ.inv_fixed 1 hs]
      refine hball ?_
      rw [mem_ball, dist_eq_norm]
      linarith [norm_squareSqueeze_sub_le c (show (0 : ℝ) ≤ r / 8 by linarith)
        (show 0 < r / 8 by linarith) (ψ.toFun 1 z)]
  · have hz' := mem_ball.1 (hψ z hz)
    rw [dist_eq_norm] at hz'
    show ψ.invFun 1 (S (ψ.toFun 1 z)) = z
    rw [hS, squareSqueeze_eq_self c (by linarith) hz'.le, ψ.left_inv]

end Clasper
