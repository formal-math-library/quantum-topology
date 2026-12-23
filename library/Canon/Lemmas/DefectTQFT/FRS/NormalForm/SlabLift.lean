/-
Isotopies of a manifold, lifted to its product with the line by a cut-off in the height.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Knot.TubeCone
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Lifting isotopies to a slab

An isotopy `ψ` of a manifold `M` with compact support and a real function `χ` of the height give
the family `(x, t) ↦ (ψ (s * χ t) x, t)` of diffeomorphisms of `M × ℝ`.  It keeps the heights,
and near the heights where `χ` is `1` its end is the end of `ψ` times the identity.

## Main definitions

* `DefectTQFT.FRS.heightCutoff a b`: a cut-off in the height.
* `DefectTQFT.FRS.slabLift ψ χ hχ s`: the lifted family.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A cut-off in the height: `1` for `|t| ≤ a` and `0` for `b ≤ |t|`. -/
def heightCutoff (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((b ^ 2 - t ^ 2) / (b ^ 2 - a ^ 2))

/-- The cut-off is smooth. -/
theorem contDiff_heightCutoff (a b : ℝ) : ContDiff ℝ ∞ (heightCutoff a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

variable {a b t : ℝ}

/-- The cut-off is `1` at the small heights. -/
theorem heightCutoff_of_abs_le (ha : 0 ≤ a) (hab : a < b) (ht : |t| ≤ a) :
    heightCutoff a b t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by nlinarith)]
  nlinarith [sq_abs t, abs_nonneg t]

/-- The cut-off is `0` at the large heights. -/
theorem heightCutoff_of_le_abs (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ |t|) :
    heightCutoff a b t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [sq_abs t]
  · nlinarith

/-- The cut-off is `1` near a height below `a`. -/
theorem heightCutoff_eventuallyEq (ha : 0 ≤ a) (hab : a < b) (ht : |t| < a) :
    heightCutoff a b =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds ht)] with u hu
  exact heightCutoff_of_abs_le ha hab hu.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (ψ : Clasper.SupportedIsotopy I M) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The isotopy applied at every height for the time `s` times the cut-off. -/
def slabLift (s : ℝ) : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (M × ℝ) where
  toFun p := (ψ.toFun (s * χ p.2) p.1, p.2)
  invFun p := (ψ.invFun (s * χ p.2) p.1, p.2)
  left_inv _ := Prod.ext (ψ.left_inv _ _) rfl
  right_inv _ := Prod.ext (ψ.right_inv _ _) rfl
  contMDiff_toFun := (ψ.contMDiff_toFun.comp
    (((contDiff_const.mul hχ).contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd
  contMDiff_invFun := (ψ.contMDiff_invFun.comp
    (((contDiff_const.mul hχ).contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd

/-- The formula of the lift. -/
theorem slabLift_apply (s : ℝ) (p : M × ℝ) :
    slabLift ψ χ hχ s p = (ψ.toFun (s * χ p.2) p.1, p.2) :=
  rfl

/-- Points outside the support and heights where the cut-off vanishes do not move. -/
theorem slabLift_eq_self (s : ℝ) {p : M × ℝ} (h : p.1 ∉ ψ.support ∨ χ p.2 = 0) :
    slabLift ψ χ hχ s p = p := by
  rw [slabLift_apply]
  rcases h with h | h
  · rw [ψ.fixed _ _ h]
  · rw [h, mul_zero, ψ.map_zero]

/-- The lift preserves every orientation. -/
theorem preserves_slabLift [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) (s : ℝ) :
    o.Preserves o (slabLift ψ χ hχ s) := by
  refine o.preserves_of_diffeomorph_family (slabLift ψ χ hχ)
    ((ψ.contMDiff_toFun.comp ((((contMDiff_fst).smul
      (hχ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).congr fun p => rfl).prodMk
        (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd))
    (Diffeomorph.ext fun p => ?_) s
  rw [slabLift_apply, zero_mul, ψ.map_zero]
  rfl

variable {χ}

/-- Near a height where the cut-off is `1` the end of the lift is the product of the end of the
isotopy and the identity. -/
theorem slabLift_one_eventuallyEq {p : M × ℝ} (h : χ =ᶠ[𝓝 p.2] fun _ => 1) :
    ⇑(slabLift ψ χ hχ 1) =ᶠ[𝓝 p] Prod.map (ψ.toFun 1) id := by
  filter_upwards [(continuous_snd.tendsto p).eventually h] with q hq
  rw [slabLift_apply, hq, one_mul]
  rfl

/-- There the differential is that of the product. -/
theorem mfderiv_slabLift_one {p : M × ℝ} (h : χ =ᶠ[𝓝 p.2] fun _ => 1) (v : E × ℝ) :
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (slabLift ψ χ hχ 1) p v : E × ℝ) =
      ((mfderiv I I (ψ.toFun 1) p.1 v.1 : E), v.2) := by
  rw [(slabLift_one_eventuallyEq ψ hχ h).mfderiv_eq,
    mfderiv_prodMap ((ψ.contMDiff 1).mdifferentiable (by simp) p.1) mdifferentiableAt_id,
    mfderiv_id]
  rfl

end DefectTQFT.FRS

end
