import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McField

open scoped Quaternion Manifold ContDiff
open ThreeSphere

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The chart-local 1-form `y ↦ coordinates of ḡ(y) · dg_y` of a map `g : ℝ³ → ℍ`. -/
noncomputable def mcLocal (g : E3 → ℍ[ℝ]) (y : E3) : E3 →L[ℝ] (Fin 4 → ℝ) :=
  quatCoords ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (g y))) ∘L fderiv ℝ g y

/-- `mcLocal g y w` is the coordinates of `ḡ(y) · D_w g(y)`. -/
theorem mcLocal_apply (g : E3 → ℍ[ℝ]) (y w : E3) :
    mcLocal g y w = quatCoords (star (g y) * fderiv ℝ g y w) :=
  rfl

/-- `mcLocal g` is smooth when `g` is. -/
theorem contDiff_mcLocal {g : E3 → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (mcLocal g) := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (g y))) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp (starQ.contDiff.comp hg)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  exact contDiff_const.clm_comp (h1.clm_comp h2)

/-- `Fin.removeNth 0 ![a, b] = ![b]`. -/
theorem removeNth_zero_pair {α : Type*} (a b : α) : Fin.removeNth (0 : Fin 2) ![a, b] = ![b] := by
  funext i; fin_cases i; rfl

/-- `Fin.removeNth 1 ![a, b] = ![a]`. -/
theorem removeNth_one_pair {α : Type*} (a b : α) : Fin.removeNth (1 : Fin 2) ![a, b] = ![a] := by
  funext i; fin_cases i; rfl

/-- The derivative at `y₀` of `y ↦ coordinates of ḡ(y) · D_w g(y)`, along `u`. -/
theorem fderiv_mcLocal_apply {g : E3 → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) (y₀ u w : E3) :
    fderiv ℝ (fun y ↦ mcLocal g y w) y₀ u = quatCoords (star (g y₀) *
      fderiv ℝ (fderiv ℝ g) y₀ u w + star (fderiv ℝ g y₀ u) * fderiv ℝ g y₀ w) := by
  have hg1 : HasFDerivAt g (fderiv ℝ g y₀) y₀ :=
    ((hg.differentiable (by simp)) y₀).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y₀) y₀ :=
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y₀).hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ star (g y)) (starQ ∘L fderiv ℝ g y₀) y₀ :=
    starQ.hasFDerivAt.comp y₀ hg1
  have ha : HasFDerivAt (fun y ↦ fderiv ℝ g y w)
      ((fderiv ℝ (fderiv ℝ g) y₀).flip w) y₀ :=
    (hg2.clm_apply (hasFDerivAt_const w y₀)).congr_fderiv (by
      rw [ContinuousLinearMap.comp_zero, zero_add])
  have hm : HasFDerivAt (fun y ↦ quatCoords (star (g y) * fderiv ℝ g y w))
      (quatCoords ∘L (star (g y₀) • (fderiv ℝ (fderiv ℝ g) y₀).flip w +
        MulOpposite.op (fderiv ℝ g y₀ w) • starQ ∘L fderiv ℝ g y₀)) y₀ :=
    quatCoords.hasFDerivAt.comp y₀ (hs.mul' ha)
  rw [show (fun y ↦ mcLocal g y w) = fun y ↦ quatCoords (star (g y) * fderiv ℝ g y w) from rfl,
    hm.fderiv]
  simp [starQ]

/-- `d(ḡ dg)(u, v) = (D_u g)‾ D_v g − (D_v g)‾ D_u g`, in the coordinates `1, i, j, k`. -/
theorem extDeriv_mcLocal {g : E3 → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) (y₀ u v : E3) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E3 (Fin 4 → ℝ) (0 : Fin 1)
      (mcLocal g y)) y₀ ![u, v] =
      quatCoords (star (fderiv ℝ g y₀ u) * fderiv ℝ g y₀ v -
        star (fderiv ℝ g y₀ v) * fderiv ℝ g y₀ u) := by
  have hω : ContDiff ℝ ∞ (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E3 (Fin 4 → ℝ)
      (0 : Fin 1) (mcLocal g y)) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := Fin 4 → ℝ)
      (0 : Fin 1)).contDiff.comp (contDiff_mcLocal hg)
  rw [extDeriv_apply ((hω.differentiable (by simp)) y₀), Fin.sum_univ_two,
    removeNth_zero_pair, removeNth_one_pair]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  rw [fderiv_mcLocal_apply hg, fderiv_mcLocal_apply hg,
    ((hg.contDiffAt (x := y₀)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)) v u, ← sub_eq_add_neg, ← map_sub]
  congr 1
  abel

end ChernSimons.FlatValuesS3
