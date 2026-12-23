import Canon.Geometry.Manifold.Riemannian.GradientFlow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Set Bundle
open scoped Manifold

section Gradient

/-- The tangent vector `1` at a point of the Euclidean line. -/
def unitTangent (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The Euclidean metric on the line: `g_x(1, w) = w`. -/
theorem innerSL_unitTangent (x : ℝ) (w : TangentSpace 𝓘(ℝ, ℝ) x) :
    innerSL ℝ (unitTangent x) w = w := by
  rw [innerSL_apply_apply]
  change inner ℝ (1 : ℝ) (w : ℝ) = w
  simp

set_option backward.isDefEq.respectTransparency false in
/-- On the Euclidean line, the gradient of `h(x) = x` is `1`. -/
theorem hasMGradientAt_real_id (x : ℝ) :
    HasMGradientAt 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x (unitTangent x) := by
  unfold HasMGradientAt
  convert hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) x using 1
  exact ContinuousLinearMap.ext fun w ↦ innerSL_unitTangent x w

/-- The gradient is unique: `1` is the only gradient of `h(x) = x` on the Euclidean line. -/
theorem eq_unitTangent_of_hasMGradientAt_id (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x)
    (h : HasMGradientAt 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x v) : v = unitTangent x := by
  have e : innerSL ℝ v = innerSL ℝ (unitTangent x) :=
    (HasMFDerivAt.mfderiv h).symm.trans (HasMFDerivAt.mfderiv (hasMGradientAt_real_id x))
  exact ext_inner_right ℝ fun w ↦ by
    simpa only [innerSL_apply_apply] using congrArg (fun L ↦ L w) e

set_option backward.isDefEq.respectTransparency false in
/-- `|x|` has no gradient at `0`: a gradient requires differentiability. -/
theorem not_hasMGradientAt_abs_zero (v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) :
    ¬ HasMGradientAt 𝓘(ℝ, ℝ) (fun x : ℝ ↦ |x|) 0 v := fun h ↦
  not_differentiableAt_abs_zero (hasMFDerivAt_iff_hasFDerivAt.mp h).differentiableAt

set_option backward.isDefEq.respectTransparency false in
/-- On the Euclidean line, the flow of `−grad h` for `h(x) = x` is `φ_t(x) = x − t`. -/
theorem exists_negGradientFlow_real_id :
    ∃ F : NegGradientFlow 𝓘(ℝ, ℝ) (id : ℝ → ℝ), ∀ t x, F.toFun t x = x - t :=
  ⟨{ toFun := fun t x ↦ x - t
     gradient := unitTangent
     hasMGradientAt := hasMGradientAt_real_id
     map_zero := fun x ↦ sub_zero x
     map_add := fun s t _ _ x ↦ by ring
     isMIntegralCurveOn := fun x t _ ↦ by
       rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt]
       exact ((hasDerivAt_id t).const_sub x).hasFDerivAt.hasFDerivWithinAt },
    fun _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the Euclidean line, every negative gradient flow of `h(x) = x` is `φ_t(x) = x − t` for
`t ≥ 0`: the laws determine the forward flow. -/
theorem negGradientFlow_real_id_apply (F : NegGradientFlow 𝓘(ℝ, ℝ) (id : ℝ → ℝ)) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) : F.toFun t x = x - t := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ F.toFun s x + s) 0 (Ici 0) s := by
    intro s hs
    have h := F.isMIntegralCurveOn x s hs
    have hg : F.gradient (F.toFun s x) = unitTangent _ :=
      eq_unitTangent_of_hasMGradientAt_id _ _ (F.hasMGradientAt _)
    dsimp only at h
    rw [hg, hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h
    have h' : HasDerivWithinAt (F.toFun · x) (-1) (Ici 0) s := by
      convert h.hasDerivWithinAt using 1 <;> first | rfl |
        (change (-1 : ℝ) = (1 : ℝ) • -((1 : ℝ)); simp)
    exact (h'.add (hasDerivWithinAt_id s (Ici 0))).congr_deriv (by norm_num)
  have key := constant_of_has_deriv_right_zero (f := fun s ↦ F.toFun s x + s) (a := 0) (b := t)
    (fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp only [F.map_zero, add_zero] at key
  linarith

end Gradient

section Const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A constant function has gradient `0` everywhere, and the identity is its forward flow. -/
theorem nonempty_negGradientFlow_const (c : ℝ) :
    Nonempty (NegGradientFlow I (fun _ : M ↦ c)) :=
  ⟨{ toFun := fun _ x ↦ x
     gradient := fun _ ↦ 0
     hasMGradientAt := fun x ↦ by
       unfold HasMGradientAt
       rw [map_zero]
       exact hasMFDerivAt_const c x
     map_zero := fun _ ↦ rfl
     map_add := fun _ _ _ _ _ ↦ rfl
     isMIntegralCurveOn := fun x t _ ↦ by
       simp only [neg_zero, ContinuousLinearMap.smulRight_zero]
       exact (hasMFDerivAt_const x t).hasMFDerivWithinAt }⟩

end Const

