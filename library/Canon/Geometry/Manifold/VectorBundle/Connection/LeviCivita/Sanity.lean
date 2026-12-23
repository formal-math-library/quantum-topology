import Canon.Geometry.Manifold.VectorBundle.Connection.LeviCivita
import Mathlib.Analysis.InnerProductSpace.Calculus

open Bundle VectorField
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace LeviCivitaSanity

set_option backward.isDefEq.respectTransparency false

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space, `mvfderiv` is the Fréchet derivative. -/
theorem mvfderiv_modelSpace (g : E → ℝ) (x : E) : mvfderiv 𝓘(ℝ, E) g x = fderiv ℝ g x := by
  ext v
  show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x v) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- A 1-form on `E` as a map `E → (E →L[ℝ] ℝ)`. -/
abbrev oneFormFun (θ : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) : E → E →L[ℝ] ℝ :=
  θ

/-- In the model-space trivialisation, a covector is its own coordinate. -/
theorem triv_oneForm (x₀ x : E) (φ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) :
    (trivializationAt (E →L[ℝ] ℝ) (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) x₀
      ⟨x, φ⟩).2 = φ := by
  rw [hom_trivializationAt_apply]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply]
  rfl

/-- A 1-form on `E` differentiable as a section is differentiable as a map. -/
theorem differentiableAt_oneForm {θ : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x}
    {x₀ : E} (h : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)) x₀) :
    DifferentiableAt ℝ (oneFormFun θ) x₀ := by
  have h' := (mdifferentiableAt_section _ θ).1 h
  simp only [triv_oneForm] at h'
  exact mdifferentiableAt_iff_differentiableAt.1 h'

/-- A constant 1-form on `E` is a smooth section. -/
theorem contMDiff_const_oneForm (φ : E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) x φ) := by
  intro x
  rw [contMDiffAt_section]
  simp only [triv_oneForm]
  exact contMDiffAt_const

/-- A smooth vector field on `E` is differentiable as a map `E → E`. -/
theorem differentiableAt_vectorField {X : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (h : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun y => TotalSpace.mk' E y (X y)))
    (x : E) : DifferentiableAt ℝ (X : E → E) x := by
  have h' := (contMDiffAt_section x).1 (h x)
  simp only [trivializationAt_model_space_apply] at h'
  exact mdifferentiableAt_iff_differentiableAt.1 (h'.mdifferentiableAt (by simp))

/-- A constant vector field on `E` is smooth. -/
theorem contMDiff_const_vectorField (v : E) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := fun x : E => TangentSpace 𝓘(ℝ, E) x) y v) := by
  intro x
  rw [contMDiffAt_section]
  simp only [trivializationAt_model_space_apply]
  exact contMDiffAt_const

/-- The Lie bracket of vector fields on `E` is `DW(V) - DV(W)`. -/
theorem mlieBracket_modelSpace (V W : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) :
    mlieBracket 𝓘(ℝ, E) V W x = fderiv ℝ (W : E → E) x (V x) - fderiv ℝ (V : E → E) x (W x) := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rfl

/-- `Dθ(X)(Y) - Dθ(Y)(X) = X θ(Y) - Y θ(X) - θ([X, Y])` for maps of a normed space. -/
theorem fderiv_antisymm {θ : E → E →L[ℝ] ℝ} {X Y : E → E} {x : E} (hθ : DifferentiableAt ℝ θ x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ θ x (X x) (Y x) - fderiv ℝ θ x (Y x) (X x) =
      fderiv ℝ (fun y => θ y (Y y)) x (X x) - fderiv ℝ (fun y => θ y (X y)) x (Y x)
        - θ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  rw [fderiv_clm_apply hθ hY, fderiv_clm_apply hθ hX]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  abel

/-- The 1-form `Φ_B` with values in `Hom(τ*, τ*)`, `(Φ_B θ)(v, w) = θ(B v w)`, for a bilinear
`B : E × E → E`. -/
def twist (B : E →L[ℝ] E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)).flip B ∘L
    ContinuousLinearMap.compL ℝ E E ℝ

/-- `(Φ_B θ)(v, w) = θ(B v w)`. -/
theorem twist_apply (B : E →L[ℝ] E →L[ℝ] E) (θ : E →L[ℝ] ℝ) (v w : E) :
    twist B θ v w = θ (B v w) := rfl

end Helpers

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flat connection `d` on the cotangent bundle of the normed space `E`: `(∇θ)(x) = Dθ(x)`,
all Christoffel symbols zero. -/
def flatCov : CovariantDerivative 𝓘(ℝ, E) (E →L[ℝ] ℝ)
    (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) where
  toFun θ x := (fderiv ℝ (oneFormFun θ) x : E →L[ℝ] E →L[ℝ] ℝ)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => by
        have h := fderiv_add (differentiableAt_oneForm hσ) (differentiableAt_oneForm hσ')
        exact h
      leibniz := fun hσ hg _ => by
        rw [mvfderiv_modelSpace]
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (differentiableAt_oneForm hσ)
        exact h }

/-- The twisted connection `d + Φ_B` on the cotangent bundle of `E`. -/
def twistCov (B : E →L[ℝ] E →L[ℝ] E) : CovariantDerivative 𝓘(ℝ, E) (E →L[ℝ] ℝ)
    (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) :=
  (flatCov (E := E)).addOneForm fun _ => twist (E := E) B

/-- `(∇_v θ)(w) = Dθ(v)(w) + θ(B v w)` for the twisted connection `d + Φ_B`. -/
theorem twistCov_apply (B : E →L[ℝ] E →L[ℝ] E)
    (θ : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) (x v w : E) :
    (twistCov B θ x v w : ℝ) = fderiv ℝ (oneFormFun θ) x v w + θ x (B v w) := rfl

/-- The twisted connection `d + Φ_B` is the flat connection plus `θ(B v w)`. -/
theorem twistCov_apply_flat (B : E →L[ℝ] E →L[ℝ] E)
    (θ : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial E ℝ x) (x v w : E) :
    (twistCov B θ x v w : ℝ) = (flatCov θ x v w : ℝ) + θ x (B v w) := rfl

/-- The flat connection `d` on `τ*` of any normed space is symmetric; for
`θ = f dg` this is `d(f dg) = df ∧ dg`, which is not `0`. -/
theorem flatCov_isSymmetric : (flatCov (E := E)).IsSymmetric := by
  intro θ X Y hθ hX hY x
  have h := fderiv_antisymm (differentiableAt_oneForm ((hθ x).mdifferentiableAt (by simp)))
    (differentiableAt_vectorField hX x) (differentiableAt_vectorField hY x)
  rw [mvfderiv_modelSpace, mvfderiv_modelSpace, mlieBracket_modelSpace]
  exact h

/-- Characterisation: `d + Φ_B` is symmetric when `B` is symmetric (`Γᵏᵢⱼ = Γᵏⱼᵢ`). -/
theorem twistCov_isSymmetric (B : E →L[ℝ] E →L[ℝ] E) (hB : ∀ v w, B v w = B w v) :
    (twistCov B).IsSymmetric := by
  intro θ X Y hθ hX hY x
  have h := flatCov_isSymmetric θ X Y hθ hX hY x
  rw [twistCov_apply, twistCov_apply, hB (Y x) (X x), add_sub_add_right_eq_sub]
  exact h

end Flat

section NonSymmetric

/-- The skew bilinear map `B(v, w) = (v₁w₂ - v₂w₁, 0)` on `ℝ²`. -/
def skewB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.inl ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)
    - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.inl ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Non-instance: `d + Φ` with skew `Φ(dx)(∂x, ∂y) = 1` on `ℝ²` is not symmetric. -/
theorem not_isSymmetric_twistCov_skew : ¬ (twistCov skewB).IsSymmetric := by
  intro h
  have h0 := h (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => ((1 : ℝ), (0 : ℝ)))
    (fun _ => ((0 : ℝ), (1 : ℝ))) (contMDiff_const_oneForm _) (contMDiff_const_vectorField _)
    (contMDiff_const_vectorField _) 0
  rw [twistCov_apply, twistCov_apply, mvfderiv_modelSpace, mvfderiv_modelSpace,
    mlieBracket_modelSpace] at h0
  change fderiv ℝ (fun _ : ℝ × ℝ => ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ((1 : ℝ), (0 : ℝ))
        ((0 : ℝ), (1 : ℝ))
      + ContinuousLinearMap.fst ℝ ℝ ℝ (skewB ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)))
      - (fderiv ℝ (fun _ : ℝ × ℝ => ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ((0 : ℝ), (1 : ℝ))
        ((1 : ℝ), (0 : ℝ))
      + ContinuousLinearMap.fst ℝ ℝ ℝ (skewB ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))))
    = fderiv ℝ (fun _ : ℝ × ℝ => ContinuousLinearMap.fst ℝ ℝ ℝ ((0 : ℝ), (1 : ℝ))) 0
        ((1 : ℝ), (0 : ℝ))
      - fderiv ℝ (fun _ : ℝ × ℝ => ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (0 : ℝ))) 0
        ((0 : ℝ), (1 : ℝ))
      - ContinuousLinearMap.fst ℝ ℝ ℝ
        (fderiv ℝ (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ))) 0 ((1 : ℝ), (0 : ℝ))
          - fderiv ℝ (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) 0 ((0 : ℝ), (1 : ℝ))) at h0
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, skewB, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul,
    ContinuousLinearMap.coe_snd', zero_smul, sub_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, zero_add, zero_sub, neg_apply, Prod.neg_mk, neg_zero,
    sub_neg_eq_add, sub_self, Prod.fst_zero, add_self_eq_zero, one_ne_zero] at h0

end NonSymmetric

section OneDim

/-- For a bilinear form `B` on `ℝ`, `B a b - B b a = 0`. -/
theorem bilin_sub_swap (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (a b : ℝ) : B a b - B b a = 0 := by
  have h : ∀ s t : ℝ, B s t = s * (t * B 1 1) := by
    intro s t
    have e : B s t = B (s • 1) (t • 1) := by simp only [smul_eq_mul, mul_one]
    rw [e, map_smul, B.map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [h a b, h b a]
  ring

/-- Degenerate case: on the 1-manifold `ℝ` every connection on `τ*` is symmetric, since
`Λ² τ* = 0`: both sides of the symmetry identity are antisymmetric bilinear forms on `ℝ`. -/
theorem isSymmetric_of_real
    (cov : CovariantDerivative 𝓘(ℝ, ℝ) (ℝ →L[ℝ] ℝ)
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Trivial ℝ ℝ x)) :
    cov.IsSymmetric := by
  intro θ X Y hθ hX hY x
  rw [← flatCov_isSymmetric θ X Y hθ hX hY x]
  exact (bilin_sub_swap (cov θ x) (X x) (Y x)).trans
    (bilin_sub_swap (flatCov θ x) (X x) (Y x)).symm

end OneDim

section Metric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `D⟨Y, Z⟩(v) = ⟨DY(v), Z⟩ + ⟨DZ(v), Y⟩`, as derivatives of `Y♭` and `Z♭`. -/
theorem fderiv_inner_flat {Y Z : F → F} {x : F} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (v : F) :
    fderiv ℝ (fun y => ⟪Y y, Z y⟫_ℝ) x v =
      fderiv ℝ (fun y => innerSL ℝ (Y y)) x v (Z x)
        + fderiv ℝ (fun y => innerSL ℝ (Z y)) x v (Y x) := by
  have hY' : HasFDerivAt (fun y => innerSL ℝ (Y y)) ((innerSL ℝ).comp (fderiv ℝ Y x)) x :=
    (innerSL ℝ).hasFDerivAt.comp x hY.hasFDerivAt
  have hZ' : HasFDerivAt (fun y => innerSL ℝ (Z y)) ((innerSL ℝ).comp (fderiv ℝ Z x)) x :=
    (innerSL ℝ).hasFDerivAt.comp x hZ.hasFDerivAt
  rw [fderiv_inner_apply ℝ hY hZ, hY'.fderiv, hZ'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [real_inner_comm (fderiv ℝ Z x v) (Y x)]
  ring

/-- On an inner product space `F` (for instance `ℝⁿ`) with its standard metric, the flat
connection `d` on `τ*`, with vanishing Christoffel symbols, is the Levi-Civita connection. -/
theorem flatCov_isLeviCivita : (flatCov (E := F)).IsLeviCivita := by
  refine ⟨flatCov_isSymmetric, fun X Y Z hX hY hZ x => ?_⟩
  rw [mvfderiv_modelSpace]
  exact fderiv_inner_flat (differentiableAt_vectorField hY x) (differentiableAt_vectorField hZ x)
    (X x)

/-- Non-instance: on `ℝ`, the connection `d + Φ` with `Φ(θ)(v, w) = θ(v w)` is symmetric but not
compatible with the metric, so it is not the Levi-Civita connection:
`∂ ⟨1, 1⟩ = 0 ≠ 2 = (∇_∂ 1♭)(1) + (∇_∂ 1♭)(1)`. -/
theorem not_isLeviCivita_twistCov_mul :
    ¬ (twistCov (ContinuousLinearMap.mul ℝ ℝ)).IsLeviCivita := by
  rintro ⟨-, h⟩
  have c := contMDiff_const_vectorField (E := ℝ) 1
  have h0 := h (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) c c c 0
  have h2 := (flatCov_isLeviCivita (F := ℝ)).2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) c c c 0
  rw [twistCov_apply_flat] at h0
  simp only [innerSL_apply_apply, ContinuousLinearMap.mul_apply', mul_one,
    real_inner_self_eq_norm_sq, norm_tangentSpace_vectorSpace, norm_one, one_pow] at h0 h2
  linarith

/-- Characterisation: that same connection `d + Φ` on `ℝ` is symmetric, so the failure above is
the metric condition alone. -/
theorem twistCov_mul_isSymmetric : (twistCov (ContinuousLinearMap.mul ℝ ℝ)).IsSymmetric :=
  twistCov_isSymmetric _ fun v w => mul_comm v w

/-- The bilinear map `B(v, w) = Re(v) · (i w)` on `ℂ ≅ ℝ²`. For each `v`, `B v` is skew-adjoint,
and `B(1, i) = -1 ≠ 0 = B(i, 1)`. -/
def rotB : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (ContinuousLinearMap.mul ℝ ℂ Complex.I)

/-- `B(v, w) = Re(v) · (i w)`. -/
theorem rotB_apply (v w : ℂ) : rotB v w = v.re • (Complex.I * w) := rfl

/-- The connection `d + Φ` with `B(v, w) = Re(v) · (i w)` on `ℂ` is compatible with the
metric, since each `B v` is skew-adjoint. So the non-instance below fails on symmetry alone. -/
theorem twistCov_rotB_metric (X Y Z : Π x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x)
    (hX : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y => TotalSpace.mk' ℂ y (X y)))
    (hY : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y => TotalSpace.mk' ℂ y (Y y)))
    (hZ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y => TotalSpace.mk' ℂ y (Z y)))
    (x : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ ⟪Y y, Z y⟫_ℝ) x (X x) =
      (twistCov rotB (fun y ↦ innerSL ℝ (Y y)) x (X x) (Z x) : ℝ)
        + (twistCov rotB (fun y ↦ innerSL ℝ (Z y)) x (X x) (Y x) : ℝ) := by
  have h2 := (flatCov_isLeviCivita (F := ℂ)).2 X Y Z hX hY hZ x
  rw [twistCov_apply_flat, twistCov_apply_flat, h2]
  simp only [innerSL_apply_apply, rotB_apply]
  have key : ∀ a b : ℂ, ⟪a, Complex.I * b⟫_ℝ + ⟪b, Complex.I * a⟫_ℝ = 0 := by
    intro a b
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  have := key (Y x) (Z x)
  simp only [real_inner_smul_right]
  linear_combination -(X x).re * this

/-- Non-instance: on `ℂ ≅ ℝ²`, the connection `d + Φ` with `B(v, w) = Re(v) · (i w)` is compatible
with the metric (`twistCov_rotB_metric`) but not symmetric, so it is not the Levi-Civita
connection: for `θ = Re`, `X = 1`, `Y = i`, `θ(B(1, i)) - θ(B(i, 1)) = -1 ≠ 0 = dθ(X, Y)`. -/
theorem not_isLeviCivita_twistCov_rotB : ¬ (twistCov rotB).IsLeviCivita := by
  rintro ⟨h, -⟩
  have h0 := h (fun _ => Complex.reCLM) (fun _ => (1 : ℂ)) (fun _ => Complex.I)
    (contMDiff_const_oneForm _) (contMDiff_const_vectorField _)
    (contMDiff_const_vectorField _) 0
  rw [twistCov_apply, twistCov_apply, mvfderiv_modelSpace, mvfderiv_modelSpace,
    mlieBracket_modelSpace] at h0
  change fderiv ℝ (fun _ : ℂ => Complex.reCLM) 0 1 Complex.I + Complex.reCLM (rotB 1 Complex.I)
      - (fderiv ℝ (fun _ : ℂ => Complex.reCLM) 0 Complex.I 1
        + Complex.reCLM (rotB Complex.I 1))
    = fderiv ℝ (fun _ : ℂ => Complex.reCLM Complex.I) 0 1
      - fderiv ℝ (fun _ : ℂ => Complex.reCLM 1) 0 Complex.I
      - Complex.reCLM (fderiv ℝ (fun _ : ℂ => Complex.I) 0 1
        - fderiv ℝ (fun _ : ℂ => (1 : ℂ)) 0 Complex.I) at h0
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, rotB_apply, Complex.one_re,
    Complex.I_mul_I, smul_neg, one_smul, Complex.reCLM_apply, Complex.neg_re, zero_add,
    Complex.I_re, mul_one, zero_smul, Complex.zero_re, add_zero, sub_zero, sub_self,
    neg_eq_zero, one_ne_zero] at h0

end Metric

section Empty

/-- Degenerate case: on an empty manifold every connection on `τ*` is the Levi-Civita connection
of every metric; both conditions quantify over the (absent) points. -/
theorem isLeviCivita_of_isEmpty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsEmpty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    cov.IsLeviCivita :=
  ⟨fun _ _ _ _ _ _ x => isEmptyElim x, fun _ _ _ _ _ _ x => isEmptyElim x⟩

end Empty

end LeviCivitaSanity
