import Canon.Geometry.Manifold.ChernSimons.Wilson
import Canon.Models.ChernSimonsLevelEuclideanModels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Canon.Models.CrossProductRealisation
import Mathlib.LinearAlgebra.CrossProduct

open MeasureTheory Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons.WilsonExample

attribute [local instance] LieRing.ofAssociativeRing

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The real Lie algebra `so(3)`: vectors of `ℝ³` under the cross product. A type of its own, so
that no Lie bracket is put on `Fin 3 → ℝ` itself. -/
def So3 : Type := Fin 3 → ℝ

/-- `so(3)` is a Lie ring under the cross product. -/
instance : LieRing So3 := Cross.lieRing (R := ℝ)

/-- `so(3)` is a real vector space (coordinatewise). -/
instance : Module ℝ So3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

/-- The coordinates of an element of `so(3)`: the identity of `ℝ³`, as a linear equivalence. -/
def So3.equiv : So3 ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.refl ℝ (Fin 3 → ℝ)

/-- The bracket of `so(3)` is the cross product. -/
theorem So3.equiv_lie (u v : So3) :
    So3.equiv ⁅u, v⁆ = crossProduct (So3.equiv u) (So3.equiv v) := rfl

/-- `so(3)` is a real Lie algebra: the cross product is bilinear. -/
instance : LieAlgebra ℝ So3 where
  lie_smul t u v := map_smul (crossProduct (So3.equiv u)) t (So3.equiv v)

/-- The dot product of `ℝ³` as a bilinear form. -/
def dotForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u ⬝ᵥ v) add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

/-- The matrix realisation `CrossProductRealisation.crossMatrix` of `so(3)`. -/
def so3Rep : So3 →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℂ where
  toFun u := CrossProductRealisation.crossMatrix (So3.equiv u)
  map_add' u v := CrossProductRealisation.crossMatrix_add (So3.equiv u) (So3.equiv v)
  map_smul' r u := CrossProductRealisation.crossMatrix_smul r (So3.equiv u)
  map_lie' {u v} := CrossProductRealisation.crossMatrix_cross (So3.equiv u) (So3.equiv v)

/-- The trace form of `so(3)` realised by two copies of its spin representation:
`Tr(u v) = -Σᵢ uᵢ vᵢ`; the generators are the standard basis, orthonormal up to the sign `-1`. -/
def so3Trace : GaugeTrace So3 (Fin 3) where
  form := -dotForm.compl₁₂ So3.equiv.toLinearMap So3.equiv.toLinearMap
  basis := (Pi.basisFun ℝ (Fin 3)).map So3.equiv.symm
  exists_realisation := by
    refine ⟨4, so3Rep, ?_,
      fun u v ↦ CrossProductRealisation.trace_crossMatrix_mul (So3.equiv u) (So3.equiv v)⟩
    have h : (fun a ↦ so3Rep (((Pi.basisFun ℝ (Fin 3)).map So3.equiv.symm) a)) =
        fun a ↦ CrossProductRealisation.crossMatrix (Pi.single a 1) :=
      funext fun a ↦ congrArg CrossProductRealisation.crossMatrix (Pi.basisFun_apply ℝ (Fin 3) a)
    exact h ▸ CrossProductRealisation.linearIndependent_crossMatrix
  isOrthonormal := by
    have h : ∀ a b : Fin 3, (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single b 1 =
        if a = b then 1 else 0 := fun a b ↦ by simp [Pi.single_apply, eq_comm]
    refine ⟨fun a ↦ Or.inr ?_, fun a b hab ↦ ?_⟩
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) a) = -1
      rw [Pi.basisFun_apply, h, if_pos rfl]
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) b) = 0
      rw [Pi.basisFun_apply, Pi.basisFun_apply, h, if_neg hab, neg_zero]

/-- The Gaussian profile `g(x) = e^{-|x|²}` on `ℝ³`. -/
def gauss (x : 𝔼) : ℝ := Real.exp (-‖x‖ ^ 2)

/-- The coordinates `u ↦ (u₀, u₁, u₂)` of a tangent vector of `ℝ³`. -/
def coord : 𝔼 →L[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

/-- The gauge field `A = e^{-|x|²} Σₐ tₐ dxᵃ`: its `a`-th coefficient on `u` is `g(x) uₐ`. -/
def gaussA : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ) := fun x ↦ gauss x • coord

/-- The trace form of `so(3)` is minus the dot product of coordinates. -/
theorem so3Trace_form (u v : So3) : so3Trace.form u v = -(So3.equiv u ⬝ᵥ So3.equiv v) := rfl

/-- The generators of `so(3)` are the standard basis vectors. -/
theorem so3Trace_basis (a : Fin 3) : So3.equiv (so3Trace.basis a) = Pi.single a 1 := by
  simp [so3Trace]

/-- The Gaussian profile is differentiable. -/
theorem differentiable_gauss : Differentiable ℝ gauss :=
  (Differentiable.norm_sq ℝ differentiable_id).neg.exp

/-- The coordinates of the standard basis vectors. -/
theorem coord_single (i b : Fin 3) :
    coord (EuclideanSpace.single i 1) b = if b = i then 1 else 0 := by
  simp [coord]

/-- The zero 1-form has zero exterior derivative. -/
theorem dForm_zero (x v z : 𝔼) (b : Fin 3) :
    dForm (0 : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) x v z b = 0 := by
  have h : (fun y : 𝔼 ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Fin 3 → ℝ) (0 : Fin 1)
        ((0 : ∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) ((extChartAt (𝓡 3) x).symm y) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) = fun _ ↦ 0 := by
    funext y
    ext w
    rfl
  unfold dForm
  rw [h, extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rfl

/-- `dA^b(v, z) = ∂_v g · z_b - ∂_z g · v_b` for `A = g Σₐ tₐ dxᵃ`. -/
theorem dForm_gaussA (x v z : 𝔼) (b : Fin 3) :
    dForm gaussA x v z b = fderiv ℝ gauss x v * coord z b - fderiv ℝ gauss x z * coord v b := by
  have h : (fun y : 𝔼 ↦ ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Fin 3 → ℝ) (0 : Fin 1)
      (gaussA ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) =
      fun y ↦ gauss y •
        ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 (Fin 3 → ℝ) (0 : Fin 1) coord := by
    funext y
    rw [extChartAt_model_space_eq_id]
    ext w
    simp [gaussA, mfderiv_id]
    rfl
  have hx : extChartAt (𝓡 3) x x = x := by
    rw [extChartAt_model_space_eq_id]
    rfl
  unfold dForm
  rw [h, hx, extDeriv_apply ((differentiable_gauss x).smul_const _)]
  simp only [ContinuousAlternatingMap.smul_apply, fderiv_smul_const (differentiable_gauss x)]
  simp [Fin.removeNth]
  ring

/-- The Chern–Simons form of `A` on the standard frame: `-2 g(x)³`. -/
theorem csForm_gaussA_frame (x : 𝔼) :
    csForm so3Trace ⟨gaussA, 0⟩ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = -(2 * (gauss x : ℂ) ^ 3) := by
  have hc (u : 𝔼) (a : Fin 3) : GaugeField.coeff (⟨gaussA, 0⟩ : GaugeField (Fin 3) 𝔼) x u a =
      ((gauss x * coord u a : ℝ) : ℂ) := by
    show ((gauss x * coord u a : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
    simp
  have hd (v z : 𝔼) (b : Fin 3) :
      dForm (⟨gaussA, 0⟩ : GaugeField (Fin 3) 𝔼).re x v z b +
        I * dForm (⟨gaussA, 0⟩ : GaugeField (Fin 3) 𝔼).im x v z b =
      ((fderiv ℝ gauss x v * coord z b - fderiv ℝ gauss x z * coord v b : ℝ) : ℂ) := by
    have h1 := dForm_gaussA x v z b
    have h0 := dForm_zero x v z b
    change ((dForm gaussA x v z b : ℝ) : ℂ) + I * ((dForm 0 x v z b : ℝ) : ℂ) = _
    rw [h1, h0]
    simp
  simp only [csForm, hc, hd, so3Trace_form, So3.equiv_lie, so3Trace_basis, coord_single]
  simp [Fin.sum_univ_three, cross_apply, dotProduct, Pi.single_apply]
  ring

/-- The standard volume form takes the value `1` on the standard frame. -/
theorem stdVolume_frame (x : 𝔼) :
    EuclideanModels.stdVolume.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 := by
  have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑EuclideanModels.stdBasis := by
    funext i
    simp
  change EuclideanModels.stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
  rw [h, Module.Basis.det_self]

/-- The Chern–Simons functional of the Gaussian `so(3)` field `A = e^{-|x|²} Σₐ tₐ dxᵃ` on `ℝ³`
(standard orientation and volume, `Tr` minus the dot product): `CS(A) = -(1/8π²) · 2 (π/3)^{3/2}`. -/
theorem chernSimonsFunctional_gaussA :
    ((OrientedVolume.integral EuclideanModels.stdVolume fun x u v z ↦
      ((csForm so3Trace ⟨gaussA, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) =
      -(2 * (π / 3) ^ (3 / 2 : ℝ) / (8 * π ^ 2)) := by
  have hx (x : 𝔼) : (EuclideanModels.stdVolume.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ •
      ((csForm so3Trace ⟨gaussA, 0⟩ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1)).re : ℂ) = ((-2 * Real.exp (-3 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [stdVolume_frame, csForm_gaussA_frame, inv_one, one_smul]
    have he : gauss x ^ 3 = Real.exp (-3 * ‖x‖ ^ 2) := by
      rw [gauss, ← Real.exp_nat_mul]
      ring_nf
    rw [← he]
    norm_cast
    simp
  unfold OrientedVolume.integral OrientedVolumeN.integral
  rw [show EuclideanModels.stdVolume.μ = volume from rfl]
  simp only [hx]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 3),
    finrank_euclideanSpace_fin]
  norm_num [neg_div]

/-- The example is not degenerate: the functional is not `0` on the Gaussian `so(3)` field. -/
theorem chernSimonsFunctional_gaussA_ne_zero :
    ((OrientedVolume.integral EuclideanModels.stdVolume fun x u v z ↦
      ((csForm so3Trace ⟨gaussA, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) ≠ 0 := by
  rw [chernSimonsFunctional_gaussA, neg_ne_zero]
  positivity

end ChernSimons.WilsonExample
