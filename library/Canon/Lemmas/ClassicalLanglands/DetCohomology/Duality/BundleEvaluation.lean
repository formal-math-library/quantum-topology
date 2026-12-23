import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Mathlib.LinearAlgebra.Contraction

/-!
# Evaluation of a bundle against its twisted dual

Over an affine open `U` the sections of `M^∨ ⊗ W`, `M` a vector bundle and `W` quasi-coherent,
are the linear maps from the sections of `M` to those of `W`. This evaluation commutes with
restriction, with maps of `M` and of `W`, and with pullback.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.bijective_twistEval`.
* `AlgebraicGeometry.Scheme.Modules.twistEval_res`,
  `AlgebraicGeometry.Scheme.Modules.twistEval_dualMap`,
  `AlgebraicGeometry.Scheme.Modules.twistEval_map`,
  `AlgebraicGeometry.Scheme.Modules.twistEval_pullbackSection`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TensorProduct Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

variable {X Y : Scheme.{u}} {M M' W W' : X.Modules}

/-- The value of a section of the dual at the sections over the same open. -/
def dualSectionEval (M : X.Modules) (U : X.Opens) :
    Γ(dual M, U) →ₗ[Γ(X, U)] Module.Dual Γ(X, U) Γ(M, U) :=
  functionalsEval M U

/-- Evaluation of the sections of `M` against those of `M^∨ ⊗ W` over an affine open. -/
def twistEval (hM : M.IsVectorBundle) [W.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(tensorObj (dual M) W, U) →ₗ[Γ(X, U)] Γ(W, U) :=
  haveI := hM.dual.isQuasicoherent
  (((dualTensorHom Γ(X, U) Γ(M, U) Γ(W, U)).comp
      ((dualSectionEval M U).rTensor Γ(W, U))).comp
    (LinearEquiv.ofBijective (tmulLinear (dual M) W U)
      (bijective_tmulLinear hU)).symm.toLinearMap).flip

/-- A property of sections of `M^∨ ⊗ W` over an affine open may be tested on products. -/
theorem twist_induction [W.IsQuasicoherent] {U : X.Opens}
    {p : Γ(tensorObj (dual M) W, U) → Prop} (hM : M.IsVectorBundle) (hU : IsAffineOpen U)
    (hadd : ∀ a b, p a → p b → p (a + b))
    (htmul : ∀ (φ : Γ(dual M, U)) w, p (tmul φ w)) (n) : p n := by
  have := hM.dual.isQuasicoherent
  obtain ⟨x, rfl⟩ := (bijective_tmulLinear (M := dual M) (N := W) hU).2 n
  refine x.induction_on ?_ htmul fun a b ha hb => ?_
  · have h0 := htmul 0 0
    rwa [tmul, TensorProduct.tmul_zero] at h0
  · rw [map_add]
    exact hadd _ _ ha hb

variable (hM : M.IsVectorBundle) [W.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)

/-- Evaluation at a product of a functional and a section. -/
theorem twistEval_tmul (m : Γ(M, U)) (φ : Γ(dual M, U)) (w : Γ(W, U)) :
    twistEval hM hU m (tmul φ w) = dualSectionEval M U φ m • w := by
  have := hM.dual.isQuasicoherent
  simp only [twistEval, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofBijective (tmulLinear (dual M) W U) (bijective_tmulLinear hU)).symm
      (tmul φ w) = φ ⊗ₜ w from
    (LinearEquiv.symm_apply_eq _).2 rfl, LinearMap.rTensor_tmul, dualTensorHom_apply]

/-- Over an affine open the sections of `M^∨ ⊗ W` are the linear maps from those of `M` to those
of `W`. -/
theorem IsVectorBundle.bijective_twistEval :
    Function.Bijective (twistEval (W := W) hM hU).flip := by
  have := hM.moduleFinite hU
  have := hM.projective hU
  rw [twistEval, LinearMap.flip_flip, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (dualTensorHom_bijective.comp ((LinearEquiv.ofBijective (dualSectionEval M U)
    (hM.bijective_functionalsEval hU)).rTensor Γ(W, U)).bijective).comp (LinearEquiv.bijective _)

/-- Evaluation commutes with restriction. -/
theorem twistEval_res {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U) (m : Γ(M, U))
    (n : Γ(tensorObj (dual M) W, U)) :
    twistEval hM hV (M.res h m) ((tensorObj (dual M) W).res h n) =
      W.res h (twistEval hM hU m n) := by
  induction n using twist_induction (W := W) hM hU with
  | hadd a b ha hb => simp only [res, map_add] at ha hb ⊢; rw [ha, hb]
  | htmul φ w =>
    rw [twistEval_tmul, res_smul,
      show (tensorObj (dual M) W).res h (tmul φ w) =
        tmul ((dual M).res h φ) (W.res h w) from res_tmul h _ _, twistEval_tmul]
    exact congrArg (· • W.res h w) (functionalsEval_restrict h φ m)

/-- Evaluation commutes with a map of the bundle and its transpose. -/
theorem twistEval_dualMap (hM' : M'.IsVectorBundle) (g : M ⟶ M') (m : Γ(M, U))
    (n : Γ(tensorObj (dual M') W, U)) :
    twistEval hM hU m ((tensorMap (dualMap g) (𝟙 W)).app U n) =
      twistEval hM' hU (g.app U m) n := by
  induction n using twist_induction (W := W) hM' hU with
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | htmul φ w =>
    rw [tensorMap_app_tmul]
    refine (twistEval_tmul hM hU m _ _).trans ?_
    rw [twistEval_tmul]
    rfl

/-- Evaluation commutes with a map of the twist. -/
theorem twistEval_map [W'.IsQuasicoherent] (η : W ⟶ W') (m : Γ(M, U))
    (n : Γ(tensorObj (dual M) W, U)) :
    twistEval hM hU m ((tensorMap (𝟙 (dual M)) η).app U n) = η.app U (twistEval hM hU m n) := by
  induction n using twist_induction (W := W) hM hU with
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | htmul φ w =>
    rw [tensorMap_app_tmul]
    refine (twistEval_tmul hM hU m _ _).trans ?_
    rw [twistEval_tmul, Hom.app_smul]
    rfl

/-- The comparison of the pullback of `M^∨ ⊗ W` with the twisted dual of the pullback. -/
def twistPullback (g : Y ⟶ X) (M W : X.Modules) :
    (pullback g).obj (tensorObj (dual M) W) ⟶
      tensorObj (dual ((pullback g).obj M)) ((pullback g).obj W) :=
  tensorPullback g (dual M) W ≫ tensorMap (dualPullback g M) (𝟙 _)

/-- Evaluation commutes with pullback. -/
theorem twistEval_pullbackSection (g : Y ⟶ X)
    (hgM : ((pullback g).obj M).IsVectorBundle) [((pullback g).obj W).IsQuasicoherent]
    {V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ g ⁻¹ᵁ U) (m : Γ(M, U))
    (n : Γ(tensorObj (dual M) W, U)) :
    twistEval hgM hV (pullbackSectionHom g M h m)
        ((twistPullback g M W).app V (pullbackSectionHom g (tensorObj (dual M) W) h n)) =
      pullbackSectionHom g W h (twistEval hM hU m n) := by
  induction n using twist_induction (W := W) hM hU with
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | htmul φ w =>
    rw [twistEval_tmul, pullbackSection_smul]
    have key : (twistPullback g M W).app V
        (pullbackSectionHom g (tensorObj (dual M) W) h (tmul φ w)) =
        tmul (show Γ(dual ((pullback g).obj M), V) from
          restrictFunctionals h (pullbackFunctional g φ)) (pullbackSectionHom g W h w) := by
      refine (ConcreteCategory.congr_hom ((twistPullback g M W).mapPresheaf.naturality
        (homOfLE h).op) (pullbackSec g (tensorObj (dual M) W) U _)).trans ?_
      refine (congrArg ((tensorObj (dual ((pullback g).obj M)) ((pullback g).obj W)).res h) ?_).trans
        (res_tmul h (show Γ(dual ((pullback g).obj M), g ⁻¹ᵁ U) from pullbackFunctional g φ)
          (pullbackSec g W U w))
      refine (congrArg ((tensorMap (dualPullback g M) (𝟙 _)).app (g ⁻¹ᵁ U))
        (tensorPullback_app_tmul g (dual M) W U _ w)).trans ?_
      rw [tensorMap_app_tmul, dualPullback_app_pullbackSec]
      rfl
    rw [key, twistEval_tmul]
    refine congrArg (· • pullbackSectionHom g W h w) ?_
    refine (functionalsEval_restrict h (pullbackFunctional g φ) (pullbackSec g M U m)).trans ?_
    exact congrArg (resRing h) (pullbackFunctional_pullbackSec g φ m)

end AlgebraicGeometry.Scheme.Modules
