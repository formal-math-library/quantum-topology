import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack.Sanity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

namespace CharacterStackFurtherChecks

open MvPolynomial
open scoped TensorProduct

variable {ι n R : Type*} [DecidableEq ι] [Fintype n] [CommRing R]

/-- `ρ(-r^{2,1}) = ρ(r)`.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem antisymmPart_neg_comm {M : Type*} [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    (r : M ⊗[R] M) :
    TensorProduct.antisymmPart (-TensorProduct.comm R M M r) = TensorProduct.antisymmPart r := by
  rw [TensorProduct.antisymmPart, TensorProduct.antisymmPart, map_neg, TensorProduct.comm_comm]
  congr 1
  abel

/-- `t(-r^{2,1}) = -t(r)`.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem symmPart_neg_comm {M : Type*} [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    (r : M ⊗[R] M) :
    TensorProduct.symmPart (-TensorProduct.comm R M M r) = -TensorProduct.symmPart r := by
  rw [TensorProduct.symmPart, TensorProduct.symmPart, map_neg, TensorProduct.comm_comm,
    ← smul_neg]
  congr 1
  abel

/-- `x^r` and `y^l` commute: right and left translation commute infinitesimally.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem rightTranslationField_lie_leftTranslationField (a : ι) (x y : Matrix n n R) :
    ⁅Matrix.rightTranslationField a x, Matrix.leftTranslationField a y⁆ =
      (0 : Derivation R (MvPolynomial (ι × n × n) R) (MvPolynomial (ι × n × n) R)) := by
  refine derivation_ext fun b => ?_
  by_cases h : b.1 = a
  · subst h
    simp only [Matrix.rightTranslationField, Matrix.leftTranslationField, LinearMap.coe_mk,
      AddHom.coe_mk, Derivation.commutator_apply, mkDerivation_X, ↓reduceIte, map_sum,
      Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero, add_zero, zero_add,
      Finset.mul_sum, Derivation.coe_zero, Pi.zero_apply]
    rw [sub_eq_zero]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · simp [Derivation.commutator_apply, Matrix.rightTranslationField,
      Matrix.leftTranslationField, h]

/-- `x ↦ x^r - y^l` is a Lie algebra map `gl_n ⊕ gl_n → Der(𝒪)`, for every `n` and every
commutative ring: the first copy by `x ↦ x^r`, the second by `y ↦ -y^l`, the two commuting.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem reflectionEquationClassicalAction_lie (a : ι) (p q : Matrix n n R × Matrix n n R) :
    ⁅Matrix.reflectionEquationClassicalAction (ι := ι) a p,
        Matrix.reflectionEquationClassicalAction a q⁆ =
      Matrix.reflectionEquationClassicalAction a
        (p.1 * q.1 - q.1 * p.1, p.2 * q.2 - q.2 * p.2) := by
  change ⁅Matrix.rightTranslationField a p.1 - Matrix.leftTranslationField a p.2,
      Matrix.rightTranslationField a q.1 - Matrix.leftTranslationField a q.2⁆ =
    Matrix.rightTranslationField a (p.1 * q.1 - q.1 * p.1) -
      Matrix.leftTranslationField a (p.2 * q.2 - q.2 * p.2)
  refine Derivation.ext fun f => ?_
  have e₁ := DFunLike.congr_fun (CharacterStackSanity.rightTranslationField_lie a p.1 q.1) f
  have e₂ := DFunLike.congr_fun (rightTranslationField_lie_leftTranslationField a p.1 q.2) f
  have e₃ := DFunLike.congr_fun (rightTranslationField_lie_leftTranslationField a q.1 p.2) f
  have e₄ := DFunLike.congr_fun (CharacterStackSanity.leftTranslationField_lie a p.2 q.2) f
  simp only [Derivation.commutator_apply, Derivation.coe_sub, Pi.sub_apply, map_sub,
    Derivation.coe_neg, Pi.neg_apply, Derivation.coe_zero, Pi.zero_apply] at e₁ e₂ e₃ e₄ ⊢
  linear_combination e₁ - e₂ + e₃ + e₄

section Exp

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- `x^l` is the derivation `f ↦ d/ds|₀ f(exp(sx) · g)` (on factor `a`), the right-invariant
field of `x` in the usual sense, at every point `g ∈ Mat_n(ℝ)^ι`; over `ℝ`.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem leftTranslationField_hasDerivAt_exp {n : Type*} [Fintype n] [DecidableEq n] (a : ι)
    (x : Matrix n n ℝ) (g : ι → Matrix n n ℝ) (f : MvPolynomial (ι × n × n) ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun b : ι × n × n => if b.1 = a then
        (NormedSpace.exp (s • x) * g a) b.2.1 b.2.2 else g b.1 b.2.1 b.2.2) f)
      (eval (fun b : ι × n × n => g b.1 b.2.1 b.2.2) (Matrix.leftTranslationField a x f)) 0 := by
  set ψ : ℝ → ι × n × n → ℝ := fun s b => if b.1 = a then
    (NormedSpace.exp (s • x) * g a) b.2.1 b.2.2 else g b.1 b.2.1 b.2.2 with hψ
  have hM := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) x (0 : ℝ)).mul_const (g a)
  have h0 : ψ 0 = fun b => g b.1 b.2.1 b.2.2 := by
    funext b
    by_cases h : b.1 = a
    · simp only [hψ, h, ↓reduceIte, zero_smul, NormedSpace.exp_zero, one_mul]
    · simp only [hψ, h, ↓reduceIte]
  have hφ : ∀ b : ι × n × n, HasDerivAt (fun s : ℝ => ψ s b)
      (if b.1 = a then (x * g a) b.2.1 b.2.2 else 0) 0 := by
    intro b
    by_cases h : b.1 = a
    · simp only [hψ, h, ↓reduceIte]
      refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM b.2.1) b.2.2).congr_deriv ?_
      rw [zero_smul, NormedSpace.exp_zero, mul_one]
    · simp only [hψ, h, ↓reduceIte]
      exact hasDerivAt_const _ _
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, MvPolynomial.derivation_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hφ b)).congr_deriv ?_
    have h0' : (fun b' : ι × n × n => if b'.1 = a then
        (NormedSpace.exp ((0 : ℝ) • x) * g a) b'.2.1 b'.2.2 else g b'.1 b'.2.1 b'.2.2) =
        fun b' => g b'.1 b'.2.1 b'.2.2 := h0
    simp only [h0, h0', Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X]
    by_cases h : b.1 = a
    · subst h
      simp only [Matrix.leftTranslationField, LinearMap.coe_mk, AddHom.coe_mk, mkDerivation_X,
        ↓reduceIte, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply]
      ring
    · simp only [Matrix.leftTranslationField, LinearMap.coe_mk, AddHom.coe_mk, mkDerivation_X, h,
        ↓reduceIte, map_zero]
      ring

/-- `x^r` is the derivation `f ↦ d/ds|₀ f(g · exp(sx))` (on factor `a`), the left-invariant
field of `x` in the usual sense, at every point `g ∈ Mat_n(ℝ)^ι`; over `ℝ`.
Module: `CharacterStack`.
Catalogue: qt-def-semenov-tian-shansky-poisson-structure-on-g. -/
theorem rightTranslationField_hasDerivAt_exp {n : Type*} [Fintype n] [DecidableEq n] (a : ι)
    (x : Matrix n n ℝ) (g : ι → Matrix n n ℝ) (f : MvPolynomial (ι × n × n) ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun b : ι × n × n => if b.1 = a then
        (g a * NormedSpace.exp (s • x)) b.2.1 b.2.2 else g b.1 b.2.1 b.2.2) f)
      (eval (fun b : ι × n × n => g b.1 b.2.1 b.2.2) (Matrix.rightTranslationField a x f)) 0 := by
  set ψ : ℝ → ι × n × n → ℝ := fun s b => if b.1 = a then
    (g a * NormedSpace.exp (s • x)) b.2.1 b.2.2 else g b.1 b.2.1 b.2.2 with hψ
  have hM := (hasDerivAt_exp_smul_const (𝕂 := ℝ) x (0 : ℝ)).const_mul (g a)
  have h0 : ψ 0 = fun b => g b.1 b.2.1 b.2.2 := by
    funext b
    by_cases h : b.1 = a
    · simp only [hψ, h, ↓reduceIte, zero_smul, NormedSpace.exp_zero, mul_one]
    · simp only [hψ, h, ↓reduceIte]
  have hφ : ∀ b : ι × n × n, HasDerivAt (fun s : ℝ => ψ s b)
      (if b.1 = a then (g a * x) b.2.1 b.2.2 else 0) 0 := by
    intro b
    by_cases h : b.1 = a
    · simp only [hψ, h, ↓reduceIte]
      refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM b.2.1) b.2.2).congr_deriv ?_
      rw [zero_smul, NormedSpace.exp_zero, one_mul]
    · simp only [hψ, h, ↓reduceIte]
      exact hasDerivAt_const _ _
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, MvPolynomial.derivation_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hφ b)).congr_deriv ?_
    have h0' : (fun b' : ι × n × n => if b'.1 = a then
        (g a * NormedSpace.exp ((0 : ℝ) • x)) b'.2.1 b'.2.2 else g b'.1 b'.2.1 b'.2.2) =
        fun b' => g b'.1 b'.2.1 b'.2.2 := h0
    simp only [h0, h0', Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X]
    by_cases h : b.1 = a
    · subst h
      simp only [Matrix.rightTranslationField, LinearMap.coe_mk, AddHom.coe_mk, mkDerivation_X,
        ↓reduceIte, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply]
      ring
    · simp only [Matrix.rightTranslationField, LinearMap.coe_mk, AddHom.coe_mk, mkDerivation_X, h,
        ↓reduceIte, map_zero]
      ring

end Exp

end CharacterStackFurtherChecks
