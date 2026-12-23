/-
Clifford matrices of spinors in dimension four and the heat densities of twisted Dirac operators.
-/
import Canon.Lemmas.Clifford.DimensionFour.HeatDensity
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The spinor model and the two densities

Four two by two matrices `c a` from positive to negative spinors give Clifford matrices on
`S⁺ ⊕ S⁻`.  With the orientation `(c 0)ᴴ c 1 (c 2)ᴴ c 3 = -1` the supertrace of the volume element
times a twist `N` is `-4 Matrix.trace N`.  The supertraces at the fourth order are computed for the twist
by a scalar curvature `i θ / 2` and for the twist by the dual spinors, whose curvature is minus the
transpose of that of the spinors; eight times the first plus the second is `4 θ ∧ θ`.
-/

open Finset Matrix HeatParametrix
open scoped Kronecker ComplexConjugate

noncomputable section

namespace CliffordFour

/-- The indices of the spinors `S⁺ ⊕ S⁻`. -/
abbrev Spinor : Type := Fin 2 ⊕ Fin 2

/-- Clifford multiplication by an oriented orthonormal frame, from `S⁺` to `S⁻`. -/
structure IsSpinFrame (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- Each matrix is unitary. -/
  conjTranspose_mul_self : ∀ a, (c a)ᴴ * c a = 1
  /-- Two different matrices are orthogonal. -/
  conjTranspose_mul : ∀ {a b}, a ≠ b → (c a)ᴴ * c b = -((c b)ᴴ * c a)
  /-- The volume element is `-1` on `S⁺`. -/
  orientation : (c 0)ᴴ * c 1 * (c 2)ᴴ * c 3 = -1

/-- The Clifford matrix on `S⁺ ⊕ S⁻`. -/
def spinGamma (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) : Matrix Spinor Spinor ℂ :=
  fromBlocks 0 (-(c a)ᴴ) (c a) 0

/-- The grading of `S⁺ ⊕ S⁻`. -/
def grading : Matrix Spinor Spinor ℂ := fromBlocks 1 0 0 (-1)

namespace IsSpinFrame

variable {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hc : IsSpinFrame c)
include hc

/-- Each matrix times its adjoint is one. -/
theorem mul_conjTranspose_self (a : Fin 4) : c a * (c a)ᴴ = 1 :=
  mul_eq_one_comm.1 (hc.conjTranspose_mul_self a)

/-- Orthogonality with the adjoint on the right. -/
theorem mul_conjTranspose {a b : Fin 4} (h : a ≠ b) : c a * (c b)ᴴ = -(c b * (c a)ᴴ) := by
  have e : c a * ((c a)ᴴ * c b) * (c a)ᴴ = c a * (-((c b)ᴴ * c a)) * (c a)ᴴ := by
    rw [hc.conjTranspose_mul h]
  rw [← Matrix.mul_assoc (c a), hc.mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc (c a), Matrix.mul_assoc ((c b)ᴴ),
    hc.mul_conjTranspose_self, Matrix.mul_one] at e
  rw [e, neg_neg]

/-- The Clifford matrices form a Clifford family. -/
theorem isCliffordFamily : IsCliffordFamily (spinGamma c) where
  sq a := by
    rw [spinGamma, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp [hc.conjTranspose_mul_self, hc.mul_conjTranspose_self]
  anticomm {a b} h := by
    simp [spinGamma, fromBlocks_multiply, fromBlocks_neg, hc.conjTranspose_mul h,
      hc.mul_conjTranspose h]

/-- The volume element is minus the grading. -/
theorem volume_eq : volume (spinGamma c) = -grading := by
  have hU : (c 0)ᴴ * (c 1 * ((c 2)ᴴ * c 3)) = -1 := by
    simpa only [Matrix.mul_assoc] using hc.orientation
  have e := hc.isCliffordFamily.mul_word 0 [0, 1, 2, 3]
  rw [show [(0 : Fin 4), 1, 2, 3].countP (fun a => a != 0) = 3 from rfl] at e
  have e' : spinGamma c 0 * volume (spinGamma c) = -(volume (spinGamma c) * spinGamma c 0) := by
    rw [show volume (spinGamma c) = word (spinGamma c) [0, 1, 2, 3] by simp [volume, word], e]
    simp [pow_succ]
  obtain ⟨D, hD⟩ : ∃ D, volume (spinGamma c) = fromBlocks (-1) 0 0 D :=
    ⟨c 0 * ((c 1)ᴴ * (c 2 * (c 3)ᴴ)), by
      simp [volume, spinGamma, fromBlocks_multiply, hU]⟩
  rw [hD] at e' ⊢
  simp only [spinGamma, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj] at e'
  have h21 := e'.2.2.1
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero,
    zero_add, neg_inj] at h21
  have hD1 : D = 1 := by
    rw [← Matrix.mul_one D, ← hc.mul_conjTranspose_self 0, ← Matrix.mul_assoc, ← h21]
  simp [grading, hD1, fromBlocks_neg]

end IsSpinFrame

/-- The grading anticommutes with the Clifford matrices. -/
theorem grading_mul_spinGamma (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    grading * spinGamma c a = -(spinGamma c a * grading) := by
  simp [grading, spinGamma, fromBlocks_multiply, fromBlocks_neg]

/-- The grading has square one. -/
theorem grading_mul_grading : grading * grading = 1 := by
  simp [grading, fromBlocks_multiply, fromBlocks_one]

/-- The Clifford matrices are skew-Hermitian. -/
theorem star_spinGamma (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    star (spinGamma c a) = -spinGamma c a := by
  simp [spinGamma, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_neg]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Clifford matrices on spinors twisted by `ℂ^m`. -/
def twistGamma (m : Type*) [DecidableEq m] (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    Matrix (Spinor × m) (Spinor × m) ℂ :=
  spinGamma c a ⊗ₖ 1

omit [Fintype m] in
/-- The twisted Clifford matrices are skew-Hermitian. -/
theorem star_twistGamma (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    star (twistGamma m c a) = -twistGamma m c a := by
  rw [star_eq_conjTranspose, twistGamma, conjTranspose_kronecker, conjTranspose_one,
    ← star_eq_conjTranspose, star_spinGamma, ← neg_one_smul ℂ (spinGamma c a), smul_kronecker,
    neg_one_smul]

/-- The supertrace on twisted spinors. -/
def twistSupertrace (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix (Spinor × m) (Spinor × m) ℂ →ₗ[ℝ] ℂ :=
  (traceLinearMap (Spinor × m) ℝ ℂ).comp (LinearMap.mulLeft ℝ (grading ⊗ₖ 1))

/-- The value of the supertrace. -/
theorem twistSupertrace_apply (X : Matrix (Spinor × m) (Spinor × m) ℂ) :
    twistSupertrace m X = Matrix.trace ((grading ⊗ₖ (1 : Matrix m m ℂ)) * X) := rfl

/-- The twisted supertrace changes sign when a generator is moved cyclically. -/
theorem isSupertrace_twist (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSupertrace (twistGamma m c) (twistSupertrace m) := fun a x => by
  rw [twistSupertrace_apply, twistSupertrace_apply, ← Matrix.mul_assoc, twistGamma,
    ← mul_kronecker_mul, grading_mul_spinGamma, ← Matrix.mul_assoc,
    trace_mul_comm (grading ⊗ₖ (1 : Matrix m m ℂ) * x), ← Matrix.mul_assoc,
    ← mul_kronecker_mul, ← neg_one_smul ℂ (spinGamma c a * grading), smul_kronecker,
    Matrix.smul_mul, trace_smul, neg_one_smul]

/-- A matrix acting on the twist alone is a coefficient. -/
theorem one_kronecker_mem_coefficients (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (N : Matrix m m ℂ) : (1 : Matrix Spinor Spinor ℂ) ⊗ₖ N ∈ coefficients (twistGamma m c) :=
  mem_coefficients.2 fun a => by
    simp [twistGamma, ← mul_kronecker_mul]

variable {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hc : IsSpinFrame c)
include hc

/-- The twisted Clifford matrices form a Clifford family. -/
theorem IsSpinFrame.isCliffordFamily_twist : IsCliffordFamily (twistGamma m c) where
  sq a := by
    rw [twistGamma, ← mul_kronecker_mul, hc.isCliffordFamily.sq, Matrix.one_mul,
      ← neg_one_smul ℂ (1 : Matrix Spinor Spinor ℂ), smul_kronecker, one_kronecker_one,
      neg_one_smul]
  anticomm {a b} h := by
    rw [twistGamma, twistGamma, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hc.isCliffordFamily.anticomm h, ← neg_one_smul ℂ (spinGamma c b * spinGamma c a),
      smul_kronecker, neg_one_smul]

/-- **The supertrace of the volume element times a twist.** -/
theorem IsSpinFrame.supertrace_volume_mul (N : Matrix m m ℂ) :
    twistSupertrace m (volume (twistGamma m c) * ((1 : Matrix Spinor Spinor ℂ) ⊗ₖ N))
      = -4 * Matrix.trace N := by
  have e : volume (twistGamma m c) = volume (spinGamma c) ⊗ₖ (1 : Matrix m m ℂ) := by
    simp [volume, twistGamma, ← mul_kronecker_mul]
  rw [twistSupertrace_apply, e, ← mul_kronecker_mul, Matrix.mul_one, ← mul_kronecker_mul,
    Matrix.one_mul, trace_kronecker, hc.volume_eq, Matrix.mul_neg, grading_mul_grading]
  simp [Spinor]

/-- The supertrace of the volume element alone. -/
theorem IsSpinFrame.supertrace_volume :
    twistSupertrace m (volume (twistGamma m c)) = -4 * (Fintype.card m : ℂ) := by
  simpa using hc.supertrace_volume_mul (1 : Matrix m m ℂ)

omit hc in
/-- The wedge of two-forms with values in the twist. -/
theorem wedge_one_kronecker (N N' : Fin 4 → Fin 4 → Matrix m m ℂ) :
    wedge (fun a b => (1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b)
        (fun a b => (1 : Matrix Spinor Spinor ℂ) ⊗ₖ N' a b)
      = (1 : Matrix Spinor Spinor ℂ) ⊗ₖ wedge N N' := by
  have hs : ∀ P Q : Matrix m m ℂ,
      (1 : Matrix Spinor Spinor ℂ) ⊗ₖ (P - Q) = (1 : Matrix Spinor Spinor ℂ) ⊗ₖ P - 1 ⊗ₖ Q :=
    fun P Q => by
      rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel]
  simp only [wedge, ← mul_kronecker_mul, Matrix.one_mul, kronecker_add, hs]

/-- **The supertrace of the fourth polynomial for a twist with curvature `N`.** -/
theorem IsSpinFrame.supertrace_coef_four {N : Fin 4 → Fin 4 → Matrix m m ℂ}
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {J : Jet (Matrix (Spinor × m) (Spinor × m) ℂ) 4}
    (hJ : J.HasSymbols (filtration (twistGamma m c))
      (twoForm (twistGamma m c) fun a b => (1 : Matrix Spinor Spinor ℂ) ⊗ₖ N a b)
      (spinCurvature (twistGamma m c) R) (quadSymbol (spinCurvature (twistGamma m c) R))) :
    twistSupertrace m (evalAt 0 (J.coef 4))
      = -2 * Matrix.trace (wedge N N) - (curvatureWedge R / 12 : ℝ) * Fintype.card m := by
  rw [CliffordFour.supertrace_coef_four hc.isCliffordFamily_twist (isSupertrace_twist c)
      (fun a b => one_kronecker_mem_coefficients c (N a b)) hJ,
    wedge_one_kronecker, hc.supertrace_volume_mul, hc.supertrace_volume, Complex.real_smul,
    Complex.real_smul]
  push_cast
  ring

/-- **The density of the spinors twisted by a scalar curvature `i θ / 2`.** -/
theorem IsSpinFrame.supertrace_coef_four_scalar {θ : Fin 4 → Fin 4 → ℝ}
    {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {J : Jet (Matrix (Spinor × m) (Spinor × m) ℂ) 4}
    (hJ : J.HasSymbols (filtration (twistGamma m c))
      (twoForm (twistGamma m c) fun a b => (1 : Matrix Spinor Spinor ℂ) ⊗ₖ
        ((Complex.I * θ a b / 2) • (1 : Matrix m m ℂ)))
      (spinCurvature (twistGamma m c) R) (quadSymbol (spinCurvature (twistGamma m c) R))) :
    twistSupertrace m (evalAt 0 (J.coef 4))
      = ((wedge θ θ / 2 - curvatureWedge R / 12 : ℝ) : ℂ) * Fintype.card m := by
  rw [hc.supertrace_coef_four hJ]
  simp only [wedge, smul_mul_smul_comm, Matrix.one_mul, ← sub_smul, ← add_smul, trace_smul,
    trace_one, smul_eq_mul]
  push_cast
  linear_combination (-(1 / 2 : ℂ)) * (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2
    + θ 1 2 * θ 0 3 - θ 1 3 * θ 0 2 + θ 2 3 * θ 0 1) * Fintype.card m * Complex.I_sq

omit hc

/-- The pairing of two two-forms. -/
def twoFormInner (F G : Fin 4 → Fin 4 → ℝ) : ℝ :=
  F 0 1 * G 0 1 + F 0 2 * G 0 2 + F 0 3 * G 0 3 + F 1 2 * G 1 2 + F 1 3 * G 1 3 + F 2 3 * G 2 3

include hc

/-- A pair of pairs with a letter occurring once has trace zero. -/
theorem IsSpinFrame.trace_pair_mul_pair {a b c' d : Fin 4}
    (h : ∃ e, [a, b, c', d].countP (fun k => k != e) % 2 = 1) :
    Matrix.trace (spinGamma c a * spinGamma c b * (spinGamma c c' * spinGamma c d)) = 0 := by
  obtain ⟨e, he⟩ := h
  have hγ := hc.isCliffordFamily
  have hw := hγ.mul_word e [a, b, c', d]
  rw [(Nat.odd_iff.2 he).neg_one_pow] at hw
  have h2 : Matrix.trace (spinGamma c e * (spinGamma c e * word (spinGamma c) [a, b, c', d]))
      = Matrix.trace (spinGamma c e * word (spinGamma c) [a, b, c', d] * spinGamma c e) :=
    trace_mul_comm _ _
  rw [← Matrix.mul_assoc, hγ.sq, Matrix.neg_mul, Matrix.one_mul, hw, Matrix.neg_mul,
    Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc (word (spinGamma c) [a, b, c', d]),
    hγ.sq, Matrix.mul_neg, Matrix.mul_one, neg_neg, trace_neg] at h2
  simpa [word, Matrix.mul_assoc] using neg_eq_iff_add_eq_zero.1 h2

/-- The trace of a product of two real Clifford two-forms. -/
theorem IsSpinFrame.trace_twoForm_mul (F G : Fin 4 → Fin 4 → ℝ) :
    Matrix.trace (twoForm (spinGamma c) (fun a b => algebraMap ℝ _ (F a b))
        * twoForm (spinGamma c) (fun a b => algebraMap ℝ _ (G a b)))
      = ((-4 * twoFormInner F G : ℝ) : ℂ) := by
  have hγ := hc.isCliffordFamily
  have hd : ∀ {a b : Fin 4}, a ≠ b →
      spinGamma c a * spinGamma c b * (spinGamma c a * spinGamma c b) = -1 := by
    intro a b h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (spinGamma c a), hγ.anticomm h.symm,
      Matrix.mul_neg, ← Matrix.mul_assoc, hγ.sq]
    simp [hγ.sq]
  simp only [twoForm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, add_mul, mul_add,
    smul_mul_assoc, trace_add, trace_smul]
  simp (discharger := decide) only [hc.trace_pair_mul_pair, hd, trace_neg, trace_one]
  simp only [smul_zero, add_zero, zero_add, twoFormInner, Complex.real_smul]
  simp [Spinor]
  ring

/-- The trace of the wedge square of the curvature of the dual spinors.  `R` is assumed to have
the pair symmetry of a Riemann tensor. -/
theorem IsSpinFrame.trace_wedge_dual {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j a b, R j i a b = -R i j a b) (hpair : ∀ i j a b, R i j a b = R a b i j) :
    Matrix.trace (wedge (fun a b => -(spinCurvature (spinGamma c) R a b)ᵀ)
      (fun a b => -(spinCurvature (spinGamma c) R a b)ᵀ))
      = ((-(curvatureWedge R / 2) : ℝ) : ℂ) := by
  have ht : ∀ a b a' b', Matrix.trace ((-(spinCurvature (spinGamma c) R a b)ᵀ) *
      (-(spinCurvature (spinGamma c) R a' b')ᵀ)) = ((-twoFormInner (R a b) (R a' b') : ℝ) : ℂ) := by
    intro a b a' b'
    rw [neg_mul_neg, ← Matrix.transpose_mul, trace_transpose, trace_mul_comm, spinCurvature,
      spinCurvature, smul_mul_smul_comm, trace_smul, hc.trace_twoForm_mul, Complex.real_smul]
    push_cast
    ring
  have hd : ∀ i a b, R i i a b = 0 := fun i a b => by linarith [hR i i a b]
  simp only [wedge, trace_add, trace_sub, ht, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  congr 1
  simp only [twoFormInner, curvatureWedge, Fin.sum_univ_four, wedge, hd, hR 0 1, hR 0 2, hR 0 3,
    hR 1 2, hR 1 3, hR 2 3,
    hpair 0 2 0 1, hpair 0 3 0 1, hpair 1 2 0 1, hpair 1 3 0 1, hpair 2 3 0 1, hpair 0 3 0 2,
    hpair 1 2 0 2, hpair 1 3 0 2, hpair 2 3 0 2, hpair 1 2 0 3, hpair 1 3 0 3, hpair 2 3 0 3,
    hpair 1 3 1 2, hpair 2 3 1 2, hpair 2 3 1 3]
  ring

/-- **The density of the spinors twisted by the dual spinors.**  `R` is assumed to have the pair
symmetry of a Riemann tensor. -/
theorem IsSpinFrame.supertrace_coef_four_dual {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ i j a b, R j i a b = -R i j a b) (hpair : ∀ i j a b, R i j a b = R a b i j)
    {J : Jet (Matrix (Spinor × Spinor) (Spinor × Spinor) ℂ) 4}
    (hJ : J.HasSymbols (filtration (twistGamma Spinor c))
      (twoForm (twistGamma Spinor c) fun a b => (1 : Matrix Spinor Spinor ℂ) ⊗ₖ
        (-(spinCurvature (spinGamma c) R a b)ᵀ))
      (spinCurvature (twistGamma Spinor c) R)
      (quadSymbol (spinCurvature (twistGamma Spinor c) R))) :
    twistSupertrace Spinor (evalAt 0 (J.coef 4)) = ((2 / 3 * curvatureWedge R : ℝ) : ℂ) := by
  rw [hc.supertrace_coef_four hJ]
  rw [hc.trace_wedge_dual hR hpair, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

omit hc

/-- A real linear Clifford map and an oriented orthonormal family of vectors give a spin frame. -/
theorem IsSpinFrame.of_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (q : V → V → ℝ)
    (hq : ∀ v w, q (v + w) (v + w) = q v v + q v w + q w v + q w w)
    (hL : ∀ v, (L v)ᴴ * L v = (q v v : ℂ) • 1) {b : Fin 4 → V}
    (hb : ∀ k l, q (b k) (b l) = if k = l then 1 else 0)
    (ho : (L (b 0))ᴴ * L (b 1) * (L (b 2))ᴴ * L (b 3) = -1) :
    IsSpinFrame fun a => L (b a) where
  conjTranspose_mul_self a := by simp [hL, hb]
  conjTranspose_mul {a a'} h := by
    have e := hL (b a + b a')
    simp only [map_add, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hL, hq, hb, h, h.symm,
      if_true, if_false, Complex.ofReal_add, add_smul] at e
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul] at e
    rw [eq_neg_iff_add_eq_zero]
    linear_combination (norm := module) e
  orientation := ho

end CliffordFour
