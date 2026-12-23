/-
Tests for the anti-self-duality equations over a cobordism and their linearised operator.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the linearised operator over a cobordism

* Product metrics: the Gram matrix of `dt² + g` has the block form, the determinant and the
  inverse that it should; the symbol of the operator on `dt` is then the identity, and the
  Hodge star of `ℝ × S³` on `dt ∧ E + β` is the Hodge star of the sphere on `β`; the Hodge star
  of a metric that is not a product.
* The operator: for a product metric and a connection without `dt` component, the linearised
  operator is `d/dt + K_{B(t)}` with the extended Hessian `K_B` of the sphere, plus the
  derivative of the perturbation, and the curvature equation is that of the gradient flow.
* The ends: the cut-off is `0` on `[0, 1/2]` and `1` on `[1, ∞)`, the bump is positive exactly
  on `(1/4, 3/4)`; the perturbation term is that of an end far on the end, zero between the
  ends, and the secondary perturbation acts in the collar; the joining connection is the model
  connection plus the difference at the end.
* Orientations of linear maps: on a complex line that is the kernel the complex orientation is
  that of `(1, i)` and not that of `(i, 1)`; on the real line, the family `(2t - 1)·` of maps,
  which crosses zero once, carries the canonical orientation to minus the canonical one.
-/

noncomputable section

namespace SingularInstanton

namespace CobordismOperatorSanity

open scoped Quaternion RealInnerProductSpace ContDiff
open Matrix

/-! ### Product metrics -/

/-- The Gram matrix of the product metric `dt² + g`: `1` in the corner, zeros in the rest of the
first row and column, and the Gram matrix of `g` in the other block. -/
theorem productGram_apply (G : Matrix (Fin 3) (Fin 3) ℝ) :
    productGram G 0 0 = 1 ∧ (∀ l : Fin 3, productGram G 0 l.succ = 0) ∧
      (∀ k : Fin 3, productGram G k.succ 0 = 0) ∧
      ∀ k l : Fin 3, productGram G k.succ l.succ = G k l :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The product of the line with the round sphere has the identity as its Gram matrix. -/
theorem productGram_one : productGram 1 = 1 := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The Gram matrix of a product metric is symmetric when that of the factor is. -/
theorem productGram_isSymm {G : Matrix (Fin 3) (Fin 3) ℝ} (h : G.IsSymm) :
    (productGram G).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  · rfl
  · rfl
  · rfl
  · exact h.apply k l

/-- The Gram matrices of product metrics multiply blockwise. -/
theorem productGram_mul (G G' : Matrix (Fin 3) (Fin 3) ℝ) :
    productGram G * productGram G' = productGram (G * G') := by
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The inverse of the Gram matrix of a product metric is the product of `1` with the inverse
of the Gram matrix of the factor. -/
theorem inv_productGram {G : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit G.det) :
    (productGram G)⁻¹ = productGram G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [productGram_mul, Matrix.mul_nonsing_inv G h, productGram_one]

/-- The determinant of the Gram matrix of a product metric is that of the factor. -/
theorem det_productGram (G : Matrix (Fin 3) (Fin 3) ℝ) : (productGram G).det = G.det := by
  have h2 : (productGram G).submatrix Fin.succ Fin.succ = G := by
    ext k l
    rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, h2]
  simp [productGram]

/-! ### The symbol and the Hodge star -/

/-- For a product metric the symbol of the operator on `dt` is the identity: the operator is
`d/dt` plus an operator on the slices. -/
theorem symbolMatrix_productGram {G : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit G.det) :
    symbolMatrix (productGram G) = 1 := by
  ext μ ν
  rw [symbolMatrix, inv_productGram h]
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
    simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- For the product of the line with the round sphere the electric part of the Hodge star of a
2-form `dt ∧ E + β` is its magnetic part `β`. -/
theorem starElectric_one (E β : Fin 3 → ℍ[ℝ]) (k : Fin 3) : starElectric 1 E β k = β k := by
  rw [starElectric, Matrix.det_one, Real.sqrt_one, one_smul, inv_one]
  fin_cases k <;> simp [Fin.sum_univ_succ, Matrix.one_apply]

/-- For the product of the line with the round sphere, twice the self-dual part of
`dt ∧ E + β` has the electric part `E + β`: the 2-form is anti-self-dual exactly when
`E = -β`. -/
theorem selfDualPart_one (E β : ℝ → Form) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ]) :
    selfDualPart (fun _ _ => 1) E β t k x = E t k x + β t k x := by
  rw [selfDualPart, starElectric_one]

/-- A minor of a `3 × 3` matrix on cyclically consecutive rows and columns is an entry of the
adjugate. -/
theorem minor_eq_adjugate (M : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    M (k + 1) (l + 1) * M (k + 2) (l + 2) - M (k + 1) (l + 2) * M (k + 2) (l + 1) =
      M.adjugate l k := by
  rw [Matrix.adjugate_fin_three]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- The adjugate of the inverse of an invertible `3 × 3` matrix is the matrix divided by its
determinant. -/
theorem adjugate_inv {G : Matrix (Fin 3) (Fin 3) ℝ} (hu : IsUnit G.det) :
    G⁻¹.adjugate = (G.det)⁻¹ • G := by
  have h1 : G⁻¹ * G⁻¹.adjugate = (G.det)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.mul_adjugate, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  calc G⁻¹.adjugate = G * (G⁻¹ * G⁻¹.adjugate) := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hu, Matrix.one_mul]
    _ = (G.det)⁻¹ • G := by rw [h1, Matrix.mul_smul, Matrix.mul_one]

/-- For a product metric `dt² + g` the electric part of the Hodge star of `dt ∧ E + β` is the
Hodge star `* β` of the factor: the 1-form with components `(det G)^(-1/2) ∑_d G_{dk} β_d`. -/
theorem starElectric_productGram {G : Matrix (Fin 3) (Fin 3) ℝ} (h : 0 < G.det)
    (E β : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    starElectric (productGram G) E β k = (Real.sqrt G.det)⁻¹ • ∑ d, G d k • β d := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr h.ne'
  have hadj : ∀ l, G⁻¹ (k + 1) (l + 1) * G⁻¹ (k + 2) (l + 2) -
      G⁻¹ (k + 1) (l + 2) * G⁻¹ (k + 2) (l + 1) = (G.det)⁻¹ * G l k := fun l => by
    rw [minor_eq_adjugate, adjugate_inv hu, Matrix.smul_apply, smul_eq_mul]
  rw [starElectric, det_productGram, inv_productGram hu]
  have hterm : ∀ l : Fin 3,
      ((productGram G⁻¹ (k + 1).succ 0 * productGram G⁻¹ (k + 2).succ l.succ -
          productGram G⁻¹ (k + 1).succ l.succ * productGram G⁻¹ (k + 2).succ 0) • E l +
        (productGram G⁻¹ (k + 1).succ (l + 1).succ * productGram G⁻¹ (k + 2).succ (l + 2).succ -
          productGram G⁻¹ (k + 1).succ (l + 2).succ * productGram G⁻¹ (k + 2).succ (l + 1).succ) •
          β l) = (G.det)⁻¹ • G l k • β l := fun l => by
    rw [smul_smul, ← hadj l]
    simp [productGram]
  rw [Finset.sum_congr rfl fun l _ => hterm l, ← Finset.smul_sum, smul_smul]
  congr 1
  have h1 : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h2 : Real.sqrt G.det * Real.sqrt G.det = G.det := Real.mul_self_sqrt h.le
  field_simp
  nlinarith

/-- For a product metric `dt² + g` with `g` symmetric, the electric part of the Hodge star of
`dt ∧ E + β` at a point is the Hodge star of `β` for `g`, as it is used on the sphere. -/
theorem starElectric_productGram_eq_starTwo {g : Gram} (x : ℍ[ℝ]) (hs : (g x).IsSymm)
    (h : 0 < (g x).det) (E : Fin 3 → ℍ[ℝ]) (β : Form) (k : Fin 3) :
    starElectric (productGram (g x)) E (fun l => β l x) k = starTwo g β k x := by
  rw [starElectric_productGram h, starTwo]
  simp_rw [hs.apply]

/-- For a product metric `dt² + g` and a connection `B(t)` without `dt` component the curvature
equation reads `∂B/∂t + * F_B + (perturbation) = 0`: twice the self-dual part of the curvature
has the electric part `∂B/∂t + * F_B`, with the Hodge star of the sphere.  This is the equation
of the gradient flow. -/
theorem selfDualPart_curvature_product {g : Gram} (hs : ∀ x, (g x).IsSymm)
    (h : ∀ x, 0 < (g x).det) (B : ℝ → Form) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ]) :
    selfDualPart (fun _ x => productGram (g x)) (curvatureElectric fun s => (0, B s))
        (fun s => curvatureForm (B s)) t k x =
      deriv (fun s => B s k x) t + starTwo g (curvatureForm (B t)) k x := by
  rw [selfDualPart, starElectric_productGram_eq_starTwo x (hs x) (h x)]
  simp [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def]

/-! ### A metric that is not a product -/

/-- The Gram matrix of the metric `dt² + ∑ₖ (θₖ + aₖ dt)²` for the dual coframe `θ` of the frame of
the sphere. -/
def shearGram (a : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2), a 0, a 1, a 2; a 0, 1, 0, 0; a 1, 0, 1, 0; a 2, 0, 0, 1]

/-- The inverse of the Gram matrix of the sheared metric. -/
theorem inv_shearGram (a : Fin 3 → ℝ) : (shearGram a)⁻¹ =
    !![1, -a 0, -a 1, -a 2; -a 0, 1 + a 0 * a 0, a 0 * a 1, a 0 * a 2;
      -a 1, a 1 * a 0, 1 + a 1 * a 1, a 1 * a 2; -a 2, a 2 * a 0, a 2 * a 1, 1 + a 2 * a 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearGram, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The sheared metric has volume density `1`. -/
theorem det_shearGram (a : Fin 3 → ℝ) : (shearGram a).det = 1 := by
  simp [shearGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The Hodge star of the sheared metric, computed in the orthonormal coframe
`(dt, θₖ + aₖ dt)`: the electric part of `* (dt ∧ E + β)` is
`E × a + (1 + |a|²) β - (a · β) a`. -/
theorem starElectric_shearGram (a : Fin 3 → ℝ) (E β : Fin 3 → ℍ[ℝ]) (k : Fin 3) :
    starElectric (shearGram a) E β k = a (k + 2) • E (k + 1) - a (k + 1) • E (k + 2) +
      (1 + (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) • β k -
        a k • (a 0 • β 0 + a 1 • β 1 + a 2 • β 2) := by
  rw [starElectric, det_shearGram, Real.sqrt_one, one_smul, inv_shearGram]
  fin_cases k <;> simp [Fin.sum_univ_succ] <;> module

/-- The symbol of the operator on `dt` gives the coefficients of the time derivative: on the
electric part it is `b ↦ (dt ∧ b + * (dt ∧ b))(∂/∂t, ·)`, and on the function it is the component
along `∂/∂t` of the dual vector. -/
theorem applyMatrix_symbolMatrix (G : Gram4) (t : ℝ) (u : Pair) (k : Fin 3) (x : ℍ[ℝ])
    (h : 0 < (G t x).det) :
    (applyMatrix (fun y => symbolMatrix (G t y)) u).2 k x =
        selfDualPart G (fun _ => u.2) (fun _ => 0) t k x ∧
      (applyMatrix (fun y => symbolMatrix (G t y)) u).1 x =
        (Real.sqrt (G t x).det)⁻¹ • raise G (fun _ => u) 0 t x := by
  refine ⟨?_, ?_⟩
  · fin_cases k <;>
      simp [applyMatrix, symbolMatrix, selfDualPart, starElectric, Fin.sum_univ_three, smul_add,
        smul_smul, add_smul, add_assoc] <;>
      module
  · rw [raise, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
    simp [applyMatrix, symbolMatrix]

/-! ### The linearised operator for a product metric -/

/-- For a product metric `dt² + g` and a connection `B(t)` without `dt` component, the
linearised operator over the cobordism is `d/dt + K_{B(t)}` plus the derivative of the
perturbation term, where `K_B` is the extended Hessian of `B` on the sphere. -/
theorem cobordismOperator_product (V : Set ℍ[ℝ]) {g : Gram} (hs : ∀ x, (g x).IsSymm)
    (h : ∀ x, 0 < (g x).det) (P : ℝ → Form → Form) (B : ℝ → Form) (u : PairPath) (t : ℝ) :
    cobordismOperator (fun _ => V) (fun _ x => productGram (g x)) P (fun s => (0, B s)) u t =
      restrict V (timeDeriv u t + extendedHessian g (B t) (u t) +
        (0, fun k x => deriv (fun s : ℝ => P t (B t + s • (u t).2) k x) 0)) := by
  have hu : ∀ x, IsUnit (g x).det := fun x => isUnit_iff_ne_zero.mpr (h x).ne'
  have hz : ∀ y : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), y⁆ = 0 := fun y => by simp [Ring.lie_def]
  have h0 : ∀ s x, raise (fun _ x => productGram (g x)) u 0 s x =
      Real.sqrt (g x).det • (u s).1 x := fun s x => by
    rw [raise, det_productGram, inv_productGram (hu x)]
    simp [productGram]
  have hk : ∀ k : Fin 3, raise (fun _ x => productGram (g x)) u k.succ t =
      starOne g (u t).2 k := fun k => by
    funext x
    rw [raise, det_productGram, inv_productGram (hu x), starOne]
    simp [productGram]
  rw [cobordismOperator]
  congr 1
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_)
  · have hd : deriv (fun s => raise (fun _ x => productGram (g x)) u 0 s x) t =
        Real.sqrt (g x).det • deriv (fun s => (u s).1 x) t := by
      simp_rw [h0]
      exact deriv_fun_const_smul_field _ _
    have h1 : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.mpr (h x)).ne'
    have h2 : (Real.sqrt (g x).det)⁻¹ • Real.sqrt (g x).det • deriv (fun s => (u s).1 x) t =
        deriv (fun s => (u s).1 x) t := by
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
    simp only [divergence, hd, hk, det_productGram, Prod.fst_add, Pi.add_apply,
      timeDeriv, extendedHessian, covDiv, Pi.zero_apply, hz, add_zero, smul_add, h2]
  · simp only [selfDualPart, Prod.snd_add, Pi.add_apply, timeDeriv, extendedHessian]
    rw [starElectric_productGram_eq_starTwo x (hs x) (h x)]
    simp only [electric, Pi.zero_apply, hz, add_zero]
    abel

/-- Without perturbation, for a product metric and a connection without `dt` component, the
linearised operator over the cobordism is `d/dt + K_{B(t)}` for the extended Hessian `K_B` of
the Chern-Simons functional. -/
theorem cobordismOperator_product_zero (V : Set ℍ[ℝ]) {g : Gram} (hs : ∀ x, (g x).IsSymm)
    (h : ∀ x, 0 < (g x).det) (B : ℝ → Form) (u : PairPath) (t : ℝ) :
    cobordismOperator (fun _ => V) (fun _ x => productGram (g x)) (fun _ _ => 0)
        (fun s => (0, B s)) u t =
      restrict V (timeDeriv u t + extendedHessian g (B t) (u t)) := by
  rw [cobordismOperator_product V hs h]
  congr 1
  refine Prod.ext (by simp) (funext fun k => funext fun x => ?_)
  simp

/-! ### Supports, norms and decay -/

/-- For the round product metric the norm of the 1-form `γ dt` and that of the pair `(γ, 0)` of a
function and a self-dual 2-form are the norm of `γ`. -/
theorem norms_one (γ : ℍ[ℝ]) (t : ℝ) (x : ℍ[ℝ]) :
    formNorm (fun _ _ => 1) (fun _ => (fun _ => γ, 0)) t x = ‖γ‖ ∧
      selfDualNorm (fun _ _ => 1) (fun _ => (fun _ => γ, 0)) t x = ‖γ‖ := by
  simp [formNorm, selfDualNorm]

/-- A section whose norm vanishes on the complement of the singular set decays. -/
theorem isDecaying_of_eq_zero (W : ℝ → Set ℍ[ℝ]) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (u : PairPath)
    (h : ∀ t, ∀ x ∈ W t, N u t x = 0) : IsDecaying W N u :=
  ⟨1, one_pos, 0, fun t x hx => by simp [h t x hx]⟩

/-- A section whose norm is constant and positive does not decay. -/
theorem not_isDecaying_const (u : PairPath) :
    ¬IsDecaying (fun _ => Set.univ) (fun _ _ _ => 1) u := by
  rintro ⟨δ, hδ, C, hC⟩
  have h := hC ((|C| + 1) / δ) 0 trivial
  have ht : δ * |(|C| + 1) / δ| = |C| + 1 := by
    rw [abs_div, abs_of_pos hδ, abs_of_pos (by positivity : 0 < |C| + 1)]
    field_simp
  rw [neg_mul, ht, Real.exp_neg] at h
  have h1 := Real.add_one_le_exp (|C| + 1)
  have h2 : C * (Real.exp (|C| + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [le_abs_self C]
  linarith

/-! ### The cut-off functions and the perturbation of the ends -/

/-- The cut-off function of an end vanishes on `[0, 1/2]`. -/
theorem endCutoff_of_le {s : ℝ} (h : s ≤ 1 / 2) : endCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off function of an end is `1` on `[1, ∞)`. -/
theorem endCutoff_of_ge {s : ℝ} (h : 1 ≤ s) : endCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The bump function of the collar vanishes on `(-∞, 1/4]`. -/
theorem endBump_of_le {s : ℝ} (h : s ≤ 1 / 4) : endBump s = 0 := by
  rw [endBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The bump function of the collar vanishes on `[3/4, ∞)`. -/
theorem endBump_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : endBump s = 0 := by
  rw [endBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * s) (by linarith), mul_zero]

/-- The bump function of the collar is positive on `(1/4, 3/4)`. -/
theorem endBump_pos {s : ℝ} (h : 1 / 4 < s) (h' : s < 3 / 4) : 0 < endBump s :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

variable (V₁ V₀ : Set ℍ[ℝ]) (G₁ G₀ : Gram) (f₁ f₁' f₀ f₀' : Form → ℝ)

/-- Far on the incoming end the perturbation term is the gradient `* ν_B(f₁)` of the
perturbation of the first link: the secondary perturbation does not enter. -/
theorem endPerturbation_of_le_neg_one {t : ℝ} (h : t ≤ -1) (B : Form) :
    endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' t B = starTwo G₁ (variation V₁ f₁ B) := by
  rw [endPerturbation, if_pos (by linarith), endCutoff_of_ge (by linarith),
    endBump_of_ge (by linarith), one_smul, zero_smul, add_zero]

/-- Far on the outgoing end the perturbation term is the gradient `* ν_B(f₀)` of the
perturbation of the second link. -/
theorem endPerturbation_of_two_le {t : ℝ} (h : 2 ≤ t) (B : Form) :
    endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' t B = starTwo G₀ (variation V₀ f₀ B) := by
  rw [endPerturbation, if_neg (by linarith), if_pos (by linarith), endCutoff_of_ge (by linarith),
    endBump_of_ge (by linarith), one_smul, zero_smul, add_zero]

/-- Between the two ends there is no perturbation. -/
theorem endPerturbation_of_mem_Ioo {t : ℝ} (h : 0 < t) (h' : t < 1) (B : Form) :
    endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' t B = 0 := by
  rw [endPerturbation, if_neg (by linarith), if_neg (by linarith)]

/-- The secondary perturbation of the incoming end acts in the middle of the collar, with a
positive weight; there the perturbation of the end is already cut off. -/
theorem endPerturbation_neg_half (B : Form) :
    ∃ c : ℝ, 0 < c ∧ endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' (-1 / 2) B =
      starTwo G₁ (c • variation V₁ f₁' B) := by
  refine ⟨endBump (1 / 2), endBump_pos (by norm_num) (by norm_num), ?_⟩
  rw [endPerturbation, if_pos (by norm_num), show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
    endCutoff_of_le le_rfl, zero_smul, zero_add]

/-! ### The cut-off functions of the transport and the moved borders -/

/-! ### The connection that joins the two ends -/

variable (A₀ : PairPath) (M₁ M₀ β₁ β₀ : Form)

/-- Far on the incoming end the joining connection is the model connection plus `β₁ - M₁`. -/
theorem reference_of_le_neg_one {t : ℝ} (h : t ≤ -1) :
    reference A₀ M₁ M₀ β₁ β₀ t = A₀ t + (0, β₁ - M₁) := by
  rw [reference, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), one_smul, zero_smul, add_zero]

/-- Far on the outgoing end the joining connection is the model connection plus `β₀ - M₀`. -/
theorem reference_of_two_le {t : ℝ} (h : 2 ≤ t) :
    reference A₀ M₁ M₀ β₁ β₀ t = A₀ t + (0, β₀ - M₀) := by
  rw [reference, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_smul, zero_smul, zero_add]

/-- Between the two ends the joining connection is the model connection. -/
theorem reference_of_mem_Icc {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    reference A₀ M₁ M₀ β₁ β₀ t = A₀ t := by
  rw [reference, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_smul, add_zero]
  simp

/-- When the model connection is `M₁` on the incoming end, the joining connection is `β₁` far
on that end. -/
theorem reference_eq_of_le_neg_one {t : ℝ} (h : t ≤ -1) (hA : A₀ t = (0, M₁)) :
    reference A₀ M₁ M₀ β₁ β₀ t = (0, β₁) := by
  rw [reference_of_le_neg_one A₀ M₁ M₀ β₁ β₀ h, hA]
  simp

/-! ### The almost complex structure and the operator at the end of the homotopy -/

/-- The almost complex structure of `ℝ × S³` with `J(∂/∂t) = e₁` and `J(e₂) = e₃`. -/
def standardJ : Gram4 := fun _ _ =>
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The almost complex structure with `J(∂/∂t) = e₁` and `J(e₂) = -e₃`, for the other
orientation. -/
def reversedJ : Gram4 := fun _ _ =>
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The standard structure defines on 1-forms the complex structure of the vector field `e₁`. -/
theorem applyMatrix_standardJ (t : ℝ) (u : Pair) :
    applyMatrix (fun x => -(standardJ t x).transpose) u =
      complexStructure (fun _ => 1) (fun a _ => if a = 0 then 1 else 0) u := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [applyMatrix, standardJ, complexStructure, Fin.sum_univ_three]
  · fin_cases a <;>
      simp [applyMatrix, standardJ, complexStructure, starTwo, Fin.sum_univ_three,
        Matrix.one_apply]

/-- Applying a product of matrix fields is applying the one after the other. -/
theorem applyMatrix_mul (M M' : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (u : Pair) :
    applyMatrix (fun x => M x * M' x) u = applyMatrix M (applyMatrix M' u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [applyMatrix, Matrix.mul_apply, Fin.sum_univ_succ, smul_add, add_smul, smul_smul] <;>
    abel

/-- Applying the opposite of the unit matrix changes the sign. -/
theorem applyMatrix_neg_one (u : Pair) : applyMatrix (fun _ => -1) u = -u := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [applyMatrix, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  · simp [applyMatrix, Matrix.one_apply, Fin.succ_ne_zero]

/-- Applying a matrix field commutes with restriction to a set. -/
theorem applyMatrix_restrict (M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (V : Set ℍ[ℝ]) (u : Pair) :
    applyMatrix M (restrict V u) = restrict V (applyMatrix M u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;> simp [applyMatrix, restrict, hx]

/-- The linearised operator is odd. -/
theorem cobordismOperator_neg (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A u : PairPath) : cobordismOperator W G P A (-u) = -cobordismOperator W G P A u := by
  have hf : ∀ k (g : ℍ[ℝ] → ℍ[ℝ]), frameDeriv k (fun y => -g y) = fun y => -frameDeriv k g y :=
    fun k g => funext fun y => by simp [frameDeriv]
  funext t
  have hr : ∀ μ, raise G (-u) μ = fun s x => -raise G u μ s x := fun μ => funext fun s =>
    funext fun x => by
      simp only [raise, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, smul_neg,
        Finset.sum_neg_distrib]
      module
  have hdiv : divergence G A (-u) t = -divergence G A u t := funext fun x => by
    simp only [divergence, hr, deriv.fun_neg, hf, Ring.lie_def, mul_neg, neg_mul, Pi.neg_apply,
      ← smul_neg]
    congr 1
    simp only [sub_eq_add_neg, neg_add, neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hE : electric A (-u) = fun s k x => -electric A u s k x := funext fun s => funext fun k =>
    funext fun x => by
      have h1 : frameDeriv k (-(u s).1) x = -frameDeriv k (u s).1 x := congrFun (hf k (u s).1) x
      simp only [electric, covDeriv, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, deriv.fun_neg,
        Ring.lie_def, mul_neg, neg_mul, h1]
      abel
  have hC : ∀ s, covCurl (A s).2 (-(u s).2) = fun k x => -covCurl (A s).2 (u s).2 k x := fun s =>
    funext fun k => funext fun x => by
      have h1 : ∀ c d, frameDeriv c (-(u s).2 d) x = -frameDeriv c ((u s).2 d) x := fun c d =>
        congrFun (hf c ((u s).2 d)) x
      simp only [covCurl, Pi.neg_apply, h1, Ring.lie_def, mul_neg, neg_mul, smul_neg]
      abel
  have hS : ∀ k x, selfDualPart G (fun s k x => -electric A u s k x)
      (fun s k x => -covCurl (A s).2 (u s).2 k x) t k x =
        -selfDualPart G (electric A u) (fun s => covCurl (A s).2 (u s).2) t k x := fun k x => by
    simp only [selfDualPart, starElectric, smul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, smul_add]
    abel
  have hP : ∀ k x, deriv (fun s : ℝ => P t ((A t).2 + s • -(u t).2) k x) 0 =
      -deriv (fun s : ℝ => P t ((A t).2 + s • (u t).2) k x) 0 := fun k x => by
    have h := deriv_comp_neg (f := fun s : ℝ => P t ((A t).2 + s • (u t).2) k x) (x := (0 : ℝ))
    simpa [neg_smul, smul_neg] using h
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_)
  · by_cases hx : x ∈ W t <;> simp [cobordismOperator, restrict, hx, hdiv]
  · by_cases hx : x ∈ W t <;>
      simp [cobordismOperator, restrict, hx, hE, hC, hS, ← hP]
    abel

/-- A connection that differs from the flat one only outside the complement of the singular set
is a solution: here the complement is the point `1` at the time `0`, and the connection form
differs from zero at `-1` only. -/
theorem isCobordismInstanton_off_complement :
    IsCobordismInstanton (fun t => if t = 0 then {1} else ∅) (fun _ _ => productGram 1)
      (fun _ _ => 0) 0 0 0 0 0 fun _ => (0, fun _ => Set.indicator {-1} fun _ => imUnit 0) := by
  have hne : (1 : ℍ[ℝ]) ≠ -1 := fun h => by
    have := congrArg QuaternionAlgebra.re h
    simp at this
    linarith
  have href : ∀ t, reference (0 : PairPath) 0 0 0 0 t = 0 := fun t => by simp [reference]
  refine ⟨?_, fun t k x hx => ?_⟩
  · have hz : (fun t => restrict (if t = (0 : ℝ) then {1} else ∅)
        ((0, fun _ => Set.indicator {-1} fun _ => imUnit 0) - reference (0 : PairPath) 0 0 0 0 t)) =
        (0 : PairPath) := funext fun t => by
      rw [href, sub_zero]
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        by_cases ht : t = 0 <;> by_cases hx : x = 1 <;> simp [restrict, ht, hx, hne]
    rw [hz]
    refine ⟨⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl,
      fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩, ⟨1, one_pos, 0, fun _ _ _ => by simp [formNorm]⟩, ?_⟩
    have h0 := cobordismOperator_neg (fun t => if t = (0 : ℝ) then {1} else ∅)
      (fun _ _ => productGram 1) (fun _ _ => 0) 0 0
    rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h0
    rw [h0.resolve_left two_ne_zero]
    exact ⟨⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl,
      fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩, 1, one_pos, 0, fun _ _ _ => by simp [selfDualNorm]⟩
  · by_cases ht : t = 0
    · simp only [ht, if_true, Set.mem_singleton_iff] at hx
      subst hx
      have hev : ∀ c : Fin 3, frameDeriv c (Set.indicator {(-1 : ℍ[ℝ])} fun _ => imUnit 0) 1 =
          0 := fun c => by
        have hc : Continuous fun s : ℝ =>
            (1 : ℍ[ℝ]) * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit c) := by
          fun_prop
        have he : (fun s : ℝ => Set.indicator {(-1 : ℍ[ℝ])} (fun _ => imUnit 0)
            ((1 : ℍ[ℝ]) * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit c))) =ᶠ[nhds 0]
              fun _ => (0 : ℍ[ℝ]) := by
          filter_upwards [hc.tendsto' 0 1 (by simp) (isOpen_ne.mem_nhds hne)] with s hs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, one_mul] at hs
          simp [hs]
        simpa [frameDeriv] using he.deriv_eq
      have hv : Set.indicator {(-1 : ℍ[ℝ])} (fun _ => imUnit 0) 1 = 0 := by simp [hne]
      have hz : ∀ c : Fin 3, frameDeriv c (0 : ℍ[ℝ] → ℍ[ℝ]) 1 = 0 := fun c => by simp [frameDeriv]
      simp [selfDualPart, curvatureElectric, covDeriv, curvatureForm, starElectric, hv, hev, hz,
        Ring.lie_def]
    · simp [ht] at hx

/-! ### Transport of orientations -/

/-- The border with no unknown and no equation. -/
def emptyBorder : Border ℝ ℝ := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The border that adds one unknown along `1` and the equation `u = y`. -/
def lineBorder : Border ℝ ℝ := ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩

/-- The extended map of the border that adds one unknown along `1` and the equation `u = y`. -/
theorem extend_lineBorder (D : ℝ → ℝ) (x : ℝ × (Fin 1 → ℝ)) :
    Border.extend (T := ℝ) D (fun _ : Fin 1 => (1 : ℝ)) (fun u (_ : Fin 1) => u) 0 x =
      (D x.1 + x.2 0, fun _ => x.1) := by
  simp [Border.extend]

/-- The border with one added unknown and equation is a framing of every linear map of the real
line to itself, and the empty border of every bijective one. -/
theorem isFraming_lineBorder_and_emptyBorder (c : ℝ) :
    lineBorder.IsFraming (fun u => c * u) Set.univ Set.univ Set.univ ∧
      (c ≠ 0 → emptyBorder.IsFraming (fun u => c * u) Set.univ Set.univ Set.univ) := by
  refine ⟨(Border.isFraming_mk_iff _ _ _).2 ⟨fun _ => trivial, fun _ => trivial,
    fun u _ v _ => funext fun _ => rfl, fun r u _ => funext fun _ => rfl, fun f _ y => ?_⟩,
    fun hc => (Border.isFraming_mk_iff _ _ _).2 ⟨fun _ => trivial, fun _ => trivial,
      fun u _ v _ => funext fun i => i.elim0, fun _ u _ => funext fun i => i.elim0,
      fun f _ y => ?_⟩⟩
  · refine ⟨(y 0, fun _ => f - c * y 0), ⟨trivial, ?_⟩, fun x hx => ?_⟩
    · rw [extend_lineBorder]
      exact Prod.ext (by simp) (funext fun i => by rw [Fin.fin_one_eq_zero i])
    · have h := hx.2
      rw [extend_lineBorder] at h
      have h1 : c * x.1 + x.2 0 = f := congrArg Prod.fst h
      have h2 : x.1 = y 0 := congrFun (congrArg Prod.snd h) 0
      refine Prod.ext h2 (funext fun i => ?_)
      rw [Fin.fin_one_eq_zero i]
      change x.2 0 = f - c * y 0
      rw [← h2, ← h1]
      ring
  · refine ⟨(f / c, Fin.elim0), ⟨trivial, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun x hx => ?_⟩
    · simp [Border.extend]
      field_simp
    · have h1 : c * x.1 = f := by simpa [Border.extend] using congrArg Prod.fst hx.2
      exact Prod.ext (by simp [← h1, hc]) (funext fun i => i.elim0)

/-- On the real line the family of maps `u ↦ (2t - 1) u`, which is bijective at both ends and
crosses zero once, carries the canonical orientation to minus the canonical one. -/
theorem transportSign_crossing :
    TransportSign (fun t u => (2 * t - 1) * u) (Set.univ : Set ℝ) (Set.univ : Set ℝ) Set.univ
      emptyBorder emptyBorder (-1) := by
  have hline : ∀ t : ℝ, lineBorder.IsFraming (fun u => (2 * t - 1) * u) Set.univ Set.univ
      Set.univ := fun t => (isFraming_lineBorder_and_emptyBorder _).1
  have hempty : ∀ c : ℝ, c ≠ 0 → emptyBorder.IsFraming (fun u => c * u) Set.univ Set.univ
      Set.univ := fun c => (isFraming_lineBorder_and_emptyBorder c).2
  have hsol : ∀ (t f : ℝ) (y : Fin lineBorder.n → ℝ),
      Border.solve (fun u => (2 * t - 1) * u) Set.univ lineBorder.ψ lineBorder.Q lineBorder.M
        (f, y) = (y (0 : Fin 1), fun _ => f - (2 * t - 1) * y (0 : Fin 1)) := fun t f y =>
    Border.solve_eq ((hline t).2.2.2.2 f trivial y) ⟨trivial,
      (extend_lineBorder _ _).trans (Prod.ext (by simp) (funext fun i =>
        congrArg y (Fin.fin_one_eq_zero i).symm))⟩
  refine ⟨fun t _ => IsLinearOn.univ ⟨fun u v => by simp [mul_add],
      fun c u => by simp [mul_left_comm]⟩, 0, ![0, 1], fun _ => lineBorder, rfl, rfl, ?_, fun _ t _ => hline t, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i f _ y
    simp only [hsol]
    refine ⟨continuousOn_pi.2 fun j => ?_, fun q _ => continuousOn_const⟩
    exact (continuousOn_const.sub (((continuous_const.mul continuous_id').sub
      continuous_const).mul continuous_const).continuousOn)
  · have hdet : ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, M.det =
        M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
          M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := fun M => by
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm, Matrix.det_fin_two]
      rfl
    -- at one added unknown and one added equation, at both ends
    have p1 : lineBorder.padψ 1 = fun _ => (1 : ℝ) := funext fun _ => dif_pos (Fin.isLt _)
    have p2 : lineBorder.padQ 1 = fun u _ => u := funext fun _ => funext fun _ =>
      dif_pos (Fin.isLt _)
    have p3 : lineBorder.padM 1 1 = 0 := by
      ext i j
      simp [Border.padM, lineBorder, Border.m, Border.n, Border.M]
    have q1 : emptyBorder.padψ 1 = fun _ => (0 : ℝ) := funext fun _ => dif_neg (Nat.not_lt_zero _)
    have q2 : emptyBorder.padQ 1 = fun _ _ => (0 : ℝ) := funext fun _ => funext fun _ =>
      dif_neg (Nat.not_lt_zero _)
    have q3 : emptyBorder.padM 1 1 = Matrix.of fun _ _ => (1 : ℝ) := by
      ext i j
      simp [Border.padM, emptyBorder, Border.m, Border.n, Fin.fin_one_eq_zero i,
        Fin.fin_one_eq_zero j]
    have s0 : ∀ (f : ℝ) (y : Fin 1 → ℝ), Border.solve (fun u : ℝ => (2 * 0 - 1) * u) Set.univ
        (fun _ : Fin 1 => (1 : ℝ)) (fun u (_ : Fin 1) => u) 0 (f, y) =
          (y 0, fun _ => f + y 0) := fun f y =>
      (hsol 0 f y).trans (Prod.ext rfl (funext fun _ => by ring))
    have s1 : ∀ (f : ℝ) (y : Fin 1 → ℝ), Border.solve (fun u : ℝ => (2 * 1 - 1) * u) Set.univ
        (emptyBorder.padψ 1) (emptyBorder.padQ 1) (emptyBorder.padM 1 1) (f, y) =
          (f, fun _ => y 0) := fun f y => by
      refine Border.solve_eq ((hempty (2 * 1 - 1) (by norm_num)).existsUnique_pad 1
        (Set.mem_univ f) y) ⟨trivial, ?_⟩
      change Border.extend _ (emptyBorder.padψ 1) (emptyBorder.padQ 1) (emptyBorder.padM 1 1) _ = _
      rw [q1, q2, q3]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [Border.extend]
        norm_num
      · simp [Border.extend, Matrix.mulVec, dotProduct, Fin.fin_one_eq_zero i]
    rw [q1, q2, q3] at s1
    have e0 : relSign (fun u : ℝ => (2 * 0 - 1) * u) Set.univ Set.univ Set.univ emptyBorder
        lineBorder = 1 := by
      rw [relSign, if_pos ⟨hempty _ (by norm_num), hline 0, rfl⟩]
      change ((SignType.sign (Border.compMatrix _ _ (emptyBorder.padψ 1) (lineBorder.padψ 1)
        (emptyBorder.padQ 1) (lineBorder.padQ 1) (emptyBorder.padM 1 1)
        (lineBorder.padM 1 1)).det : ℤ)) = 1
      rw [p1, p2, p3, q1, q2, q3, hdet]
      simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, s0]
      simp [Matrix.mulVec, dotProduct]
    have e1 : relSign (fun u : ℝ => (2 * 1 - 1) * u) Set.univ Set.univ Set.univ lineBorder
        emptyBorder = -1 := by
      rw [relSign, if_pos ⟨hline 1, hempty _ (by norm_num), rfl⟩]
      change ((SignType.sign (Border.compMatrix _ _ (lineBorder.padψ 1) (emptyBorder.padψ 1)
        (lineBorder.padQ 1) (emptyBorder.padQ 1) (lineBorder.padM 1 1)
        (emptyBorder.padM 1 1)).det : ℤ)) = -1
      rw [p1, p2, p3, q1, q2, q3, hdet]
      simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, s1]
      simp [Matrix.mulVec, dotProduct]
    rw [Fin.prod_univ_zero, mul_one, e0, e1, one_mul]

/-! ### The ends -/

/-! ### The complex orientation -/

/-- The multiplication by `i` on the complex line. -/
def lineStructure : ℂ → ℂ := fun z => Complex.I * z

/-- The complex border of the complex line as a kernel: the one equation `u = y`. -/
def kernelBorder : Border ℂ ℂ :=
  Border.ofComplex lineStructure 0 1 Fin.elim0 (fun u _ => u) 0

/-- The orientation that the complex structure gives a complex line as a kernel is that of
`(1, i)`: the sign against a border with equations in the real coordinates `(re u, re u + im u)`
is `1`, and against one in the coordinates `(im u, re u)` it is `-1`. -/
theorem relSign_kernelBorder :
    relSign (fun _ : ℂ => (0 : ℂ)) Set.univ {0} Set.univ kernelBorder
        ⟨0, 2, Fin.elim0, fun u => ![u.re, u.re + u.im], 0⟩ = 1 ∧
      relSign (fun _ : ℂ => (0 : ℂ)) Set.univ {0} Set.univ kernelBorder
        ⟨0, 2, Fin.elim0, fun u => ![u.im, u.re], 0⟩ = -1 := by
  have key : ∀ (R : ℂ → Fin 2 → ℝ) (S : (Fin 2 → ℝ) → ℂ), (∀ u v, R (u + v) = R u + R v) →
      (∀ (c : ℝ) u, R (c • u) = c • R u) → (∀ y, R (S y) = y) → (∀ u, S (R u) = u) →
      relSign (fun _ : ℂ => (0 : ℂ)) Set.univ {0} Set.univ kernelBorder
          ⟨0, 2, Fin.elim0, R, 0⟩ =
        (SignType.sign (Matrix.det !![(S (Pi.single 0 1)).re, (S (Pi.single 1 1)).re;
          (S (Pi.single 0 1)).im, (S (Pi.single 1 1)).im]) : ℤ) := by
    intro R S hadd hsmul hRS hSR
    have hk : kernelBorder = ⟨0, 2, Fin.elim0, fun u => ![u.re, u.im], 0⟩ := by
      have hQ : kernelBorder.Q = fun u => ![u.re, u.im] := funext fun u => funext fun i => by
        fin_cases i <;> rfl
      have hψ : kernelBorder.ψ = Fin.elim0 := funext fun j => Fin.elim0 j
      have hM : kernelBorder.M = 0 := Matrix.ext fun i j => Fin.elim0 j
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
        (Prod.ext hψ (Prod.ext hQ hM)))))
    have hfr : ∀ (R' : ℂ → Fin 2 → ℝ) (S' : (Fin 2 → ℝ) → ℂ),
        (∀ u v, R' (u + v) = R' u + R' v) → (∀ (c : ℝ) u, R' (c • u) = c • R' u) →
        (∀ y, R' (S' y) = y) → (∀ u, S' (R' u) = u) →
        Border.IsFraming (⟨0, 2, Fin.elim0, R', 0⟩ : Border ℂ ℂ) (fun _ => 0) Set.univ {0}
          Set.univ := by
      intro R' S' ha hs hR hS
      refine (Border.isFraming_mk_iff _ _ _).2 ⟨fun j => j.elim0, fun _ => trivial,
        fun u _ v _ => ha u v, fun c u _ => hs c u, fun f hf y => ?_⟩
      rw [Set.mem_singleton_iff] at hf
      refine ⟨(S' y, 0), ⟨trivial, Prod.ext (by simp [Border.extend, hf])
        (by simp [Border.extend, hR])⟩, ?_⟩
      rintro ⟨u, q⟩ ⟨-, hx⟩
      have h2 : R' u = y := by simpa [Border.extend] using congrArg Prod.snd hx
      exact Prod.ext (by rw [← h2, hS]) (Subsingleton.elim _ _)
    rw [hk]
    unfold relSign
    rw [if_pos ⟨hfr _ (fun y => ⟨y 0, y 1⟩) (fun u v => by ext i; fin_cases i <;> simp)
      (fun c u => by ext i; fin_cases i <;> simp) (fun y => by ext i; fin_cases i <;> simp)
      (fun u => by apply Complex.ext <;> simp), hfr R S hadd hsmul hRS hSR, rfl⟩]
    have hu : ∀ y : Fin 2 → ℝ, Border.solve (fun _ : ℂ => (0 : ℂ)) Set.univ
        (Fin.elim0 : Fin 0 → ℂ) R 0 (0, y) = (S y, 0) := fun y =>
      Border.solve_eq ((hfr R S hadd hsmul hRS hSR).2.2.2.2 0 rfl y)
        ⟨trivial, Prod.ext (by simp [Border.extend])
          (by simp [Border.extend, Border.Q, Border.M, hRS])⟩
    congr 2
    change (Border.compMatrix (fun _ : ℂ => (0 : ℂ)) Set.univ
      (Border.padψ (⟨0, 2, Fin.elim0, fun u => ![u.re, u.im], 0⟩ : Border ℂ ℂ) 0)
      (Border.padψ (⟨0, 2, Fin.elim0, R, 0⟩ : Border ℂ ℂ) 0)
      (Border.padQ (⟨0, 2, Fin.elim0, fun u => ![u.re, u.im], 0⟩ : Border ℂ ℂ) 2)
      (Border.padQ (⟨0, 2, Fin.elim0, R, 0⟩ : Border ℂ ℂ) 2)
      (Border.padM (⟨0, 2, Fin.elim0, fun u => ![u.re, u.im], 0⟩ : Border ℂ ℂ) 0 2)
      (Border.padM (⟨0, 2, Fin.elim0, R, 0⟩ : Border ℂ ℂ) 0 2)).det = _
    have p1 : ∀ R' : ℂ → Fin 2 → ℝ,
        Border.padQ (⟨0, 2, Fin.elim0, R', 0⟩ : Border ℂ ℂ) 2 = R' := fun R' =>
      funext fun u => funext fun i => dif_pos i.2
    have p2 : ∀ R' : ℂ → Fin 2 → ℝ,
        Border.padψ (⟨0, 2, Fin.elim0, R', 0⟩ : Border ℂ ℂ) 0 = Fin.elim0 := fun R' =>
      funext fun j => j.elim0
    have p3 : ∀ R' : ℂ → Fin 2 → ℝ,
        Border.padM (⟨0, 2, Fin.elim0, R', 0⟩ : Border ℂ ℂ) 0 2 = 0 := fun R' =>
      Matrix.ext fun i j => j.elim0
    rw [p1, p1, p2, p2, p3, p3,
      ← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 2)).symm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Border.compMatrix, hu, hRS, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, ?_⟩
  · rw [key _ (fun y => ⟨y 0, y 1 - y 0⟩)
      (fun u v => by ext i; fin_cases i <;> simp [add_add_add_comm])
      (fun c u => by ext i; fin_cases i <;> simp [mul_add])
      (fun y => by ext i; fin_cases i <;> simp) (fun u => by apply Complex.ext <;> simp)]
    simp [Matrix.det_fin_two]
  · rw [key _ (fun y => ⟨y 1, y 0⟩) (fun u v => by ext i; fin_cases i <;> simp)
      (fun c u => by ext i; fin_cases i <;> simp)
      (fun y => by ext i; fin_cases i <;> simp) (fun u => by apply Complex.ext <;> simp)]
    simp [Matrix.det_fin_two]

/-! ### The sign of a solution -/

variable (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath) (J : Gram4)

/-- The zero section is a smooth section. -/
theorem isSmoothSection_zero : IsSmoothSection W 0 := by
  refine ⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => ?_⟩
  simp

/-- The zero section is an admitted value of the linearised operator. -/
theorem zero_mem_cobordismTargets : (0 : PairPath) ∈ cobordismTargets W G := by
  refine ⟨isSmoothSection_zero W, 1, one_pos, 0, fun t x _ => ?_⟩
  simp [selfDualNorm]

variable {W G P A₀ J} {M₁ M₀ β₁ β₀ : Form} {o₁ o₀ : Border PairPath PairPath} {A : PairPath}
  {σ : ℤ}

end CobordismOperatorSanity

end SingularInstanton

end
