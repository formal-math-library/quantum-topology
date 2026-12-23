/-
The propagator of a boson on a double cover and the Prym form of its quotient.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The propagator on a double cover and the Prym period matrix

The handles of an unramified double cover of a surface come in pairs, exchanged by the involution
`t` of the cover, and one more handle, which is fixed.  In the basis adapted to this, the period
matrix of the cover has the blocks `a, b, c; b, a, c; cᵀ, cᵀ, 2 s`, and `a - b` is the Prym period
matrix.  The Abel map `u` satisfies `u (t z) = S (u z) + k`, with the exchange `S` of the pairs and
a constant `k` for which `k + S k` is the last column of the period matrix.

For a function `F (z, w) = |E (z, w)|² exp (-2π Im (u z - u w) (Im T)⁻¹ Im (u z - u w))` the
quotient `F (z, w) / F (z, t w)` is written with the Prym period matrix: the terms that belong to
the surface below cancel, but for a factor of the fixed handle.

## Main results

* `ComplementaryLemmas.PrymPropagator.quadratic_sub`: the difference of the two quadratic forms.
* `ComplementaryLemmas.PrymPropagator.div_eq_prym`: the quotient.
-/

noncomputable section

namespace ComplementaryLemmas.PrymPropagator

open Matrix
open scoped Real

variable {n : ℕ}

/-- The matrix with the blocks `a, b, c; b, a, c; cᵀ, cᵀ, s`. -/
def coverMatrix {R : Type*} (a b : Matrix (Fin n) (Fin n) R) (c : Fin n → R) (s : R) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin 1) ((Fin n ⊕ Fin n) ⊕ Fin 1) R :=
  fromBlocks (fromBlocks a b b a) (of fun i _ => Sum.elim c c i) (of fun _ i => Sum.elim c c i)
    (of fun _ _ => s)

/-- The exchange of the pairs of handles. -/
def exchange (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Fin 1 ≃ (Fin n ⊕ Fin n) ⊕ Fin 1 :=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

/-- The vector `(v, -v, 0)`, which the exchange of the pairs turns into its negative. -/
def oddVector (v : Fin n → ℝ) : (Fin n ⊕ Fin n) ⊕ Fin 1 → ℝ :=
  Sum.elim (Sum.elim v (-v)) 0

/-- The block matrix acts on odd vectors by `a - b`. -/
theorem coverMatrix_mulVec_oddVector (a b : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (s : ℝ)
    (v : Fin n → ℝ) : coverMatrix a b c s *ᵥ oddVector v = oddVector ((a - b) *ᵥ v) := by
  ext ((i | i) | i) <;>
    simp [coverMatrix, oddVector, mulVec, dotProduct, Fintype.sum_sum_type, sub_mul,
      Finset.sum_sub_distrib] <;> ring

/-- The product of two odd vectors. -/
theorem oddVector_dotProduct (v w : Fin n → ℝ) :
    oddVector v ⬝ᵥ oddVector w = 2 * (v ⬝ᵥ w) := by
  simp [oddVector, dotProduct, Fintype.sum_sum_type, two_mul]

/-- Odd vectors are orthogonal to those that the exchange fixes. -/
theorem oddVector_dotProduct_of_fixed (v : Fin n → ℝ) {x : (Fin n ⊕ Fin n) ⊕ Fin 1 → ℝ}
    (hx : ∀ j, x (exchange n j) = x j) : oddVector v ⬝ᵥ x = 0 := by
  have h : ∀ i, x (Sum.inl (Sum.inr i)) = x (Sum.inl (Sum.inl i)) := fun i =>
    hx (Sum.inl (Sum.inl i))
  simp [oddVector, dotProduct, Fintype.sum_sum_type, h]

variable {a b : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} {s : ℝ}

/-- If the block matrix is invertible, so is `a - b`. -/
theorem isUnit_det_sub (h : IsUnit (coverMatrix a b c s).det) : IsUnit (a - b).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h' := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)
  have := @h' (oddVector v) (oddVector w) (by
    rw [coverMatrix_mulVec_oddVector, coverMatrix_mulVec_oddVector, hvw])
  ext i
  exact congrFun this (Sum.inl (Sum.inl i))

/-- The inverse of the block matrix acts on odd vectors by the inverse of `a - b`. -/
theorem inv_mulVec_oddVector (h : IsUnit (coverMatrix a b c s).det) (v : Fin n → ℝ) :
    (coverMatrix a b c s)⁻¹ *ᵥ oddVector v = oddVector ((a - b)⁻¹ *ᵥ v) := by
  have h1 : oddVector v = coverMatrix a b c s *ᵥ oddVector ((a - b)⁻¹ *ᵥ v) := by
    rw [coverMatrix_mulVec_oddVector, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_sub h),
      one_mulVec]
  rw [h1, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

/-- The block matrix of symmetric blocks is symmetric. -/
theorem isSymm_coverMatrix (ha : a.IsSymm) (hb : b.IsSymm) : (coverMatrix a b c s).IsSymm := by
  refine IsSymm.fromBlocks (IsSymm.fromBlocks ha hb ha) ?_ ?_ <;> ext i j <;> rfl

/-- The difference of the two quadratic forms: for `x' = S x + k` with `k + S k` the last column,
and `y` any vector, the difference is a product of odd parts and a term of the fixed handle. -/
theorem quadratic_sub (ha : a.IsSymm) (hb : b.IsSymm) (h : IsUnit (coverMatrix a b c s).det)
    {x x' y y' k : (Fin n ⊕ Fin n) ⊕ Fin 1 → ℝ} (hx : ∀ j, x' j = x (exchange n j) + k j)
    (hy : ∀ j, y' j = y (exchange n j) + k j)
    (hk : ∀ j, k j + k (exchange n j) = coverMatrix a b c s j (Sum.inr 0)) :
    (y - x) ⬝ᵥ (coverMatrix a b c s)⁻¹ *ᵥ (y - x) -
        (y - x') ⬝ᵥ (coverMatrix a b c s)⁻¹ *ᵥ (y - x') =
      -2 * ((fun i => ((y (.inl (.inl i)) - y (.inl (.inr i))) -
          (y' (.inl (.inl i)) - y' (.inl (.inr i)))) / 2) ⬝ᵥ (a - b)⁻¹ *ᵥ
        fun i => ((x (.inl (.inl i)) - x (.inl (.inr i))) -
          (x' (.inl (.inl i)) - x' (.inl (.inr i)))) / 2) +
      (y (.inr 0) - x (.inr 0)) - s / 4 := by
  set Y := coverMatrix a b c s with hY
  set v : Fin n → ℝ := fun i => ((x (.inl (.inl i)) - x (.inl (.inr i))) -
    (x' (.inl (.inl i)) - x' (.inl (.inr i)))) / 2 with hv
  set w : Fin n → ℝ := fun i => ((y (.inl (.inl i)) - y (.inl (.inr i))) -
    (y' (.inl (.inl i)) - y' (.inl (.inr i)))) / 2 with hw
  have hsymm : ∀ p q, p ⬝ᵥ Y⁻¹ *ᵥ q = q ⬝ᵥ Y⁻¹ *ᵥ p := fun p q => by
    rw [dotProduct_comm, ← vecMul_transpose, transpose_nonsing_inv,
      (isSymm_coverMatrix ha hb).eq, ← dotProduct_mulVec]
  have hsub : (y - x) ⬝ᵥ Y⁻¹ *ᵥ (y - x) - (y - x') ⬝ᵥ Y⁻¹ *ᵥ (y - x') =
      (y + y - x - x') ⬝ᵥ Y⁻¹ *ᵥ (x' - x) := by
    have h1 := hsymm (y - x) (y - x')
    rw [show y + y - x - x' = (y - x) + (y - x') by abel,
      show x' - x = (y - x) - (y - x') by abel]
    generalize y - x = p at h1 ⊢
    generalize y - x' = q at h1 ⊢
    rw [mulVec_sub, dotProduct_sub, add_dotProduct, add_dotProduct]
    linear_combination h1
  have hkl : ∀ i, k (.inl (.inl i)) + k (.inl (.inr i)) = c i := fun i => hk (.inl (.inl i))
  have hkr : k (.inr 0) + k (.inr 0) = s := hk (.inr 0)
  have hxl : ∀ i, x' (.inl (.inl i)) = x (.inl (.inr i)) + k (.inl (.inl i)) := fun i => hx _
  have hxr : ∀ i, x' (.inl (.inr i)) = x (.inl (.inl i)) + k (.inl (.inr i)) := fun i => hx _
  have hxg : x' (.inr 0) = x (.inr 0) + k (.inr 0) := hx _
  have hyl : ∀ i, y' (.inl (.inl i)) = y (.inl (.inr i)) + k (.inl (.inl i)) := fun i => hy _
  have hyr : ∀ i, y' (.inl (.inr i)) = y (.inl (.inl i)) + k (.inl (.inr i)) := fun i => hy _
  have hp : x' - x = -oddVector v + (2 : ℝ)⁻¹ • Y *ᵥ Pi.single (.inr 0) 1 := by
    ext ((i | i) | i)
    · have := hkl i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, mulVec_single_one,
        oddVector, Sum.elim_inl, hv, hxl, hxr, smul_eq_mul]
      show _ = _ + 2⁻¹ * c i
      linear_combination this / 2
    · have := hkl i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, mulVec_single_one,
        oddVector, Sum.elim_inl, Sum.elim_inr, hv, hxl, hxr, smul_eq_mul]
      show _ = _ + 2⁻¹ * c i
      linear_combination this / 2
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, mulVec_single_one,
        oddVector, Sum.elim_inr, Pi.zero_apply, hxg, smul_eq_mul]
      show _ = _ + 2⁻¹ * s
      linear_combination hkr / 2
  have hMp : Y⁻¹ *ᵥ (x' - x) =
      -oddVector ((a - b)⁻¹ *ᵥ v) + (2 : ℝ)⁻¹ • Pi.single (.inr 0) 1 := by
    rw [hp, mulVec_add, mulVec_neg, inv_mulVec_oddVector h, mulVec_smul, mulVec_mulVec,
      nonsing_inv_mul _ h, one_mulVec]
  have hr : ∀ j, (y + y - x - x' - oddVector w) (exchange n j) =
      (y + y - x - x' - oddVector w) j := by
    rintro ((i | i) | i)
    · show (y + y - x - x' - oddVector w) (.inl (.inr i)) = _
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, oddVector, Sum.elim_inl, Sum.elim_inr,
        hw, hxl, hxr, hyl, hyr]
      ring
    · show (y + y - x - x' - oddVector w) (.inl (.inl i)) = _
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, oddVector, Sum.elim_inl, Sum.elim_inr,
        hw, hxl, hxr, hyl, hyr]
      ring
    · rfl
  have hq := oddVector_dotProduct_of_fixed ((a - b)⁻¹ *ᵥ v) hr
  rw [dotProduct_sub, dotProduct_comm, dotProduct_comm (oddVector _) (oddVector w),
    oddVector_dotProduct] at hq
  rw [hsub, hMp, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_single, smul_eq_mul]
  simp only [Pi.sub_apply, Pi.add_apply, hxg]
  linear_combination -hq - hkr / 4

variable {X J : Type*} [Fintype J] [DecidableEq J]

/-- **The twisted propagator in Prym form.**  `F` is the propagator of the double cover with the
period matrix `T`, whose blocks in the basis of handles are `a, b, c; b, a, c; cᵀ, cᵀ, 2 s`, the
Abel map `u`, any function `E` and the involution `t`.  The quotient of its values at `w` and `t w`
has the factor of the Prym period matrix `a - b` and of the integrals of `(ω_i - ω_(t i)) / 2` from
`t z` to `z` and from `t w` to `w`, and a factor of the handle that `t` fixes. -/
theorem div_eq_prym (e : J ≃ (Fin n ⊕ Fin n) ⊕ Fin 1) {T : Matrix J J ℂ}
    {a b : Matrix (Fin n) (Fin n) ℂ} {c : Fin n → ℂ} {s : ℂ} (ha : a.IsSymm) (hb : b.IsSymm)
    (hT : T.submatrix e.symm e.symm = coverMatrix a b c (2 * s))
    (hdet : IsUnit (T.map Complex.im).det) {u : X → J → ℂ} {t : X → X} {k : J → ℂ}
    (hu : ∀ z j, u (t z) j = u z (e.symm (exchange n (e j))) + k j)
    (hk : ∀ j, k j + k (e.symm (exchange n (e j))) = T j (e.symm (.inr 0)))
    {E : X → X → ℂ} {F : X → X → ℝ}
    (hF : ∀ z w, F z w = ‖E z w‖ ^ 2 * Real.exp (-2 * π * ((fun j => (u z j - u w j).im) ⬝ᵥ
      (T.map Complex.im)⁻¹ *ᵥ fun j => (u z j - u w j).im)))
    {U : X → Fin n → ℂ} (hU : ∀ z i, U z i =
      ((u z (e.symm (.inl (.inl i))) - u z (e.symm (.inl (.inr i)))) -
        (u (t z) (e.symm (.inl (.inl i))) - u (t z) (e.symm (.inl (.inr i))))) / 2) (z w : X) :
    F z w / F z (t w) = ‖E z w / E z (t w)‖ ^ 2 *
      Real.exp (4 * π * ((fun i => (U z i).im) ⬝ᵥ ((a - b).map Complex.im)⁻¹ *ᵥ
        fun i => (U w i).im)) *
      Real.exp (-2 * π * (u z (e.symm (.inr 0)) - u w (e.symm (.inr 0))).im + π * s.im) := by
  have hY : (T.map Complex.im).submatrix e.symm e.symm =
      coverMatrix (a.map Complex.im) (b.map Complex.im) (fun i => (c i).im) (2 * s.im) := by
    have h2 : (2 * s).im = 2 * s.im := by simp
    rw [submatrix_map, hT, ← h2]
    ext ((i | i) | i) ((j | j) | j) <;> rfl
  have hquad : ∀ v : J → ℝ, v ⬝ᵥ (T.map Complex.im)⁻¹ *ᵥ v = (v ∘ e.symm) ⬝ᵥ
      (coverMatrix (a.map Complex.im) (b.map Complex.im) (fun i => (c i).im) (2 * s.im))⁻¹ *ᵥ
        (v ∘ e.symm) := fun v => by
    rw [← hY, inv_submatrix_equiv, submatrix_mulVec_equiv, e.symm_symm, Function.comp_assoc,
      e.symm_comp_self, Function.comp_id, dotProduct, dotProduct, ← e.symm.sum_comp]
    rfl
  have hdet' : IsUnit (coverMatrix (a.map Complex.im) (b.map Complex.im) (fun i => (c i).im)
      (2 * s.im)).det := by
    rwa [← hY, det_submatrix_equiv_self]
  have key := quadratic_sub (ha.map _) (hb.map _) hdet'
    (x := fun j => (u w (e.symm j)).im) (x' := fun j => (u (t w) (e.symm j)).im)
    (y := fun j => (u z (e.symm j)).im) (y' := fun j => (u (t z) (e.symm j)).im)
    (k := fun j => (k (e.symm j)).im) (fun j => by simp [hu]) (fun j => by simp [hu]) fun j => by
      rw [← hY, ← Complex.add_im]
      have := hk (e.symm j)
      rw [e.apply_symm_apply] at this
      rw [this]
      rfl
  have hUim : ∀ z i, (U z i).im =
      (((u z (e.symm (.inl (.inl i)))).im - (u z (e.symm (.inl (.inr i)))).im) -
        ((u (t z) (e.symm (.inl (.inl i)))).im - (u (t z) (e.symm (.inl (.inr i)))).im)) / 2 :=
    fun z i => by
      rw [hU]
      simp
  have hsub : (a - b).map Complex.im = a.map Complex.im - b.map Complex.im :=
    Matrix.map_sub _ Complex.sub_im a b
  rw [hF, hF, hquad, hquad, mul_div_mul_comm, ← Real.exp_sub, norm_div, div_pow]
  rw [mul_assoc (‖E z w‖ ^ 2 / ‖E z (t w)‖ ^ 2), ← Real.exp_add]
  congr 2
  simp only [hUim, hsub]
  have e1 : (fun j => (u z j - u w j).im) ∘ e.symm =
      (fun j => (u z (e.symm j)).im) - fun j => (u w (e.symm j)).im := by
    ext j
    simp
  have e2 : (fun j => (u z j - u (t w) j).im) ∘ e.symm =
      (fun j => (u z (e.symm j)).im) - fun j => (u (t w) (e.symm j)).im := by
    ext j
    simp
  rw [e1, e2, Complex.sub_im]
  linear_combination -2 * π * key

end ComplementaryLemmas.PrymPropagator
