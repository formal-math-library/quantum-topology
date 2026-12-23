/-
The squares of the unit vectors and their tube.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The squares `u ⊗ u` of unit vectors and their tube

The squares `u ⊗ u` of the unit vectors of a real inner product space `V` form a copy of its
projective space in `V ⊗ V`.  A vector is normal to it at `u ⊗ u` if it is orthogonal to the vectors
`u ⊗ w + w ⊗ u` with `w ⊥ u`.  Normal vectors of length at most `1/4` at two different points have
different end points.

## Main definitions

* `ComplementaryLemmas.square`: the square of a vector, in coordinates.
* `ComplementaryLemmas.squareDeriv`: its derivative.

## Main results

* `ComplementaryLemmas.hasDerivAt_square`: the derivative of the square of a curve.
* `ComplementaryLemmas.eq_or_eq_neg_of_add_eq`: the tube of radius `1/4` is embedded.
-/

open scoped TensorProduct InnerProductSpace

noncomputable section

namespace ComplementaryLemmas

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The length of the chord. -/
theorem norm_tmul_self_sub_sq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v ⊗ₜ[ℝ] v - u ⊗ₜ[ℝ] u‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ ^ 2) := by
  rw [norm_sub_sq_real, TensorProduct.norm_tmul, TensorProduct.norm_tmul, TensorProduct.inner_tmul,
    hu, hv, real_inner_comm u v]
  ring

/-- A normal vector is nearly orthogonal to the chords. -/
theorem abs_inner_sub_le {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a : V ⊗[ℝ] V}
    (ha : ⟪u ⊗ₜ[ℝ] (v - ⟪u, v⟫_ℝ • u) + (v - ⟪u, v⟫_ℝ • u) ⊗ₜ[ℝ] u, a⟫_ℝ = 0) :
    |⟪v ⊗ₜ[ℝ] v - u ⊗ₜ[ℝ] u, a⟫_ℝ| ≤ ‖v ⊗ₜ[ℝ] v - u ⊗ₜ[ℝ] u‖ ^ 2 * ‖a‖ := by
  set c := ⟪u, v⟫_ℝ with hc
  set w := v - c • u with hw
  have hv' : v = c • u + w := by rw [hw]; abel
  have hw' : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [hw, norm_sub_sq_real, norm_smul, hu, hv, real_inner_smul_right, real_inner_comm u v, ← hc,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h1 : v ⊗ₜ[ℝ] v - u ⊗ₜ[ℝ] u = c • (u ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] u) + (w ⊗ₜ[ℝ] w -
      ‖w‖ ^ 2 • u ⊗ₜ[ℝ] u) := by
    rw [hw']
    conv_lhs => rw [hv']
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, sub_smul, one_smul, smul_add, pow_two]
    abel
  have h2 : ‖w ⊗ₜ[ℝ] w - ‖w‖ ^ 2 • u ⊗ₜ[ℝ] u‖ ≤ 2 * ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, TensorProduct.norm_tmul, TensorProduct.norm_tmul, hu, norm_pow, norm_norm]
    ring
  have h3 : ⟪c • (u ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] u), a⟫_ℝ = 0 :=
    (real_inner_smul_left (F := V ⊗[ℝ] V) (u ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] u) a c).trans
      (mul_eq_zero_of_right c ha)
  rw [norm_tmul_self_sub_sq hu hv, ← hc, ← hw', h1, inner_add_left, h3, zero_add]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg a))

/-- **The tube is embedded.** If normal vectors `a` at `u ⊗ u` and `b` at `v ⊗ v` of length at most
`1/4` have the same end point, then `v = u` or `v = -u`. -/
theorem eq_or_eq_neg_of_add_eq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : V ⊗[ℝ] V}
    (ha : ⟪u ⊗ₜ[ℝ] (v - ⟪u, v⟫_ℝ • u) + (v - ⟪u, v⟫_ℝ • u) ⊗ₜ[ℝ] u, a⟫_ℝ = 0)
    (hb : ⟪v ⊗ₜ[ℝ] (u - ⟪v, u⟫_ℝ • v) + (u - ⟪v, u⟫_ℝ • v) ⊗ₜ[ℝ] v, b⟫_ℝ = 0)
    (ha' : ‖a‖ ≤ 1 / 4) (hb' : ‖b‖ ≤ 1 / 4) (h : u ⊗ₜ[ℝ] u + a = v ⊗ₜ[ℝ] v + b) :
    v = u ∨ v = -u := by
  set d := v ⊗ₜ[ℝ] v - u ⊗ₜ[ℝ] u with hd
  have h1 : d = a - b := by
    rw [hd, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  have h2 := (le_abs_self _).trans (abs_inner_sub_le hu hv ha)
  have h3 := (le_abs_self _).trans (abs_inner_sub_le hv hu hb)
  rw [← neg_sub, ← hd, inner_neg_left, norm_neg] at h3
  rw [← hd] at h2
  have h4 : ‖d‖ ^ 2 = ⟪d, a⟫_ℝ - ⟪d, b⟫_ℝ :=
    (real_inner_self_eq_norm_sq d).symm.trans
      ((congrArg (inner ℝ d) h1).trans (inner_sub_right d a b))
  have h5 : ‖d‖ ^ 2 = 0 := by
    have h6 := mul_le_mul_of_nonneg_left ha' (sq_nonneg ‖d‖)
    have h7 := mul_le_mul_of_nonneg_left hb' (sq_nonneg ‖d‖)
    nlinarith [sq_nonneg ‖d‖]
  rw [hd, norm_tmul_self_sub_sq hu hv] at h5
  have h6 : ⟪u, v⟫_ℝ ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.1 h6 with h | h
  · exact .inl ((inner_eq_one_iff_of_norm_eq_one hu hv).1 h).symm
  · exact .inr (neg_eq_iff_eq_neg.1 ((inner_eq_neg_one_iff_of_norm_eq_one hu hv).1 h).symm)

variable [FiniteDimensional ℝ V]

variable (V) in
/-- The number of coordinates of the tensor square. -/
def squareDim : ℕ := Module.finrank ℝ (V ⊗[ℝ] V)

variable (V) in
/-- Coordinates on the tensor square. -/
def squareCoord : V ⊗[ℝ] V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (squareDim V)) :=
  ((stdOrthonormalBasis ℝ (V ⊗[ℝ] V)).reindex (finCongr rfl)).repr

/-- The square of a vector, in coordinates. -/
def square (u : V) : EuclideanSpace ℝ (Fin (squareDim V)) := squareCoord V (u ⊗ₜ u)

theorem square_neg (u : V) : square (-u) = square u := by
  rw [square, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, square]

theorem continuous_square : Continuous (square : V → _) :=
  (squareCoord V).continuous.comp
    (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_id))

/-- The derivative of the square at `u`. -/
def squareDeriv (u : V) : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (squareDim V)) :=
  (squareCoord V).toLinearEquiv.toLinearMap ∘ₗ
    (TensorProduct.mk ℝ V V u + (TensorProduct.mk ℝ V V).flip u)

theorem squareDeriv_apply (u w : V) :
    squareDeriv u w = squareCoord V (u ⊗ₜ w + w ⊗ₜ u) := rfl

theorem continuous_squareDeriv : Continuous fun q : V × V => squareDeriv q.1 q.2 :=
  (squareCoord V).continuous.comp (TensorProduct.continuous_tmul.add
    (TensorProduct.continuous_tmul.comp continuous_swap))

theorem hasDerivAt_square {f : ℝ → V} {w : V} {t : ℝ} (hf : HasDerivAt f w t) :
    HasDerivAt (fun t => square (f t)) (squareDeriv (f t) w) t :=
  (squareCoord V).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    ((TensorProduct.mkL ℝ V V).hasDerivAt_of_bilinear (fun _ => hf) fun _ => hf)

/-- **The tube is embedded**, in coordinates. -/
theorem eq_or_eq_neg_of_square_add_eq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b : EuclideanSpace ℝ (Fin (squareDim V))}
    (ha : ⟪squareDeriv u (v - ⟪u, v⟫_ℝ • u), a⟫_ℝ = 0)
    (hb : ⟪squareDeriv v (u - ⟪v, u⟫_ℝ • v), b⟫_ℝ = 0)
    (ha' : ‖a‖ ≤ 1 / 4) (hb' : ‖b‖ ≤ 1 / 4) (h : square u + a = square v + b) : v = u ∨ v = -u := by
  obtain ⟨a, rfl⟩ := (squareCoord V).surjective a
  obtain ⟨b, rfl⟩ := (squareCoord V).surjective b
  rw [squareDeriv_apply, LinearIsometryEquiv.inner_map_map] at ha hb
  rw [LinearIsometryEquiv.norm_map] at ha' hb'
  exact eq_or_eq_neg_of_add_eq hu hv ha hb ha' hb' ((squareCoord V).injective
    ((map_add (squareCoord V) _ _).trans (h.trans (map_add (squareCoord V) _ _).symm)))

/-- The derivative at a unit vector is injective on the vectors orthogonal to it. -/
theorem eq_zero_of_squareDeriv_eq_zero {u w : V} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    (h : squareDeriv u w = 0) : w = 0 := by
  have h1 : u ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] u = 0 := (squareCoord V).map_eq_zero_iff.1 h
  have h2 : ⟪u ⊗ₜ[ℝ] w, u ⊗ₜ[ℝ] w + w ⊗ₜ[ℝ] u⟫_ℝ = 0 := by rw [h1, inner_zero_right]
  rw [inner_add_right, TensorProduct.inner_tmul, TensorProduct.inner_tmul, huw, zero_mul, add_zero,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

end ComplementaryLemmas
