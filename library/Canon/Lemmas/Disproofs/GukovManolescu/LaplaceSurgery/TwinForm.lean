import Canon.GukovManolescu.Zhat
import Canon.Lemmas.GukovManolescu.StarSeries
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwinSurgery

/-!
# The linking form of the tree of two stars

The linking matrix of the tree is unimodular.  Its inverse gives the exponents of the q-series.

## Main results

* `Disproofs.GukovManolescu.zhatExponent_twinGraph`: the exponent of `q` at a vector.
* `Disproofs.GukovManolescu.isWeaklyNegativeDefinite_twinGraph`: the tree is weakly negative
  definite.

Lemma-level file: no notion of the library is defined here.
-/

open Matrix Plumbing

noncomputable section

namespace Disproofs.GukovManolescu

/-- The linking matrix of the tree of two stars. -/
theorem linkingMatrix_twinGraph (r : ℕ) : (twinGraph r).linkingMatrix =
    !![-12, 1, 0, 0, 1, 0, 0, 1; 1, -1, 1, 1, 0, 0, 0, 0; 0, 1, -2, 0, 0, 0, 0, 0;
      0, 1, 0, -3, 0, 0, 0, 0; 1, 0, 0, 0, -1, 1, 1, 0; 0, 0, 0, 0, 1, -2, 0, 0;
      0, 0, 0, 0, 1, 0, -3, 0; 1, 0, 0, 0, 0, 0, 0, (r : ℤ)] := by
  ext i j
  rw [Graph.linkingMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [twinGraph, twinParent]

/-- The inverse of the linking matrix of the tree of two stars. -/
def twinInverse (r : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-r, -6 * r, -3 * r, -2 * r, -6 * r, -3 * r, -2 * r, 1;
    -6 * r, -36 * r - 6, -18 * r - 3, -12 * r - 2, -36 * r, -18 * r, -12 * r, 6;
    -3 * r, -18 * r - 3, -9 * r - 2, -6 * r - 1, -18 * r, -9 * r, -6 * r, 3;
    -2 * r, -12 * r - 2, -6 * r - 1, -4 * r - 1, -12 * r, -6 * r, -4 * r, 2;
    -6 * r, -36 * r, -18 * r, -12 * r, -36 * r - 6, -18 * r - 3, -12 * r - 2, 6;
    -3 * r, -18 * r, -9 * r, -6 * r, -18 * r - 3, -9 * r - 2, -6 * r - 1, 3;
    -2 * r, -12 * r, -6 * r, -4 * r, -12 * r - 2, -6 * r - 1, -4 * r - 1, 2;
    1, 6, 3, 2, 6, 3, 2, 0]

/-- The linking matrix times its inverse. -/
theorem linkingMatrix_mul_twinInverse (r : ℕ) :
    (twinGraph r).linkingMatrix * twinInverse r = 1 := by
  rw [linkingMatrix_twinGraph, twinInverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The degrees of the vertices of the tree of two stars. -/
theorem degree_twinGraph (r : ℕ) (v : Fin 8) :
    (twinGraph r).degree v = ![3, 3, 1, 1, 3, 1, 1, 1] v := by
  have h : (twinGraph r).graph.neighborSet v = ↑(Finset.univ.filter fun w : Fin 8 =>
      (w.val ≠ 0 ∧ twinParent w = v.val) ∨ (v.val ≠ 0 ∧ twinParent v = w.val)) := by
    ext w
    simp [twinGraph]
  rw [Graph.degree, h, Set.ncard_coe_finset]
  clear h
  revert v
  decide

/-- The rational inverse of the linking matrix of the tree of two stars. -/
theorem inv_map_linkingMatrix_twinGraph (r : ℕ) :
    ((twinGraph r).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
      (twinInverse r).map (Int.cast : ℤ → ℚ) := by
  refine Matrix.inv_eq_right_inv ?_
  have h : ((twinGraph r).linkingMatrix * twinInverse r).map (Int.castRingHom ℚ) =
      (twinGraph r).linkingMatrix.map (Int.castRingHom ℚ) *
        (twinInverse r).map (Int.castRingHom ℚ) := Matrix.map_mul
  rw [linkingMatrix_mul_twinInverse, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h.symm

/-- The exponent of the q-series of the tree of two stars. -/
theorem zhatExponent_twinGraph (r : ℕ) (l : Fin 8 → ℤ) {X Y Z : ℤ}
    (hY : Y = 6 * l 1 + 3 * l 2 + 2 * l 3) (hZ : Z = 6 * l 4 + 3 * l 5 + 2 * l 6)
    (hX : X = l 0 + Y + Z) :
    (twinGraph r).zhatExponent l =
      (twinGraph r).zhatExponent 0 + ((r * X ^ 2 - 2 * l 7 * X : ℤ) : ℚ) / 4 +
        ((Y ^ 2 + Z ^ 2 + 3 * (l 2 ^ 2 + l 5 ^ 2) + 2 * (l 3 ^ 2 + l 6 ^ 2) : ℤ) : ℚ) / 24 := by
  have hq : dotProduct (fun v => (l v : ℚ)) (((twinInverse r).map (Int.cast : ℤ → ℚ)).mulVec
      fun v => (l v : ℚ)) = ((dotProduct l ((twinInverse r).mulVec l) : ℤ) : ℚ) := by
    simp [dotProduct, mulVec]
  have h0 : dotProduct l ((twinInverse r).mulVec l) =
      -(r * X ^ 2 - 2 * l 7 * X) - (6 * l 1 ^ 2 + 6 * l 1 * l 2 + 4 * l 1 * l 3 + 2 * l 2 ^ 2 +
        2 * l 2 * l 3 + l 3 ^ 2) - (6 * l 4 ^ 2 + 6 * l 4 * l 5 + 4 * l 4 * l 6 + 2 * l 5 ^ 2 +
        2 * l 5 * l 6 + l 6 ^ 2) := by
    subst hX hY hZ
    simp [dotProduct, mulVec, twinInverse, Fin.sum_univ_succ]
    ring
  rw [Graph.zhatExponent, Graph.zhatExponent, inv_map_linkingMatrix_twinGraph, hq, h0, hX, hY, hZ]
  simp
  ring

/-- The tree of two stars is weakly negative definite. -/
theorem isWeaklyNegativeDefinite_twinGraph {r : ℕ} (hr : 0 < r) :
    (twinGraph r).IsWeaklyNegativeDefinite := by
  refine ⟨?_, fun x hx hx0 => ?_⟩
  · intro h
    have := congrArg Matrix.det (linkingMatrix_mul_twinInverse r)
    simp [Matrix.det_mul, h] at this
  · have h : ∀ v : Fin 8, v ≠ 0 → v ≠ 1 → v ≠ 4 → x v = 0 := fun v h0 h1 h4 => by
      refine hx v ?_
      rw [degree_twinGraph]
      revert v
      decide
    have h2 := h 2 (by decide) (by decide) (by decide)
    have h3 := h 3 (by decide) (by decide) (by decide)
    have h5 := h 5 (by decide) (by decide) (by decide)
    have h6 := h 6 (by decide) (by decide) (by decide)
    have h7 := h 7 (by decide) (by decide) (by decide)
    have hr' : (1 : ℚ) ≤ r := by exact_mod_cast hr
    have hq : dotProduct x (((twinInverse r).map (Int.cast : ℤ → ℚ)).mulVec x) =
        -(r * (x 0 + 6 * x 1 + 6 * x 4) ^ 2 + 6 * x 1 ^ 2 + 6 * x 4 ^ 2) := by
      simp [dotProduct, mulVec, twinInverse, Fin.sum_univ_succ, h2, h3, h5, h6, h7]
      ring
    rw [inv_map_linkingMatrix_twinGraph, hq, neg_lt_zero]
    have hS := mul_le_mul_of_nonneg_right hr' (sq_nonneg (x 0 + 6 * x 1 + 6 * x 4))
    by_contra hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 4)]
    have h4 : x 4 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 4)]
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 4)]
    exact hx0 (funext fun v => by fin_cases v <;> assumption)

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
