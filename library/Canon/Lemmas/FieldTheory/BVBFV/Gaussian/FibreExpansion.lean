/-
Vectors in the fibre of a quadratic solution.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent

/-!
# Vectors in the fibre of a solution

Let `S` be a quadratic solution and `uᵣ` represent the derivative of `S` along the vector `eᵣ` of a
Lagrangian by the odd symplectic form.  The master equation says that the derivative of `S` along
`uᵣ` is the boundary derivative of that along `eᵣ`, and every residual vector is a sum of a vector
of the image, a vector of the Lagrangian and a combination of the `uᵣ`.

## Main results

* `BVBFV.IsSolution.sum_derivative_eq`: the master equation along a residual vector.
* `BVBFV.IsAdapted.exists_expansion`: the expansion of a residual vector.
-/

open scoped Manifold ContDiff
open Module Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- **The master equation along a residual vector**: if the derivative along `x` on residual fields
is `i/ħ b (·, u)`, then the boundary derivative of the derivative along `x` is, up to `(-1)ⁿ`, the
derivative along `u`. -/
theorem IsSolution.sum_derivative_eq (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S) {g k : ℤ} {x : V g} {u : V k}
    (hu : ∀ (j : ℤ) (v : V j), S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) v] =
      Complex.I / ħ * (b j k v u : ℂ))
    (y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    (((boundaryDerivative P).apply y).map fun z =>
        S [leftPoint (boundaryFields P) x, z]).sum =
      (-1) ^ n * S [leftPoint (boundaryFields P) u, y] := by
  have hφ : ∀ (j : ℤ) (v : V j),
      S [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) x] =
        koszulSign ℂ (-g) g * (Complex.I / ħ) * (b j k v u : ℂ) := fun j v => by
    rw [mul_assoc, ← hu, show S [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) x] =
      koszulSign ℂ j g * S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) v] from
        h.mem.2.2 [] [] _ _]
    by_cases hj : g + j = 0
    · rw [show koszulSign ℂ j g = koszulSign ℂ (-g) g by rw [show j = -g by omega]]
    · rw [apply_pair_of_hasDegree h.degree x v hj, mul_zero, mul_zero]
  have hm := (quantumOperator_exp_eq_zero_iff hb h.mem h.length h.degree).1 h.master
    (leftPoint (boundaryFields P) x) y
  have hP : derivativePairing b
      (fun _ v => S [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) x])
      (fun _ v => S [leftPoint (boundaryFields P) v, y]) =
        2 * (koszulSign ℂ (-g) g * (Complex.I / ħ) * S [leftPoint (boundaryFields P) u, y]) :=
    derivativePairing_pairing hb u _ hφ (entryLeft h.mem y)
  rw [quadraticMasterPair, hP, derivation_pair,
    show (boundaryDerivative (V := V) P).apply (leftPoint (boundaryFields P) x) = [] from rfl,
    show ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree
      (leftPoint (boundaryFields P) x).1 = g from rfl,
    show koszulSign ℂ (-1) g = koszulSign ℂ (-g) g by
      simp only [koszulSign]
      rw [Int.negOnePow_eq_iff _ _ |>.2 (show Even (-1 * g - -g * g) by
        rw [show -1 * g - -g * g = (g - 1) * g by ring, mul_comm]
        exact Int.even_mul_pred_self g)],
    List.map_nil, List.sum_nil, zero_add] at hm
  have hσ : koszulSign ℂ (-g) g * koszulSign ℂ (-g) g = 1 := koszulSign_mul_self _ _
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
  have hc : (ħ : ℂ) ^ 2 * (Complex.I / ħ) = Complex.I * ħ := by field_simp
  set Y := (((boundaryDerivative P).apply y).map fun z =>
    S [leftPoint (boundaryFields P) x, z]).sum
  change _ + boundaryCoeff n ħ * (koszulSign ℂ (-g) g * Y) = 0 at hm
  have hne : Complex.I * (ħ : ℂ) * koszulSign ℂ (-g) g ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hħ') fun h0 => by
      rw [h0, zero_mul] at hσ
      exact zero_ne_one hσ
  refine mul_left_cancel₀ hne ?_
  simp only [boundaryCoeff, pow_succ] at hm
  linear_combination (-(-1 : ℂ) ^ n) * hm +
    ((-1 : ℂ) ^ n * koszulSign ℂ (-g) g * S [leftPoint (boundaryFields P) u, y]) * hc -
    (Complex.I * (ħ : ℂ) * koszulSign ℂ (-g) g * Y) * hs

variable {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- The vectors which represent the derivatives along a family of residual vectors. -/
theorem IsOddSymplectic.exists_representing (hb : IsOddSymplectic b) (hdeg : HasDegree 0 S)
    {Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hres : ∀ g h (x : V g) (y : V h),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
        Complex.I / ħ * (Q g h x y : ℂ)) {g : ℤ} (x : V g) :
    ∃ w : V (g - 1), ∀ (j : ℤ) (z : V j),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) z] =
        Complex.I / ħ * (b j (g - 1) z w : ℂ) := by
  obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -g) (h := g - 1) (by ring) (Q g (-g) x)
  refine ⟨w, fun j z => ?_⟩
  by_cases hj : j = -g
  · subst hj
    rw [hres, hw]
  · rw [apply_pair_of_hasDegree hdeg _ _ (by omega), hb.2.2.1 _ _ (by omega)]
    simp

/-- **The expansion of a residual vector** in the image, the Lagrangian and the representing
vectors of the derivatives along it. -/
theorem IsAdapted.exists_expansion (had : IsAdapted b Φ L u e f v) (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
    (hdeg : HasDegree 0 S) {q : Matrix (Fin m) (Fin m) ℝ} (hdet : q.det ≠ 0)
    (hqS : ∀ r s, S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (e s).2] =
      Complex.I / ħ * (q r s : ℂ))
    (w : ∀ r, V ((e r).1 - 1))
    (hw : ∀ r (j : ℤ) (z : V j),
      S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) z] =
        Complex.I / ħ * (b j ((e r).1 - 1) z (w r) : ℂ)) {k : ℤ} (z : V k) :
    ∃ (z₀ : V₀ k) (α : Fin m → ℝ), ∀ G : ∀ j, V j →ₗ[ℝ] ℂ, G k z = G k (Φ k z₀) +
      ∑ r, (α r : ℂ) * G (e r).1 (e r).2 +
      ∑ r, ((∑ t, b (e t).1 k (e t).2 z * q⁻¹ t r : ℝ) : ℂ) * G ((e r).1 - 1) (w r) := by
  classical
  have hne : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hq : ∀ r s, q r s ≠ 0 → (e r).1 + (e s).1 = 0 := fun r s hrs => by
    by_contra h0
    have h := hqS r s
    rw [apply_pair_of_hasDegree hdeg _ _ h0] at h
    exact hrs (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hne))
  set γ : Fin m → ℝ := fun r => ∑ t, b (e t).1 k (e t).2 z * q⁻¹ t r with hγ
  have hγdeg : ∀ r, γ r ≠ 0 → (e r).1 - 1 = k := fun r hr => by
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have h1 := degree_add_eq_zero_of_inv_ne_zero hdet hq (right_ne_zero_of_mul ht)
    have h2 : (e t).1 + k = -1 := by
      by_contra h0
      exact left_ne_zero_of_mul ht (by rw [hb.2.2.1 _ _ h0]; rfl)
    omega
  have hwe : ∀ t r, b (e t).1 ((e r).1 - 1) (e t).2 (w r) = q r t := fun t r => by
    have h := hw r _ (e t).2
    rw [hqS] at h
    exact_mod_cast (mul_left_cancel₀ hne h).symm
  set d : V k := ∑ r, γ r • componentMap k ((e r).1 - 1) (w r)
  have hG : ∀ G : ∀ j, V j →ₗ[ℝ] ℂ,
      G k d = ∑ r, (γ r : ℂ) * G ((e r).1 - 1) (w r) := fun G => by
    simp only [d, map_sum, map_smul, Complex.real_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : γ r = 0
    · simp [hr]
    have key : ∀ j (y : V j), j = k → G k (componentMap k j y) = G j y := by
      rintro j y rfl
      simp
    rw [key _ _ (hγdeg r hr)]
  have hz : ∀ t, b (e t).1 k (e t).2 (z - d) = 0 := fun t => by
    have h1 : ∀ r, γ r * b (e t).1 k (e t).2 (componentMap k ((e r).1 - 1) (w r)) =
        γ r * q r t := fun r => by
      by_cases hr : γ r = 0
      · simp [hr]
      have key : ∀ j (y : V j), j = k →
          b (e t).1 k (e t).2 (componentMap k j y) = b (e t).1 j (e t).2 y := by
        rintro j y rfl
        simp
      rw [key _ _ (hγdeg r hr), hwe]
    have h2 : ∑ r, γ r * q r t = b (e t).1 k (e t).2 z := by
      have h := congrFun (Matrix.vecMul_vecMul (fun s => b (e s).1 k (e s).2 z) q⁻¹ q) t
      rw [Matrix.nonsing_inv_mul q (Ne.isUnit hdet), Matrix.vecMul_one] at h
      simpa [Matrix.vecMul, dotProduct, hγ] using h
    simp only [map_sub, d, map_sum, map_smul, smul_eq_mul, h1, h2, sub_self]
  obtain ⟨z₀, hz₀⟩ := had.exists_sub_mem hb hL hz
  refine ⟨z₀, fun r => b k (f r).1 (z - d - Φ k z₀) (f r).2, fun G => ?_⟩
  have h := had.linear_expansion G hz₀
  simp only [map_sub, Complex.real_smul] at h
  rw [← hG G]
  simp only [map_sub, LinearMap.sub_apply]
  linear_combination h

end BVBFV
