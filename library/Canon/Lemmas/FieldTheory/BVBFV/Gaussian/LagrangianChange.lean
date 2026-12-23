/-
Two Lagrangians of a fibre integral give exponents which differ by an exact change.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BilinearSum
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExpansion

/-!
# A change of the Lagrangian of a fibre integral

Let the image of `Φ` lie in the kernel of the residual part of a quadratic solution.  A vector `e'`
of a second Lagrangian is a combination `∑ C eₐ + ∑ Γ uₐ` of the first one and of the representing
vectors, so its source is the combination of the sources `Kₐ` and of their boundary derivatives.
The matrices of the two quadratic forms are then related by `C`, and the difference of
`∑ q⁻¹ K K` for the two Lagrangians is the boundary derivative of `∑ Γ q'⁻¹ K K'`.

## Main results

* `BVBFV.IsSolution.isExactChange_smul_fibreExponent_sub`
-/

open scoped Manifold ContDiff
open Module Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The sign of a degree with itself. -/
theorem koszulSign_self {R : Type*} [CommRing R] (a : ℤ) :
    koszulSign R a a = koszulSign R (-1) a := by
  simp only [koszulSign]
  rw [Int.negOnePow_eq_iff _ _ |>.2 (show Even (a * a - -1 * a) by
    rw [show a * a - -1 * a = a * (a + 1) by ring]
    exact Int.even_mul_succ_self a)]

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {n : ℕ} {P : PolarisedManifold n}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L L' : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {m m' : ℕ} {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g}
  {v v' : GradedBasis V}

variable (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)))
  (hL' : IsLagrangianIn b L' (orthogonal b fun g => LinearMap.range (Φ g))) (hħ : ħ ≠ 0)
  (h : IsSolution b ħ S)
  (hres : ∀ g k (x : V g) (y : V k),
    S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
      Complex.I / ħ * (Q g k x y : ℂ))
  (hker : ∀ g k (z : V₀ g) (y : V k),
    S [leftPoint (boundaryFields P) (Φ g z), leftPoint (boundaryFields P) y] = 0)
  (had : IsAdapted b Φ L u e f v) (had' : IsAdapted b Φ L' u' e' f' v')
  {q : Matrix (Fin m) (Fin m) ℝ} (hdet : q.det ≠ 0)
  (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2)
  {q' : Matrix (Fin m') (Fin m') ℝ} (hdet' : q'.det ≠ 0)
  (hq' : ∀ r s, q' r s = Q (e' r).1 (e' s).1 (e' r).2 (e' s).2)

include hb hħ h in
/-- Residual vectors pair to zero with the representing vectors. -/
theorem IsSolution.apply_representing (w : ∀ r, V ((e r).1 - 1))
    (hw : ∀ r (j : ℤ) (z : V j),
      S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) z] =
        Complex.I / ħ * (b j ((e r).1 - 1) z (w r) : ℂ)) (r : Fin m) {g : ℤ} (z : V g) :
    S [leftPoint (boundaryFields P) (w r), leftPoint (boundaryFields P) z] = 0 ∧
      S [leftPoint (boundaryFields P) z, leftPoint (boundaryFields P) (w r)] = 0 := by
  have h0 := h.sum_derivative_eq hb hħ (hw r) (leftPoint (boundaryFields P) z)
  rw [show (boundaryDerivative (V := V) P).apply (leftPoint (boundaryFields P) z) = [] from rfl,
    List.map_nil, List.sum_nil] at h0
  have h1 : S [leftPoint (boundaryFields P) (w r), leftPoint (boundaryFields P) z] = 0 :=
    (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ (by norm_num))
  exact ⟨h1, by
    rw [show S [leftPoint (boundaryFields P) z, leftPoint (boundaryFields P) (w r)] = _ from
      h.mem.2.2 [] [] _ _]
    exact mul_eq_zero_of_right _ h1⟩

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq in
/-- **The vectors of a second Lagrangian** in the first one and the representing vectors. -/
theorem IsAdapted.exists_lagrangian_expansion (w : ∀ r, V ((e r).1 - 1))
    (hw : ∀ r (j : ℤ) (z : V j),
      S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) z] =
        Complex.I / ħ * (b j ((e r).1 - 1) z (w r) : ℂ)) (r : Fin m') (G : ∀ j, V j →ₗ[ℝ] ℂ) :
    G (e' r).1 (e' r).2 =
      (∑ a, ((q⁻¹ * Matrix.of fun t r => Q (e t).1 (e' r).1 (e t).2 (e' r).2) a r : ℂ) *
        G (e a).1 (e a).2) +
      ∑ a, (((q⁻¹)ᵀ * Matrix.of fun t r => b (e t).1 (e' r).1 (e t).2 (e' r).2) a r : ℂ) *
        G ((e a).1 - 1) (w a) := by
  classical
  have hne : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hqS : ∀ r s, S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (e s).2] =
      Complex.I / ħ * (q r s : ℂ) := fun r s => by rw [hq, hres]
  obtain ⟨z₀, α, hexp⟩ := had.exists_expansion hb hL hħ h.degree hdet hqS w hw (e' r).2
  -- the component in the image vanishes
  have horth : ∀ {L : ∀ g, Submodule ℝ (V g)},
      IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)) →
      ∀ g, ∀ x ∈ L g, ∀ k z, b g k x (Φ k z) = 0 := fun hL g x hx k z => by
    rw [← (hL g).2] at hx
    exact mem_orthogonal_iff.1 (Submodule.mem_inf.1 hx).2 k _ ⟨z, rfl⟩
  have hwΦ : ∀ a k (y : V₀ k), b k ((e a).1 - 1) (Φ k y) (w a) = 0 := fun a k y => by
    have h1 := hw a k (Φ k y)
    rw [show S [leftPoint (boundaryFields P) (e a).2, leftPoint (boundaryFields P) (Φ k y)] = 0 by
      rw [show S [leftPoint (boundaryFields P) (e a).2, leftPoint (boundaryFields P) (Φ k y)] = _
        from h.mem.2.2 [] [] _ _]
      exact mul_eq_zero_of_right _ (hker k _ y _)] at h1
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hne)
  have hz₀ : z₀ = 0 := hb₀.2.2.2.2 _ z₀ fun k y => by
    have h1 := hexp fun j => (Algebra.linearMap ℝ ℂ).comp ((b j k).flip (Φ k y))
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.linearMap_apply,
      horth hL' _ _ (had'.mem r), horth hL _ _ (had.mem _), map_zero, mul_zero,
      Finset.sum_const_zero, add_zero, hΦ] at h1
    rw [Finset.sum_eq_zero fun a _ => by
      rw [hb.2.2.2.1 ((e a).1 - 1) k, hwΦ, map_zero, mul_zero], add_zero] at h1
    exact Complex.ofReal_eq_zero.1 h1.symm
  subst hz₀
  -- the coefficients on the Lagrangian
  set Pm : Matrix (Fin m) (Fin m') ℝ :=
    Matrix.of fun t r => Q (e t).1 (e' r).1 (e t).2 (e' r).2 with hPm
  have hα : α = fun a => (q⁻¹ * Pm) a r := by
    have h1 : q *ᵥ α = fun t => Pm t r := funext fun t => by
      have h2 := hexp fun j => entryRight h.mem (leftPoint (boundaryFields P) (e t).2) j
      change S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (e' r).2] =
        entryRight h.mem (leftPoint (boundaryFields P) (e t).2) _ (Φ _ 0) +
          ∑ a, (α a : ℂ) *
            S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (e a).2] +
          ∑ a, ((∑ t, b (e t).1 _ (e t).2 (e' r).2 * q⁻¹ t a : ℝ) : ℂ) *
            S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (w a)] at h2
      simp only [(h.apply_representing hb hħ w hw _ _).2, hqS, hres, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add] at h2
      have h3 : (Complex.I / ħ) * ((∑ a, q t a * α a : ℝ) : ℂ) =
          Complex.I / ħ * (Pm t r : ℂ) := by
        rw [hPm, Matrix.of_apply, h2, Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by push_cast; ring
      exact Complex.ofReal_injective (mul_left_cancel₀ hne h3)
    calc α = (q⁻¹ * q) *ᵥ α := by
          rw [Matrix.nonsing_inv_mul q (Ne.isUnit hdet), Matrix.one_mulVec]
      _ = q⁻¹ *ᵥ fun t => Pm t r := by rw [← Matrix.mulVec_mulVec, h1]
      _ = _ := rfl
  rw [hexp G, map_zero, map_zero, zero_add, hα]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_comm (b _ _ _ _)]

include hb hb₀ hΦ hL hL' hħ h hres hker had had' hdet hq hdet' hq' in
/-- **Two Lagrangians give exponents differing by an exact change**, and so do the multiples of
their difference. -/
theorem IsSolution.isExactChange_smul_fibreExponent_sub (c : ℂ) :
    IsExactChange b₀ ħ (BVBFV.fibreExponent S Φ e' q' ħ)
      (c • (BVBFV.fibreExponent S Φ e q ħ - BVBFV.fibreExponent S Φ e' q' ħ)) := by
  classical
  have hne : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hqS : ∀ r s, S [leftPoint (boundaryFields P) (e r).2, leftPoint (boundaryFields P) (e s).2] =
      Complex.I / ħ * (q r s : ℂ) := fun r s => by rw [hq, hres]
  have hqS' : ∀ r s,
      S [leftPoint (boundaryFields P) (e' r).2, leftPoint (boundaryFields P) (e' s).2] =
        Complex.I / ħ * (q' r s : ℂ) := fun r s => by rw [hq', hres]
  have hQdeg : ∀ g k (x : V g) (y : V k), Q g k x y ≠ 0 → g + k = 0 := fun g k x y hne' => by
    by_contra h0
    have h1 := hres g k x y
    rw [apply_pair_of_hasDegree h.degree x y h0] at h1
    exact hne' (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hne))
  have hbdeg : ∀ g k (x : V g) (y : V k), b g k x y ≠ 0 → g + k = -1 := fun g k x y hne' => by
    by_contra h0
    exact hne' (by rw [hb.2.2.1 g k h0]; rfl)
  choose w hw using fun r => hb.exists_representing h.degree hres (e r).2
  choose w' hw' using fun r => hb.exists_representing h.degree hres (e' r).2
  have hexp := had.exists_lagrangian_expansion hb hb₀ hΦ hL hL' hħ h hres hker had' hdet hq w hw
  have hexp' :=
    had'.exists_lagrangian_expansion hb hb₀ hΦ hL' hL hħ h hres hker had hdet' hq' w' hw'
  set Pm : Matrix (Fin m) (Fin m') ℝ :=
    Matrix.of fun t r => Q (e t).1 (e' r).1 (e t).2 (e' r).2 with hPm
  set Pm' : Matrix (Fin m') (Fin m) ℝ :=
    Matrix.of fun r t => Q (e' r).1 (e t).1 (e' r).2 (e t).2 with hPm'
  set N : Matrix (Fin m) (Fin m') ℝ :=
    Matrix.of fun t r => b (e t).1 (e' r).1 (e t).2 (e' r).2 with hN
  set N' : Matrix (Fin m') (Fin m) ℝ :=
    Matrix.of fun r t => b (e' r).1 (e t).1 (e' r).2 (e t).2 with hN'
  set C := q⁻¹ * Pm with hC
  set C' := q'⁻¹ * Pm' with hC'
  set Γ := (q⁻¹)ᵀ * N with hΓ
  set Γ' := (q'⁻¹)ᵀ * N' with hΓ'
  have hu := (h.apply_representing hb hħ w hw)
  have hu' := (h.apply_representing hb hħ w' hw')
  -- relations of the matrices
  have hP' : Pm' = Cᵀ * q := by
    ext r t
    have h1 := hexp r fun j => entryLeft h.mem (leftPoint (boundaryFields P) (e t).2) j
    change S [leftPoint (boundaryFields P) (e' r).2, leftPoint (boundaryFields P) (e t).2] =
      (∑ a, (C a r : ℂ) *
        S [leftPoint (boundaryFields P) (e a).2, leftPoint (boundaryFields P) (e t).2]) +
      ∑ a, (Γ a r : ℂ) *
        S [leftPoint (boundaryFields P) (w a), leftPoint (boundaryFields P) (e t).2] at h1
    simp only [(hu _ _).1, hqS, mul_zero, Finset.sum_const_zero, add_zero, hres] at h1
    refine Complex.ofReal_injective (mul_left_cancel₀ hne ?_)
    rw [hPm', Matrix.of_apply, h1, Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply]; push_cast; ring
  have hqq : q = C'ᵀ * Pm' := by
    ext t s
    have h1 := hexp' t fun j => entryLeft h.mem (leftPoint (boundaryFields P) (e s).2) j
    change S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (e s).2] =
      (∑ a, (C' a t : ℂ) *
        S [leftPoint (boundaryFields P) (e' a).2, leftPoint (boundaryFields P) (e s).2]) +
      ∑ a, (Γ' a t : ℂ) *
        S [leftPoint (boundaryFields P) (w' a), leftPoint (boundaryFields P) (e s).2] at h1
    simp only [(hu' _ _).1, mul_zero, Finset.sum_const_zero, add_zero, hres] at h1
    refine Complex.ofReal_injective (mul_left_cancel₀ hne ?_)
    rw [hq, h1, Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.transpose_apply, hPm', Matrix.of_apply]; push_cast; ring
  have hP : Pm = C'ᵀ * q' := by
    ext t r
    have h1 := hexp' t fun j => entryLeft h.mem (leftPoint (boundaryFields P) (e' r).2) j
    change S [leftPoint (boundaryFields P) (e t).2, leftPoint (boundaryFields P) (e' r).2] =
      (∑ a, (C' a t : ℂ) *
        S [leftPoint (boundaryFields P) (e' a).2, leftPoint (boundaryFields P) (e' r).2]) +
      ∑ a, (Γ' a t : ℂ) *
        S [leftPoint (boundaryFields P) (w' a), leftPoint (boundaryFields P) (e' r).2] at h1
    simp only [(hu' _ _).1, hqS', mul_zero, Finset.sum_const_zero, add_zero, hres] at h1
    refine Complex.ofReal_injective (mul_left_cancel₀ hne ?_)
    rw [hPm, Matrix.of_apply, h1, Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply]; push_cast; ring
  have hone : C'ᵀ * Cᵀ = 1 :=
    calc C'ᵀ * Cᵀ = C'ᵀ * Cᵀ * (q * q⁻¹) := by
          rw [Matrix.mul_nonsing_inv q (Ne.isUnit hdet), Matrix.mul_one]
      _ = C'ᵀ * (Cᵀ * q) * q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hP', ← hqq, Matrix.mul_nonsing_inv q (Ne.isUnit hdet)]
  have hCq : C * q'⁻¹ = q⁻¹ * C'ᵀ := by
    rw [hC, hP, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv q' (Ne.isUnit hdet'),
      Matrix.mul_one]
  have hτ : C * (q'⁻¹)ᵀ * Cᵀ = (q⁻¹)ᵀ := by
    have h1 : C * q'⁻¹ * Cᵀ = q⁻¹ := by rw [hCq, Matrix.mul_assoc, hone, Matrix.mul_one]
    conv_rhs => rw [← h1]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  -- `N C'` is antisymmetric
  have hN₁ : N = Γ'ᵀ * q' := by
    ext c r
    have h1 := hexp' c fun j => (Algebra.linearMap ℝ ℂ).comp (b (e' r).1 j (e' r).2)
    have hiso : ∀ s, b (e' r).1 (e' s).1 (e' r).2 (e' s).2 = 0 := fun s => by
      have hx := had'.mem r
      rw [← (hL' _).2] at hx
      exact mem_orthogonal_iff.1 (Submodule.mem_inf.1 hx).1 _ _ (had'.mem s)
    have hbw : ∀ s, b (e' r).1 ((e' s).1 - 1) (e' r).2 (w' s) = q' s r := fun s => by
      have h2 := hw' s _ (e' r).2
      rw [hqS'] at h2
      exact_mod_cast (mul_left_cancel₀ hne h2).symm
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hiso, hbw, map_zero, mul_zero,
      Finset.sum_const_zero, zero_add, Complex.coe_algebraMap] at h1
    rw [hN, Matrix.of_apply, hb.2.2.2.1, Matrix.mul_apply]
    exact_mod_cast h1
  have hN₂ : ∀ r c, b ((e' r).1 - 1) (e c).1 (w' r) (e c).2 = (q' * C') r c := fun r c => by
    have h1 := hexp' c fun j => (Algebra.linearMap ℝ ℂ).comp (b ((e' r).1 - 1) j (w' r))
    have h2 : ∀ s, b ((e' r).1 - 1) ((e' s).1 - 1) (w' r) (w' s) = 0 := fun s => by
      have h3 := hw' s _ (w' r)
      rw [(hu' r (e' s).2).2] at h3
      exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hne)
    have h4 : ∀ s, b ((e' r).1 - 1) (e' s).1 (w' r) (e' s).2 = q' r s := fun s => by
      have h5 := hw' r _ (e' s).2
      rw [hqS'] at h5
      rw [hb.2.2.2.1]
      exact_mod_cast (mul_left_cancel₀ hne h5).symm
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, h2, h4, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero, Complex.coe_algebraMap] at h1
    rw [Matrix.mul_apply]
    have h6 : ((b ((e' r).1 - 1) (e c).1 (w' r) (e c).2 : ℝ) : ℂ) =
        ((∑ s, q' r s * C' s c : ℝ) : ℂ) := by
      rw [h1]; push_cast; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    exact_mod_cast h6
  have hanti : (N * C')ᵀ = -(N * C') := by
    ext c t
    have h1 := hexp' c fun j => (Algebra.linearMap ℝ ℂ).comp ((b j (e t).1).flip (e t).2)
    have hiso : b (e c).1 (e t).1 (e c).2 (e t).2 = 0 := by
      have hx := had.mem c
      rw [← (hL _).2] at hx
      exact mem_orthogonal_iff.1 (Submodule.mem_inf.1 hx).1 _ _ (had.mem t)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.linearMap_apply, hiso, hN₂,
      map_zero, Complex.coe_algebraMap] at h1
    have h2 : (0 : ℝ) = (∑ r, C' r c * N t r) + ∑ r, Γ' r c * (q' * C') r t := by
      have e1 : ∀ r, b (e' r).1 (e t).1 (e' r).2 (e t).2 = N t r := fun r => by
        rw [hN, Matrix.of_apply, hb.2.2.2.1]
      simp only [e1] at h1
      exact_mod_cast h1
    have e2 : (N * C') c t = ∑ r, Γ' r c * (q' * C') r t := by
      rw [hN₁, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ => rfl
    have e3 : (N * C') t c = ∑ r, C' r c * N t r := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination e2 + e3 - h2
  -- degrees
  have hqd : ∀ r s, q r s ≠ 0 → (e r).1 + (e s).1 = 0 := fun r s hrs =>
    hQdeg _ _ _ _ (hq r s ▸ hrs)
  have hqd' : ∀ r s, q' r s ≠ 0 → (e' r).1 + (e' s).1 = 0 := fun r s hrs =>
    hQdeg _ _ _ _ (hq' r s ▸ hrs)
  have hCdeg : ∀ a r, C a r ≠ 0 → (e a).1 = (e' r).1 := fun a r hne' => by
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [hC, Matrix.mul_apply] at hne')
    have h1 := degree_add_eq_zero_of_inv_ne_zero hdet hqd (left_ne_zero_of_mul ht)
    have h2 := hQdeg _ _ _ _ (right_ne_zero_of_mul ht)
    omega
  have hΓdeg : ∀ a r, Γ a r ≠ 0 → (e a).1 = (e' r).1 + 1 := fun a r hne' => by
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [hΓ, Matrix.mul_apply] at hne')
    have h1 := degree_add_eq_zero_of_inv_ne_zero hdet hqd (left_ne_zero_of_mul ht)
    have h2 := hbdeg _ _ _ _ (right_ne_zero_of_mul ht)
    omega
  have hNdeg : ∀ t c, (N * C') t c ≠ 0 → (e t).1 + (e c).1 = -1 := fun t c hne' => by
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at hne')
    have h1 := hbdeg _ _ _ _ (left_ne_zero_of_mul hr)
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ s, q'⁻¹ r s * Pm' s c ≠ 0 from right_ne_zero_of_mul hr)
    have h2 := degree_add_eq_zero_of_inv_ne_zero hdet' hqd' (left_ne_zero_of_mul hs)
    have h3 := hQdeg _ _ _ _ (right_ne_zero_of_mul hs)
    omega
  have hsym : ∀ r s, q⁻¹ s r = koszulSign ℝ (e r).1 (e s).1 * q⁻¹ r s :=
    inv_apply_symm (deg := fun t => (e t).1) hdet
      (fun a c => fibreMatrix_even h.degree hħ hqS a c)
      (fun a c => fibreMatrix_symm h.mem hħ hqS a c)
  have hsym' : ∀ r s, q'⁻¹ s r = koszulSign ℝ (e' r).1 (e' s).1 * q'⁻¹ r s :=
    inv_apply_symm (deg := fun t => (e' t).1) hdet'
      (fun a c => fibreMatrix_even h.degree hħ hqS' a c)
      (fun a c => fibreMatrix_symm h.mem hħ hqS' a c)
  -- the mixed matrix is symmetric
  set σ : Fin m → ℝ := fun a => koszulSign ℝ (-1) (e a).1
  set Z := (q'⁻¹)ᵀ with hZ
  set M := Γ * Z * Cᵀ with hM
  have hM' : M = (-(q⁻¹ * (N * C') * q⁻¹))ᵀ :=
    calc M = (C * q'⁻¹ * Γᵀ)ᵀ := by
          simp only [hM, hZ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (q⁻¹ * (C'ᵀ * Nᵀ) * q⁻¹)ᵀ := by
          rw [hCq, hΓ]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.transpose_mul, hanti, Matrix.mul_neg, Matrix.neg_mul]
  have hMsymm : ∀ a c, M a c = M c a := by
    have key : ∀ a c, (q⁻¹ * (N * C') * q⁻¹) a c = (q⁻¹ * (N * C') * q⁻¹) c a := fun a c => by
      simp only [Matrix.mul_apply (M := q⁻¹ * (N * C')), Matrix.mul_apply (M := q⁻¹),
        Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have h1 := congrFun (congrFun hanti j) i
      rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
      by_cases h0 : (N * C') i j = 0
      · have : (N * C') j i = 0 := by linarith
        simp [h0, this]
      rw [hsym c j, hsym i a]
      by_cases h2 : q⁻¹ c j = 0
      · simp [h2]
      by_cases h3 : q⁻¹ i a = 0
      · simp [h3]
      have e1 := degree_add_eq_zero_of_inv_ne_zero hdet hqd h2
      have e2 := degree_add_eq_zero_of_inv_ne_zero hdet hqd h3
      have e3 := hNdeg _ _ h0
      have hs : koszulSign ℝ (e c).1 (e j).1 * koszulSign ℝ (e i).1 (e a).1 = -1 := by
        rw [show (e c).1 = -(e j).1 by omega, show (e a).1 = -(e i).1 by omega,
          koszulSign_comm (e i).1]
        have hx : ∀ x : ℤ, koszulSign ℝ (-x) x = koszulSign ℝ (-1) x := fun x => by
          rw [← koszulSign_self]
          simp [koszulSign, neg_mul, Int.negOnePow_neg]
        rw [hx, hx, ← koszulSign_add_right, show (e j).1 + (e i).1 = -1 by omega]
        simp [koszulSign]
      linear_combination (q⁻¹ c j * q⁻¹ i a * (N * C') i j) * hs -
        (q⁻¹ c j * q⁻¹ i a) * h1
    intro a c
    rw [hM', Matrix.transpose_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.neg_apply,
      key]
  -- the sources
  set D := boundaryDerivative (V := V₀) P
  set K : Fin m → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ :=
    fun a => sourceFunctional S Φ (e a).2
  set K' : Fin m' → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields P)).Point → ℂ :=
    fun r => sourceFunctional S Φ (e' r).2
  set DK := fun a => derivation D (K a)
  set ν : ℂ := (-1) ^ n
  have hν : ν * ν = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
  have hK1 : ∀ a l, l.length ≠ 1 → K a l = 0 := fun a l hl =>
    sourceFunctional_of_length h.length _ l hl
  have hK' : K' = (fun r => ∑ a, (C a r : ℂ) • K a) + ν • fun r => ∑ a, (Γ a r : ℂ) • DK a := by
    funext r l
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, DK]
    by_cases hl : l.length = 1
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl
      have hD : ∀ a, derivation D (K a) [y] =
          ν * S [leftPoint (boundaryFields P) (w a), fibrePoint Φ y] := fun a => by
        rw [← h.sum_derivative_eq hb hħ (hw a), boundaryDerivative_apply_fibrePoint,
          List.map_map, derivation_cons, derivation_nil, mul_zero, add_zero]
        rfl
      refine ((hexp r fun j => entryLeft h.mem (fibrePoint Φ y) j).trans ?_)
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hD]
      show _ * S [leftPoint (boundaryFields P) (w a), fibrePoint Φ y] = _
      linear_combination (-((Γ a r : ℂ) * S [leftPoint (boundaryFields P) (w a), fibrePoint Φ y])) *
        hν
    · simp [sourceFunctional_of_length h.length _ l hl, hK1 _ l hl,
        derivation_eq_zero_of_length D (hK1 _) l hl, K']
  have hdd : ∀ a, derivation D (DK a) = 0 := fun a =>
    derivation_boundaryDerivative_derivation P (sourceFunctional_mem (Φ := Φ) h.mem (e a).2)
  have hDK' : (fun r => derivation D (K' r)) = fun r => ∑ a, (C a r : ℂ) • DK a := by
    funext r
    rw [hK']
    show derivationHom D (∑ a, (C a r : ℂ) • K a + ν • ∑ a, (Γ a r : ℂ) • DK a) = _
    simp only [map_add, map_smul, map_sum]
    rw [show ∑ a, (Γ a r : ℂ) • derivationHom D (DK a) = 0 from Finset.sum_eq_zero fun a _ => by
      rw [show derivationHom D (DK a) = 0 from hdd a, smul_zero], smul_zero, add_zero]
    rfl
  have htw : (fun a => twist (-1) (K a)) = fun a => (σ a : ℂ) • K a := funext fun a => by
    rw [twist_of_hasDegree (hasDegree_sourceFunctional h.degree (e a).2)]
    simp [σ, koszulSign, neg_mul, Int.negOnePow_neg]
    rfl
  have hswap : bilinearSum M DK K = bilinearSum (Matrix.of fun a c => σ a * M c a) K DK := by
    simp only [bilinearSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : M c a = 0
    · simp [h0]
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ s, (Γ * Z) c s * Cᵀ s a ≠ 0 by rwa [hM, Matrix.mul_apply] at h0)
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ r, Γ c r * Z r s ≠ 0 from left_ne_zero_of_mul hs)
    have h1 := hΓdeg _ _ (left_ne_zero_of_mul hr)
    have h2 := degree_add_eq_zero_of_inv_ne_zero hdet' hqd'
      (show q'⁻¹ s r ≠ 0 from right_ne_zero_of_mul hr)
    have h3 := hCdeg a s (right_ne_zero_of_mul hs)
    have hd : HasDegree (-(e c).1 - -1) (DK c) :=
      hasDegree_derivation D (hasDegree_sourceFunctional h.degree (e c).2)
    rw [mul_comm_of_twist (twist_of_hasDegree hd),
      twist_of_hasDegree (hasDegree_sourceFunctional h.degree (e a).2), smul_mul', smul_smul,
      show -(e c).1 - -1 = (e a).1 by omega]
    refine congrArg (· • _) ?_
    rw [Matrix.of_apply, Complex.ofReal_mul, mul_comm]
    refine congrArg (· * _) ?_
    show koszulSign ℂ (e a).1 (-(e a).1) = ((koszulSign ℝ (-1) (e a).1 : ℝ) : ℂ)
    rw [← koszulSign_self]
    simp [koszulSign, mul_neg, Int.negOnePow_neg]
  have hCZΓ : C * Z * Γᵀ = Matrix.of fun a c => σ a * M c a := by
    ext a c
    simp only [hM, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [hZ, Matrix.transpose_apply]
    by_cases hCr : C a r = 0
    · simp [hCr]
    rw [hsym' r s]
    by_cases hq0 : q'⁻¹ r s = 0
    · simp [hq0]
    have h1 := degree_add_eq_zero_of_inv_ne_zero hdet' hqd' hq0
    have h2 := hCdeg a r hCr
    rw [show koszulSign ℝ (e' r).1 (e' s).1 = σ a by
      show _ = koszulSign ℝ (-1) (e a).1
      rw [show (e' s).1 = -(e a).1 by omega, ← h2, ← koszulSign_self]
      simp [koszulSign, mul_neg, Int.negOnePow_neg]]
    ring
  have hdiag : Matrix.diagonal σ * (Γ * Z) * Cᵀ = Matrix.of fun a c => σ a * M c a := by
    ext a c
    rw [Matrix.mul_assoc, ← hM, Matrix.diagonal_mul, Matrix.of_apply, hMsymm a c]
  -- the identity
  set X := bilinearSum (Γ * Z) K K'
  have hX : bilinearSum Z K' K' - bilinearSum (q⁻¹)ᵀ K K = ν • derivation D X := by
    have hleft : derivation D X = bilinearSum M DK K + ν • bilinearSum (Γ * Z * Γᵀ) DK DK +
        bilinearSum M DK K := by
      rw [derivation_bilinearSum, hDK', htw]
      conv_lhs => arg 1; rw [hK']
      rw [bilinearSum_add_right, bilinearSum_smul_right, bilinearSum_comb_right,
        bilinearSum_comb_right, bilinearSum_comb_right,
        show (fun a => (σ a : ℂ) • K a) = fun r => ∑ a, ((Matrix.diagonal σ a r : ℝ) : ℂ) • K a from
          funext fun r => by
            rw [Finset.sum_eq_single r (fun a _ ha => by simp [Matrix.diagonal_apply_ne _ ha])
              (by simp)]
            simp,
        bilinearSum_comb_left, hswap, ← Matrix.mul_assoc, hdiag]
    rw [hleft, hK', bilinearSum_add_left, bilinearSum_add_right, bilinearSum_add_right,
      bilinearSum_smul_left, bilinearSum_smul_left, bilinearSum_smul_right, bilinearSum_smul_right]
    simp only [bilinearSum_comb_left, bilinearSum_comb_right]
    simp only [← Matrix.mul_assoc]
    rw [hτ, hCZΓ, ← hswap, ← hM, smul_add, smul_add, smul_smul]
    abel
  -- the exact change
  set c₀ : ℂ := -(Complex.I * ħ / 2) * ν
  have hU : BVBFV.fibreExponent S Φ e q ħ - BVBFV.fibreExponent S Φ e' q' ħ =
      derivation D (c₀ • X) := by
    have he : ∀ {k : ℕ} (E : Fin k → Σ g, V g) (T : Matrix (Fin k) (Fin k) ℝ),
        BVBFV.fibreExponent S Φ E T ħ = (fun l => S (l.map (fibrePoint Φ))) +
          (Complex.I * ħ / 2) • bilinearSum (T⁻¹)ᵀ (fun r => sourceFunctional S Φ (E r).2)
            (fun r => sourceFunctional S Φ (E r).2) := fun E T => rfl
    rw [he e q, he e' q', add_sub_add_left_eq_sub, ← smul_sub, derivation_smul, ← neg_sub,
      hX, smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring
  have hS' := h.fibreExponent hb hb₀ hΦ hL' hħ had' hdet' hqS'
  have hSe := h.fibreExponent hb hb₀ hΦ hL hħ had hdet hqS
  have hA : c₀ • X ∈ formalFunctionals _ ℂ := Submodule.smul_mem _ _ (bilinearSum_mem _
    (fun a => sourceFunctional_mem h.mem _) fun r => sourceFunctional_mem h.mem _)
  have hins : ∀ (g : ℤ) (z : V₀ g) {k : ℤ} (y : V k),
      insertion (leftPoint (boundaryFields P) z) (sourceFunctional S Φ y) = 0 := fun g z k y =>
    funext fun l => by
      rcases l with _ | ⟨x, l⟩
      · show S [leftPoint (boundaryFields P) y, leftPoint (boundaryFields P) (Φ g z)] = 0
        rw [show S [leftPoint (boundaryFields P) y, leftPoint (boundaryFields P) (Φ g z)] = _ from
          h.mem.2.2 [] [] _ _]
        exact mul_eq_zero_of_right _ (hker g k z y)
      · exact sourceFunctional_of_length h.length y _ (by simp)
  have hins2 : ∀ {k l : ℕ} (T : Matrix (Fin k) (Fin l) ℝ) (E : Fin k → Σ g, V g)
      (E' : Fin l → Σ g, V g) (g : ℤ) (z : V₀ g),
      insertion (leftPoint (boundaryFields P) z) (bilinearSum T
        (fun r => sourceFunctional S Φ (E r).2) fun r => sourceFunctional S Φ (E' r).2) = 0 :=
    fun T E E' g z => funext fun l => by
      simp only [bilinearSum, insertion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_cons,
        show ∀ y, insertion (leftPoint (boundaryFields P) z) (sourceFunctional S Φ (E y).2) = 0
          from fun y => hins g z _,
        show ∀ y, insertion (leftPoint (boundaryFields P) z) (sourceFunctional S Φ (E' y).2) = 0
          from fun y => hins g z _, zero_mul', mul_zero', Pi.zero_apply, mul_zero, add_zero,
        Finset.sum_const_zero]
  have hA0 : ∀ (g : ℤ) (z : V₀ g),
      insertion (leftPoint (boundaryFields P) z) (c₀ • X) = 0 := fun g z => funext fun l => by
    show c₀ * X _ = 0
    rw [show X (leftPoint (boundaryFields P) z :: l) = 0 from congrFun (hins2 _ e e' g z) l,
      mul_zero]
  have hX1 : HasDegree (-1) (c₀ • X) := by
    refine HasDegree.smul (fun l hl => ?_) _
    simp only [X, bilinearSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h0 : (Γ * Z) a s = 0
    · simp [h0]
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ r, Γ a r * Z r s ≠ 0 from h0)
    have h1 := hΓdeg _ _ (left_ne_zero_of_mul hr)
    have h2 := degree_add_eq_zero_of_inv_ne_zero hdet' hqd'
      (show q'⁻¹ s r ≠ 0 from right_ne_zero_of_mul hr)
    exact mul_eq_zero_of_right _ ((hasDegree_sourceFunctional h.degree _).mul
      (hasDegree_sourceFunctional h.degree _) l (by omega))
  have hXk : HasKernels (c₀ • X) := by
    refine HasKernels.smul ?_ _
    exact Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun a _ =>
      Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun s _ =>
        HasKernels.smul ((h.kernels.insertion (⟨⟨(e a).1⟩, (e a).2⟩ :
          (GradedSpace.ofDegrees V).Point)).comp_fibrePoint Φ |>.mul
          ((h.kernels.insertion (⟨⟨(e' s).1⟩, (e' s).2⟩ :
            (GradedSpace.ofDegrees V).Point)).comp_fibrePoint Φ)) _
  have hmem : BVBFV.fibreExponent S Φ e q ħ - BVBFV.fibreExponent S Φ e' q' ħ ∈
      closedBoundaryTerms P V₀ := by
    refine ⟨Submodule.sub_mem _ hSe.mem hS'.mem,
      fun l hl => by rw [Pi.sub_apply, hSe.length l hl, hS'.length l hl, sub_zero],
      fun l hl => by rw [Pi.sub_apply, hSe.degree l hl, hS'.degree l hl, sub_zero],
      fun g z => funext fun l => ?_, ?_, ?_⟩
    · show BVBFV.fibreExponent S Φ e q ħ _ - BVBFV.fibreExponent S Φ e' q' ħ _ = 0
      simp only [BVBFV.fibreExponent, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ r, ∑ s, (q⁻¹ s r : ℂ) • mul (sourceFunctional S Φ (e r).2)
          (sourceFunctional S Φ (e s).2)) (leftPoint (boundaryFields P) z :: l) = 0 from
            congrFun (hins2 (q⁻¹)ᵀ e e g z) l,
        show (∑ r, ∑ s, (q'⁻¹ s r : ℂ) • mul (sourceFunctional S Φ (e' r).2)
          (sourceFunctional S Φ (e' s).2)) (leftPoint (boundaryFields P) z :: l) = 0 from
            congrFun (hins2 (q'⁻¹)ᵀ e' e' g z) l]
      ring
    · rw [hU]
      exact derivation_boundaryDerivative_derivation P hA
    · rw [sub_eq_add_neg, ← neg_one_smul ℂ (BVBFV.fibreExponent S Φ e' q' ħ)]
      exact hSe.kernels.add (hS'.kernels.smul _)
  rw [hU, ← derivation_smul]
  refine IsExactChange.derivation hb₀ hħ hS' (Submodule.smul_mem _ c hA) (hX1.smul c)
    (fun g z => funext fun l => ?_) (hXk.smul c) ?_
  · show c * (c₀ • X) (leftPoint (boundaryFields P) z :: l) = 0
    rw [show (c₀ • X) (leftPoint (boundaryFields P) z :: l) = 0 from congrFun (hA0 g z) l, mul_zero]
  · rw [derivation_smul, ← hU]
    exact Submodule.smul_mem _ c hmem

end BVBFV
