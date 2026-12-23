/-
The phase of the Gaussian integral of an acyclic quadratic form with a symmetry reversing it.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Normalisation

/-!
# The phase of the Gaussian integral

Let `D` be the differential of a quadratic form `Q`, of square zero, and let `J` reverse the sign
of `Q`.  On a Lagrangian on which `Q` is nondegenerate a vector orthogonal to it for `Q` is in
the radical, so `J` induces a congruence of the matrix of `Q` with its negative.  Its signature is
zero and the Gaussian integral has no phase, whatever the Lagrangian.

## Main results

* `BVBFV.pairing_eq_zero_of_orthogonal`
* `BVBFV.signature_evenBlock_eq_zero`
* `BVBFV.gaussianNormalisation_of_reversed`
-/

open Module Matrix

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {D : ∀ g k, V g →ₗ[ℝ] V k}
  {L W : ∀ g, Submodule ℝ (V g)}
  (hD : ∀ g h v w, b (g - 1) h (D g (g - 1) v) w = Q g h v w)
  (hsq : ∀ g k l v, D k l (D g k v) = 0)
  (hDW : ∀ g, ∀ v ∈ W g, D g (g - 1) v ∈ W (g - 1))
  (hL : IsLagrangianIn b L W)
  (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, Q g h v w = 0) → v = 0)

include hD hsq hDW hL hnd in
/-- A vector orthogonal to a nondegenerate Lagrangian for `Q` is in the radical. -/
theorem pairing_eq_zero_of_orthogonal {g : ℤ} {r : V g} (hr : r ∈ W g)
    (h0 : ∀ h, ∀ w ∈ L h, Q g h r w = 0) {h : ℤ} (w : V h) : Q g h r w = 0 := by
  have hmem : D g (g - 1) r ∈ L (g - 1) := by
    rw [← (hL (g - 1)).2]
    exact ⟨mem_orthogonal_iff.2 fun k x hx => (hD g k r x).trans (h0 k x hx), hDW g r hr⟩
  have hz : D g (g - 1) r = 0 := hnd _ _ hmem fun k x _ => by
    rw [← hD (g - 1) k, hsq, map_zero, LinearMap.zero_apply]
  rw [← hD, hz, map_zero, LinearMap.zero_apply]

variable {J : ∀ g, V g →ₗ[ℝ] V g} (hJW : ∀ g, ∀ v ∈ W g, J g v ∈ W g)
  (hJQ : ∀ g h, ∀ v ∈ W g, ∀ w ∈ W h, Q g h (J g v) (J h w) = -Q g h v w)
  (hQdeg : ∀ g h x y, Q g h x y ≠ 0 → g + h = 0)
  (hQsymm : ∀ g h x y, Q g h x y = koszulSign ℝ g h * Q h g y x)
  {m : ℕ} {e : Fin m → Σ g, V g} (hmem : ∀ r, (e r).2 ∈ L (e r).1)
  (hspan : ∀ k, Submodule.span ℝ {x : V k | ∃ r, e r = ⟨k, x⟩} = L k)
  (hdet : (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0)

include hD hsq hDW hL hnd hJW hJQ hQdeg hQsymm hmem hspan hdet in
/-- **The signature of a reversed quadratic form** on a nondegenerate Lagrangian is zero. -/
theorem signature_evenBlock_eq_zero :
    ((Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).submatrix
      (fun r : {r // Even (e r).1} => r.1) (fun r : {r // Even (e r).1} => r.1)).signature = 0 := by
  classical
  set q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2 with hq
  set q₀ := q.submatrix (fun r : {r // Even (e r).1} => r.1) (fun r : {r // Even (e r).1} => r.1)
    with hq₀
  have hpar : ∀ r s, q r s ≠ 0 → (e r).1 + (e s).1 = 0 := fun r s h => hQdeg _ _ _ _ h
  have hdet₀ : q₀.det ≠ 0 := by
    rw [twoBlockTriangular_det q (fun r => Even (e r).1) fun i hi j hj => by_contra fun h =>
      hi ((Int.even_add.1 (hpar i j h ▸ Even.zero)).2 hj)] at hdet
    exact left_ne_zero_of_mul (a := q₀.det) (by exact hdet)
  have hsymm : q₀.IsHermitian := by
    refine isHermitian_iff_isSymm.2 (Matrix.IsSymm.ext fun i j => ?_)
    show q j.1 i.1 = q i.1 j.1
    rw [hq, Matrix.of_apply, Matrix.of_apply, hQsymm, koszulSign,
      Int.negOnePow_even _ (j.2.mul_right _)]
    simp
  set M : Matrix {r // Even (e r).1} {r // Even (e r).1} ℝ := Matrix.of fun r s =>
    Q (e r.1).1 (e s.1).1 (J (e r.1).1 (e r.1).2) (e s.1).2 with hM
  set P : Matrix {r // Even (e r).1} {r // Even (e r).1} ℝ := Matrix.of fun t r =>
    if (e t.1).1 = (e r.1).1 then (M * q₀⁻¹) r t else 0 with hP
  have hPq : Pᵀ * q₀ = M := by
    ext r s
    rw [Matrix.mul_apply]
    by_cases hrs : (e r.1).1 + (e s.1).1 = 0
    · calc ∑ t, Pᵀ r t * q₀ t s = ∑ t, (M * q₀⁻¹) r t * q₀ t s := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : q₀ t s = 0
            · rw [ht, mul_zero, mul_zero]
            · rw [Matrix.transpose_apply, hP, Matrix.of_apply,
                if_pos (by have := hpar t.1 s.1 ht; omega)]
        _ = (M * q₀⁻¹ * q₀) r s := Matrix.mul_apply.symm
        _ = M r s := by rw [Matrix.nonsing_inv_mul_cancel_right _ _ (Ne.isUnit hdet₀)]
    · rw [show M r s = 0 from not_not.1 fun h => hrs (hQdeg _ _ _ _ h)]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : (e t.1).1 = (e r.1).1
      · rw [show q₀ t s = 0 from not_not.1 fun h => hrs (ht ▸ hpar t.1 s.1 h), mul_zero]
      · rw [Matrix.transpose_apply, hP, Matrix.of_apply, if_neg ht, zero_mul]
  -- the projection of `J e r` to the Lagrangian
  set l : ∀ r : {r // Even (e r).1}, V (e r.1).1 := fun r =>
    ∑ t : {r // Even (e r).1}, P t r • componentMap (e r.1).1 (e t.1).1 (e t.1).2 with hl
  have hlval : ∀ r {h : ℤ} (y : V h), Q (e r.1).1 h (l r) y =
      ∑ t, P t r * Q (e t.1).1 h (e t.1).2 y := fun r h y => by
    simp only [hl, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (e t.1).1 = (e r.1).1
    · rw [IsAdapted.pairing_componentMap (b := Q) (e t.1) ht y]
    · rw [show P t r = 0 by rw [hP, Matrix.of_apply, if_neg ht], zero_mul, zero_mul]
  have hlW : ∀ r, l r ∈ W (e r.1).1 := fun r =>
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (by
      by_cases ht : (e t.1).1 = (e r.1).1
      · have key : ∀ (k k' : ℤ) (x : V k), x ∈ W k → k = k' → componentMap k' k x ∈ W k' := by
          rintro k _ x hx rfl
          simpa using hx
        exact key _ _ _ ((hL _).1 (hmem t.1)) ht
      · rw [componentMap, dif_neg ht, LinearMap.zero_apply]
        exact Submodule.zero_mem _)
  have hrad : ∀ r {h : ℤ} (w : V h),
      Q (e r.1).1 h (J (e r.1).1 (e r.1).2 - l r) w = 0 := fun r {h} w => by
    refine pairing_eq_zero_of_orthogonal hD hsq hDW hL hnd
      (Submodule.sub_mem _ (hJW _ _ ((hL _).1 (hmem r.1))) (hlW r)) (fun k x hx => ?_) w
    rw [← hspan k] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs⟩ := hx
      have hk : k = (e s).1 := (congrArg Sigma.fst hs).symm
      subst hk
      obtain rfl : x = (e s).2 := (eq_of_heq (Sigma.mk.inj_iff.1 hs).2).symm
      by_cases hse : Even (e s).1
      · rw [map_sub, LinearMap.sub_apply, hlval, sub_eq_zero]
        exact (congrFun (congrFun hPq r) ⟨s, hse⟩).symm
      · exact not_not.1 fun h => hse (by
          have := hQdeg _ _ _ _ h
          have := r.2
          grind)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hcongr : Pᵀ * q₀ * P = -q₀ := by
    rw [hPq]
    ext r r'
    rw [Matrix.mul_apply, Matrix.neg_apply]
    have h1 : ∑ t, M r t * P t r' = Q (e r'.1).1 (e r.1).1 (l r') (J (e r.1).1 (e r.1).2) := by
      rw [hlval]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hM, Matrix.of_apply, hQsymm, koszulSign, Int.negOnePow_even _ (r.2.mul_right _)]
      simp [mul_comm]
    have h2 := hrad r' (J (e r.1).1 (e r.1).2)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
    rw [h1, ← h2, hJQ _ _ _ ((hL _).1 (hmem r'.1)) _ ((hL _).1 (hmem r.1)), neg_inj]
    exact (congrFun (congrFun hsymm r) r')
  have hPdet : P.det ≠ 0 := fun h => hdet₀ (by
    have h3 := congrArg Matrix.det hcongr
    rw [det_mul, h, mul_zero, det_neg, eq_comm, mul_eq_zero] at h3
    exact h3.resolve_left (pow_ne_zero _ (by norm_num)))
  have := Matrix.IsHermitian.signature_congr hsymm P hPdet.isUnit
  rw [hcongr, Matrix.signature_neg] at this
  omega

include hD hsq hDW hL hnd hJW hJQ hQdeg hQsymm hmem hspan hdet in
/-- **The Gaussian integral of a reversed quadratic form has no phase.** -/
theorem gaussianNormalisation_of_reversed (ħ : ℝ) :
    gaussianNormalisation (fun r => (e r).1)
        (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (e r).1} : ℂ) / 2) *
        ((Real.sqrt |((Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).submatrix
          (fun r : {r // Even (e r).1} => r.1) (fun r : {r // Even (e r).1} => r.1)).det|)⁻¹ : ℝ) *
        (Complex.I / ħ) ^ (Fintype.card {r // Odd (e r).1} / 2) *
        (Real.sqrt |((Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2).submatrix
          (fun r : {r // Odd (e r).1} => r.1) (fun r : {r // Odd (e r).1} => r.1)).det| : ℝ) := by
  rw [gaussianNormalisation,
    signature_evenBlock_eq_zero hD hsq hDW hL hnd hJW hJQ hQdeg hQsymm hmem hspan hdet]
  simp

end BVBFV
