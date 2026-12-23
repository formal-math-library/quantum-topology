import Canon.CobordismLow.Framed.Surface

/-!
# Interpolation through fresh coordinates of `ℓ²`

Two positions in `ℓ²` are joined through two copies of `ℓ²` inside `ℓ²`, on the odd and on the
positive even coordinates. The interpolation is linear in the pair of positions once its two
coefficients are fixed, so one lemma gives injectivity on points and on tangent vectors.

## Main definitions

* `CobordismLow.interpolate`: the interpolated position.
-/

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace CobordismLow

/-- The unit vectors of distinct coordinates are orthonormal. -/
theorem orthonormal_single_comp {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    Orthonormal ℝ fun i : ℕ ↦ (lp.single 2 (σ i) 1 : Ambient) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne (hσ.ne h), h]

/-- The isometry of `ℓ²` carrying the coordinate `k` to the coordinate `σ k`. -/
def placeCoords (σ : ℕ → ℕ) (hσ : Function.Injective σ) : Ambient →ₗᵢ[ℝ] Ambient :=
  (orthonormal_single_comp hσ).orthogonalFamily.linearIsometry

/-- The coordinates of a placed vector as sums. -/
theorem hasSum_placeCoords {σ : ℕ → ℕ} (hσ : Function.Injective σ) (j : ℕ) (v : Ambient) :
    HasSum (fun i ↦ v i * (if j = σ i then 1 else 0)) (placeCoords σ hσ v j) := by
  have h := ((orthonormal_single_comp hσ).orthogonalFamily.hasSum_linearIsometry v).mapL
    (innerSL ℝ (lp.single 2 j 1 : Ambient))
  have he : (fun i ↦ (innerSL ℝ) (lp.single 2 j 1 : Ambient)
      (LinearIsometry.toSpanSingleton ℝ Ambient
        ((orthonormal_single_comp hσ).1 i) (v i))) = fun i ↦ v i * (if j = σ i then 1 else 0) := by
    funext i
    rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right,
      lp.inner_single_left, lp.single_apply]
    rcases eq_or_ne j (σ i) with hji | hji
    · simp [hji]
    · simp [hji]
  rw [← he]
  simpa [placeCoords, lp.inner_single_left] using h

/-- A placed vector at a coordinate in the range. -/
theorem placeCoords_apply {σ : ℕ → ℕ} (hσ : Function.Injective σ) (k : ℕ) (v : Ambient) :
    placeCoords σ hσ v (σ k) = v k := by
  refine (hasSum_placeCoords hσ (σ k) v).unique ?_
  convert hasSum_single (f := fun i ↦ v i * (if σ k = σ i then 1 else 0)) k
    (fun i hi ↦ by simp [(hσ.ne hi).symm]) using 1
  simp

/-- A placed vector vanishes outside the range. -/
theorem placeCoords_apply_of_forall_ne {σ : ℕ → ℕ} (hσ : Function.Injective σ) {j : ℕ}
    (hj : ∀ i, σ i ≠ j) (v : Ambient) : placeCoords σ hσ v j = 0 := by
  refine (hasSum_placeCoords hσ j v).unique ?_
  convert hasSum_zero with i
  simp [(hj i).symm]

/-- The copy of `ℓ²` on the odd coordinates. -/
def oddCopy : Ambient →ₗᵢ[ℝ] Ambient :=
  placeCoords (fun k ↦ 2 * k + 1) fun _ _ h ↦ by simpa using h

/-- The copy of `ℓ²` on the positive even coordinates. -/
def evenCopy : Ambient →ₗᵢ[ℝ] Ambient :=
  placeCoords (fun k ↦ 2 * k + 2) fun _ _ h ↦ by simpa using h

/-- The coordinates of the odd copy. -/
theorem oddCopy_apply (v : Ambient) (j : ℕ) :
    oddCopy v j = if j % 2 = 1 then v (j / 2) else 0 := by
  split_ifs with h
  · conv_lhs => rw [show j = 2 * (j / 2) + 1 by omega]
    exact placeCoords_apply _ _ v
  · exact placeCoords_apply_of_forall_ne _ (fun i ↦ by omega) v

/-- The coordinates of the even copy. -/
theorem evenCopy_apply (v : Ambient) (j : ℕ) :
    evenCopy v j = if j % 2 = 0 ∧ 0 < j then v (j / 2 - 1) else 0 := by
  split_ifs with h
  · conv_lhs => rw [show j = 2 * (j / 2 - 1) + 2 by omega]
    exact placeCoords_apply _ _ v
  · exact placeCoords_apply_of_forall_ne _ (fun i ↦ by omega) v

/-- The position interpolating between `w` and `w'`: with `α` it passes into the two copies, with
`a` from `w` to `w'`. -/
def interpolate (α a : ℝ) (w w' : Ambient) : Ambient :=
  (1 - α) • ((1 - a) • w + a • w') + α • ((1 - a) • oddCopy w + a • evenCopy w')

/-- The interpolation is linear in the pair of positions. -/
theorem interpolate_sub (α a : ℝ) (w w' v v' : Ambient) :
    interpolate α a (w - v) (w' - v') = interpolate α a w w' - interpolate α a v v' := by
  simp only [interpolate, map_sub]
  module

/-- Outside the copies the interpolation starts at the first position. -/
@[simp]
theorem interpolate_zero_zero (w w' : Ambient) : interpolate 0 0 w w' = w := by
  simp [interpolate]

/-- Outside the copies the interpolation ends at the second position. -/
@[simp]
theorem interpolate_zero_one (w w' : Ambient) : interpolate 0 1 w w' = w' := by
  simp [interpolate]

/-- A spread vector vanishes only if the vector does. -/
theorem eq_zero_of_spread {α a : ℝ} {w : Ambient} (h : interpolate α a w w = 0) : w = 0 := by
  have hc : ∀ j, (1 - α) * w j + α * ((1 - a) * oddCopy w j + a * evenCopy w j) = 0 := fun j ↦ by
    have := congrArg (fun x : Ambient ↦ x j) h
    simp only [interpolate, ← add_smul, sub_add_cancel, one_smul] at this
    simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] using this
  refine lp.ext (funext fun j ↦ ?_)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    change w j = 0
    by_cases hα : α = 1
    · have h1 := hc (2 * j + 1)
      have h2 := hc (2 * j + 2)
      rw [oddCopy_apply, evenCopy_apply, if_pos (by omega), if_neg (by omega),
        show (2 * j + 1) / 2 = j by omega] at h1
      rw [oddCopy_apply, evenCopy_apply, if_neg (by omega), if_pos (by omega),
        show (2 * j + 2) / 2 - 1 = j by omega] at h2
      subst hα
      linarith
    · have h0 : oddCopy w j = 0 ∧ evenCopy w j = 0 := by
        constructor <;>
          simp only [oddCopy_apply, evenCopy_apply] <;> split_ifs with h' <;>
          first | rfl | exact ih _ (by omega)
      have := hc j
      rw [h0.1, h0.2] at this
      simpa [sub_ne_zero.2 (Ne.symm hα)] using this

/-- The interpolation with fixed coefficients determines one of the two vectors: at either end,
inside the copies, and where the two vectors are equal. -/
theorem eq_zero_or_eq_zero_of_interpolate {α a : ℝ} {w w' : Ambient}
    (h : interpolate α a w w' = 0) (hcase : a = 0 ∨ a = 1 ∨ α = 1 ∨ w' = w) :
    w = 0 ∨ w' = 0 := by
  rcases hcase with rfl | rfl | rfl | rfl
  · exact Or.inl (eq_zero_of_spread (α := α) (a := 0) (by simpa [interpolate] using h))
  · exact Or.inr (eq_zero_of_spread (α := α) (a := 1) (by simpa [interpolate] using h))
  · have hc : ∀ j, (1 - a) * oddCopy w j + a * evenCopy w' j = 0 := fun j ↦ by
      have := congrArg (fun x : Ambient ↦ x j) h
      simp only [interpolate, sub_self, zero_smul, zero_add, one_smul] at this
      simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_zero, Pi.zero_apply] using this
    by_cases ha : a = 1
    · subst ha
      refine Or.inr (lp.ext (funext fun k ↦ ?_))
      simpa [evenCopy_apply, show (2 * k + 2) / 2 - 1 = k by omega] using hc (2 * k + 2)
    · refine Or.inl (lp.ext (funext fun k ↦ ?_))
      simpa [oddCopy_apply, evenCopy_apply, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1) / 2 = k by omega, sub_ne_zero.2 (Ne.symm ha)] using hc (2 * k + 1)
  · exact Or.inl (eq_zero_of_spread h)

/-- At its start the interpolation determines the first vector. -/
theorem eq_zero_of_interpolate_zero {α : ℝ} {w w' : Ambient} (h : interpolate α 0 w w' = 0) :
    w = 0 :=
  eq_zero_of_spread (α := α) (a := 0) (by simpa [interpolate] using h)

end CobordismLow
