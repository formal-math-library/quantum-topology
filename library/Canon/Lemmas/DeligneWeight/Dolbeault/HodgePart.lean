/-
The Hodge filtration of complex forms, by contractions and by types.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Types
import Canon.Lemmas.DeligneWeight.KaehlerForms.Types

/-!
# The Hodge filtration by types

The complex alternating forms of degree `n` with at least `a` holomorphic factors, defined by
contractions with antiholomorphic vectors, are the sums of forms of the types `(b, n - b)` with
`b ≥ a`.

## Main results

* `FurtherNotions.DeligneWeight.mem_holFiltration_iff`: the two descriptions of the filtration.
-/

open ComplexConjugate Finset

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E} {n : ℕ}

/-! ### Contractions of a form with a type -/

/-- Multiplication by a complex number in the arguments of a contraction with an antiholomorphic
vector. -/
theorem conj_mul_barContract_complexSMul (hJ : ∀ v, J (J v) = -v) {b : ℕ}
    {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ} (h : IsType J b η) (v : E) (c : ℂ) (w : Fin n → E) :
    conj c * barContract J v η (fun i => complexSMul J c (w i)) =
      c ^ b * conj c ^ (n + 1 - b) * barContract J v η w := by
  have h1 (u : E) : η.curryLeft (complexSMul J c u) (fun i => complexSMul J c (w i)) =
      c ^ b * conj c ^ (n + 1 - b) * η.curryLeft u w := by
    refine Eq.trans (congrArg η (funext fun i => ?_)) (h c (Matrix.vecCons u w))
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have h2 (W : Fin n → E) (u : E) : η.curryLeft (complexSMul J c u) W =
      c.re * η.curryLeft u W + c.im * η.curryLeft (J u) W := by
    rw [complexSMul_apply, map_add, map_smul, map_smul]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul]
  have h3 := h1 v
  have h4 := h1 (J v)
  rw [h2] at h3 h4
  rw [hJ, map_neg, ContinuousAlternatingMap.neg_apply] at h4
  have h5 (W : Fin n → E) : barContract J v η W =
      η.curryLeft v W + Complex.I * η.curryLeft (J v) W := rfl
  rw [h5, h5]
  have h6 : conj c = c.re - c.im * Complex.I := Complex.ext (by simp) (by simp)
  rw [mul_add (c ^ b * conj c ^ (n + 1 - b)), mul_left_comm _ Complex.I, ← h3, ← h4, h6]
  linear_combination (-(c.im : ℂ) * η.curryLeft (J v) fun i => complexSMul J c (w i)) *
    Complex.I_mul_I

/-- The contraction of a form of type `(b, n + 1 - b)` with an antiholomorphic vector has type
`(b, n - b)`. -/
theorem isType_barContract (hJ : ∀ v, J (J v) = -v) {b : ℕ} (hb : b ≤ n)
    {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ} (h : IsType J b η) (v : E) :
    IsType J b (barContract J v η) := by
  intro c w
  by_cases hc : c = 0
  · subst hc
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Nat.le_zero.1 hb, pow_zero, Nat.sub_zero, pow_zero, one_mul, one_mul]
      exact congrArg _ (Subsingleton.elim _ _)
    · have h1 : (fun i => complexSMul J 0 (w i)) = 0 := funext fun i => by simp [complexSMul_apply]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [h1, ContinuousAlternatingMap.map_zero, map_zero]
      rcases b.eq_zero_or_pos with rfl | hb0
      · rw [Nat.sub_zero, zero_pow hn.ne', mul_zero, zero_mul]
      · rw [zero_pow hb0.ne', zero_mul, zero_mul]
  · have hc' : conj c ≠ 0 := (map_ne_zero _).2 hc
    refine mul_left_cancel₀ hc' ?_
    rw [conj_mul_barContract_complexSMul hJ h, Nat.succ_sub hb, pow_succ]
    ring

/-- The part `c ^ (n + 1)` of `conj c * f c` vanishes if `f` is homogeneous of degree `n`. -/
theorem nodeSum_conj_mul {f : ℂ → ℂ} (hf : f ∈ homogeneousFunctions n) :
    nodeSum (n + 1) (n + 1) (fun c => conj c * f c) = 0 := by
  let F : (ℂ → ℂ) →ₗ[ℂ] ℂ → ℂ :=
    nodeSum (n + 1) (n + 1) ∘ₗ LinearMap.mulLeft ℂ fun c : ℂ => conj c
  have h : homogeneousFunctions n ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
    have h : (LinearMap.mulLeft ℂ fun c : ℂ => conj c) (fun c => c ^ (j : ℕ) * conj c ^ (n - j)) =
        fun c => c ^ (j : ℕ) * conj c ^ (n + 1 - j) := funext fun c => by
      rw [Nat.succ_sub hj, pow_succ]
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply]
      ring
    refine LinearMap.mem_ker.2 ?_
    rw [LinearMap.comp_apply, h, nodeSum_pow le_rfl (hj.trans n.le_succ), if_neg (by omega)]
  exact LinearMap.mem_ker.1 (h hf)

/-- The contraction of a form of type `(n + 1, 0)` with an antiholomorphic vector is zero. -/
theorem barContract_eq_zero (hJ : ∀ v, J (J v) = -v) {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (h : IsType J (n + 1) η) (v : E) : barContract J v η = 0 := by
  ext w
  have h1 := nodeSum_conj_mul (multilinear_mem_homogeneousFunctions
    (barContract J v η).toMultilinearMap w fun i => J (w i))
  have h2 : (fun c => conj c * (barContract J v η).toMultilinearMap
      fun i => c.re • w i + c.im • J (w i)) =
        barContract J v η w • fun c : ℂ => c ^ (n + 1) * conj c ^ (n + 1 - (n + 1)) :=
    funext fun c => (conj_mul_barContract_complexSMul hJ h v c w).trans (mul_comm _ _)
  rw [h2, map_smul, nodeSum_pow le_rfl le_rfl, if_pos rfl] at h1
  simpa using congrFun h1 1

/-! ### The two descriptions of the filtration -/

/-- The forms with fewer than `b` antiholomorphic factors contain the forms of the types
`(j, n - j)` with `n - j < b`. -/
theorem mem_antiLT_of_isType (hJ : ∀ v, J (J v) = -v) {j b : ℕ} (hj : j ≤ n) (hb : n < b + j)
    {η : E [⋀^Fin n]→L[ℝ] ℂ} (h : IsType J j η) : η ∈ antiLT J b n := by
  induction n generalizing b with
  | zero =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    exact mem_antiLT_succ_zero η
  | succ n ih =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    refine mem_antiLT_succ.2 fun v => ?_
    rcases hj.eq_or_lt with rfl | hj'
    · rw [barContract_eq_zero hJ h]
      exact zero_mem _
    · have hj1 := Nat.lt_succ_iff.1 hj'
      exact ih hj1 (by omega) (isType_barContract hJ hj1 h v)

/-- A form all of whose contractions with antiholomorphic vectors vanish is linear for the complex
structure in all arguments. -/
theorem isType_of_barContract_eq_zero :
    ∀ {n : ℕ} {η : E [⋀^Fin (n + 1)]→L[ℝ] ℂ}, (∀ v, barContract J v η = 0) → IsType J (n + 1) η
  | n, η, h => by
    intro c v
    have h1 (u : E) : η.curryLeft (J u) = Complex.I • η.curryLeft u := by
      ext w
      have h2 : η.curryLeft u w + Complex.I * η.curryLeft (J u) w = 0 :=
        congrArg (fun θ : E [⋀^Fin n]→L[ℝ] ℂ => θ w) (h u)
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linear_combination -Complex.I * h2 + η.curryLeft (J u) w * Complex.I_mul_I
    have h2 : η.curryLeft (complexSMul J c (v 0)) = c • η.curryLeft (v 0) := by
      rw [complexSMul_apply, map_add, map_smul, map_smul, h1]
      ext w
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        Complex.real_smul, smul_eq_mul]
      conv_rhs => rw [← Complex.re_add_im c]
      ring
    have h3 (w : Fin n → E) : η.curryLeft (v 0) (fun i => complexSMul J c (w i)) =
        c ^ n * η.curryLeft (v 0) w := by
      cases n with
      | zero =>
        rw [pow_zero, one_mul]
        exact congrArg _ (Subsingleton.elim _ _)
      | succ n =>
        have h4 := isType_of_barContract_eq_zero (η := η.curryLeft (v 0)) (fun u => by
          rw [barContract_curryLeft, h u]
          ext
          simp) c w
        rwa [Nat.sub_self, pow_zero, mul_one] at h4
    have h5 (w : Fin (n + 1) → E) : η w = η.curryLeft (w 0) fun i => w i.succ :=
      congrArg η (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [h5, h2, ContinuousAlternatingMap.smul_apply, h3, h5 v, Nat.sub_self, pow_zero, mul_one,
      smul_eq_mul, pow_succ']
    ring

/-- A form of type `(j, n - j)` with fewer than `b ≤ n - j` antiholomorphic factors is zero. -/
theorem eq_zero_of_mem_antiLT (hJ : ∀ v, J (J v) = -v) {j b : ℕ} (hb : b + j ≤ n)
    {η : E [⋀^Fin n]→L[ℝ] ℂ} (h : IsType J j η) (hη : η ∈ antiLT J b n) : η = 0 := by
  induction n generalizing b with
  | zero =>
    obtain rfl : b = 0 := by omega
    exact mem_antiLT_zero.1 hη
  | succ n ih =>
    rcases b.eq_zero_or_pos with rfl | hb0
    · exact mem_antiLT_zero.1 hη
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
      have h1 (v : E) : barContract J v η = 0 :=
        ih (by omega) (isType_barContract hJ (by omega) h v) (mem_antiLT_succ.1 hη v)
      have h2 := typePart_eq_of_isType le_rfl le_rfl (isType_of_barContract_eq_zero h1)
      rwa [if_pos rfl, typePart_eq_of_isType le_rfl (by omega) h, if_neg (by omega), eq_comm] at h2

/-- **The two descriptions of the Hodge filtration agree**: a form of degree `n` has at least `a`
holomorphic factors if and only if it is the sum of its components of the types `(b, n - b)` with
`b ≥ a`. -/
theorem mem_holFiltration_iff (hJ : ∀ v, J (J v) = -v) (a : ℤ) {η : E [⋀^Fin n]→L[ℝ] ℂ} :
    η ∈ holFiltration J a n ↔ hodgePart J a.toNat η = η := by
  rcases lt_or_ge (n : ℤ) a with ha | ha
  · rw [holFiltration_eq_bot ha, hodgePart_of_lt (by omega), Submodule.mem_bot, eq_comm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ∀ b ∈ range a.toNat, typePart J b η = 0 := fun b hb => by
      have hb' := mem_range.1 hb
      refine eq_zero_of_mem_antiLT hJ (b := (n + 1 - a).toNat) (by omega)
        (isType_typePart hJ (by omega) η) ?_
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
      refine compContinuousLinearMap_mem_antiLT (fun v => ?_) h
      simp only [complexSMul_apply, map_add, map_smul]
    conv_rhs => rw [← sum_typePart (J := J) η, range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le a.toNat) (by omega), ← range_eq_Ico, sum_eq_zero h1,
      zero_add]
    rw [hodgePart_apply]
  · rw [← h, hodgePart_apply]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hb' := mem_Ico.1 hb
    exact mem_antiLT_of_isType hJ (by omega) (by omega) (isType_typePart hJ (by omega) η)

end FurtherNotions.DeligneWeight

end
