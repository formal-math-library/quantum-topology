/-
The types of complex valued alternating forms.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The types of alternating forms

Let `J` be a complex structure on a real normed space `E`.  An alternating form of degree `n` on `E`
with complex values has type `(b, n - b)` if multiplying all arguments by a complex number `c`
multiplies the value by `c ^ b * conj c ^ (n - b)`.  Every form is the sum of its components of
these types.

## Main definitions

* `FurtherNotions.DeligneWeight.complexSMul J c`: the multiplication by the complex number `c`.
* `FurtherNotions.DeligneWeight.IsType J b η`: the form `η` of degree `n` has type `(b, n - b)`.
* `FurtherNotions.DeligneWeight.typePart J b η`: the component of this type.
* `FurtherNotions.DeligneWeight.hodgePart J a η`: the sum of the components of the types `(b, n - b)`
  with `b ≥ a`.

## Main results

* `FurtherNotions.DeligneWeight.isType_typePart`
* `FurtherNotions.DeligneWeight.sum_typePart`
* `FurtherNotions.DeligneWeight.typePart_eq_of_isType`
-/

open ComplexConjugate Finset

noncomputable section

namespace FurtherNotions.DeligneWeight

/-! ### Homogeneous functions of one complex variable -/

/-- The combinations of the functions `c ^ b * conj c ^ (n - b)` with `b ≤ n`. -/
def homogeneousFunctions (n : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun (b : Fin (n + 1)) (c : ℂ) => c ^ (b : ℕ) * conj c ^ (n - b))

theorem mul_mem_homogeneousFunctions {n : ℕ} {f : ℂ → ℂ} (hf : f ∈ homogeneousFunctions n) :
    (fun c => c * f c) ∈ homogeneousFunctions (n + 1) := by
  have h : homogeneousFunctions n ≤
      (homogeneousFunctions (n + 1)).comap (LinearMap.mulLeft ℂ fun c : ℂ => c) :=
    Submodule.span_le.2 <| by
      rintro _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨b.succ, funext fun c => ?_⟩
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Fin.val_succ, Nat.add_sub_add_right]
      ring
  exact h hf

theorem conj_mul_mem_homogeneousFunctions {n : ℕ} {f : ℂ → ℂ} (hf : f ∈ homogeneousFunctions n) :
    (fun c => conj c * f c) ∈ homogeneousFunctions (n + 1) := by
  have h : homogeneousFunctions n ≤
      (homogeneousFunctions (n + 1)).comap (LinearMap.mulLeft ℂ fun c : ℂ => conj c) :=
    Submodule.span_le.2 <| by
      rintro _ ⟨b, rfl⟩
      refine Submodule.subset_span ⟨b.castSucc, funext fun c => ?_⟩
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Fin.val_castSucc,
        Nat.succ_sub (Nat.lt_succ_iff.1 b.2), pow_succ]
      ring
  exact h hf

/-- The values of a multilinear map on multiples of the arguments. -/
theorem multilinear_mem_homogeneousFunctions {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ {n : ℕ} (η : MultilinearMap ℝ (fun _ : Fin n => E) ℂ) (v w : Fin n → E),
      (fun c : ℂ => η fun i => c.re • v i + c.im • w i) ∈ homogeneousFunctions n
  | 0, η, v, w => by
    have h : (fun c : ℂ => η fun i => c.re • v i + c.im • w i) =
        η v • fun c : ℂ => c ^ (0 : ℕ) * conj c ^ (0 - 0) :=
      funext fun c => by
        rw [Subsingleton.elim (fun i => c.re • v i + c.im • w i) v]
        simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | n + 1, η, v, w => by
    let f (u : E) (c : ℂ) : ℂ := η.curryLeft u fun i => c.re • v i.succ + c.im • w i.succ
    have hf u : f u ∈ homogeneousFunctions n := multilinear_mem_homogeneousFunctions _ _ _
    have h : (fun c : ℂ => η fun i => c.re • v i + c.im • w i) =
        (2⁻¹ : ℂ) • ((fun c => c * f (v 0) c) + fun c => conj c * f (v 0) c) +
          (-Complex.I / 2) • ((fun c => c * f (w 0) c) - fun c => conj c * f (w 0) c) := by
      funext c
      have h1 : (η fun i => c.re • v i + c.im • w i) = c.re * f (v 0) c + c.im * f (w 0) c := by
        rw [← Fin.cons_self_tail (fun i => c.re • v i + c.im • w i), η.cons_add, η.cons_smul,
          η.cons_smul]
        rfl
      have h2 := Complex.re_eq_add_conj c
      have h3 := Complex.im_eq_sub_conj c
      rw [h1, h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring_nf
      simp
      ring
    rw [h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
      (mul_mem_homogeneousFunctions (hf _)) (conj_mul_mem_homogeneousFunctions (hf _))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (mul_mem_homogeneousFunctions (hf _))
        (conj_mul_mem_homogeneousFunctions (hf _))))

/-- The number `e^(iπ / (n + 1))`. -/
def rootNode (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (n + 1))

theorem rootNode_sq (n : ℕ) : IsPrimitiveRoot (rootNode n ^ 2) (n + 1) := by
  have h := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  rw [rootNode, ← Complex.exp_nat_mul]
  convert h using 2
  push_cast
  ring

theorem rootNode_ne_zero (n : ℕ) : rootNode n ≠ 0 := Complex.exp_ne_zero _

theorem conj_rootNode (n : ℕ) : conj (rootNode n) = (rootNode n)⁻¹ := by
  rw [rootNode, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [neg_div]

/-- The part `a * c ^ b * conj c ^ (n - b)` of a function in `homogeneousFunctions n`, from the
values at multiples by roots of unity. -/
def nodeSum (n b : ℕ) : (ℂ → ℂ) →ₗ[ℂ] ℂ → ℂ where
  toFun f c := ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1),
    conj (rootNode n ^ k) ^ b * (rootNode n ^ k) ^ (n - b) * f (rootNode n ^ k * c)
  map_add' f g := funext fun c => by simp [mul_add, sum_add_distrib]
  map_smul' a f := funext fun c => by simp [mul_sum, mul_left_comm a]

theorem nodeSum_pow {n b j : ℕ} (hb : b ≤ n) (hj : j ≤ n) :
    nodeSum n b (fun c => c ^ j * conj c ^ (n - j)) =
      if b = j then fun c => c ^ j * conj c ^ (n - j) else 0 := by
  funext c
  change ((n : ℂ) + 1)⁻¹ * ∑ k ∈ range (n + 1), conj (rootNode n ^ k) ^ b *
    (rootNode n ^ k) ^ (n - b) * ((rootNode n ^ k * c) ^ j * conj (rootNode n ^ k * c) ^ (n - j)) =
      _
  have hz := rootNode_ne_zero n
  have h1 (k : ℕ) : conj (rootNode n ^ k) ^ b * (rootNode n ^ k) ^ (n - b) *
      ((rootNode n ^ k * c) ^ j * conj (rootNode n ^ k * c) ^ (n - j)) =
        ((rootNode n ^ 2) ^ ((j : ℤ) - b)) ^ k * (c ^ j * conj c ^ (n - j)) := by
    have h2 : ((rootNode n ^ 2) ^ ((j : ℤ) - b)) ^ k = (rootNode n ^ k)⁻¹ ^ b *
        (rootNode n ^ k) ^ (n - b) * ((rootNode n ^ k) ^ j * (rootNode n ^ k)⁻¹ ^ (n - j)) := by
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hz]
      congr 1
      push_cast [hb, hj]
      ring
    rw [h2, map_mul, map_pow, conj_rootNode, mul_pow, mul_pow, ← inv_pow]
    ring
  simp only [h1, ← sum_mul]
  split_ifs with h
  · subst h
    simp only [sub_self, zpow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
  · have h3 : (rootNode n ^ 2) ^ ((j : ℤ) - b) ≠ 1 := fun h3 => by
      have h4 := ((rootNode_sq n).zpow_eq_one_iff_dvd _).1 h3
      have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> push_cast <;> omega)
      omega
    have h4 : ((rootNode n ^ 2) ^ ((j : ℤ) - b)) ^ (n + 1) = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, (rootNode_sq n).pow_eq_one, one_zpow]
    rw [geom_sum_eq h3, h4, sub_self, zero_div, zero_mul, mul_zero, Pi.zero_apply]

/-- The parts of a function in `homogeneousFunctions n` are homogeneous. -/
theorem nodeSum_apply_eq {n b : ℕ} (hb : b ≤ n) {f : ℂ → ℂ} (hf : f ∈ homogeneousFunctions n)
    (c : ℂ) : nodeSum n b f c = c ^ b * conj c ^ (n - b) * nodeSum n b f 1 := by
  refine LinearMap.eqOn_span (f := LinearMap.proj c ∘ₗ nodeSum n b)
    (g := (c ^ b * conj c ^ (n - b)) • LinearMap.proj 1 ∘ₗ nodeSum n b) ?_ hf
  rintro _ ⟨j, rfl⟩
  have h := nodeSum_pow hb (Nat.lt_succ_iff.1 j.2)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply, h]
  split_ifs with h'
  · simp [h']
  · simp

/-- A function in `homogeneousFunctions n` is the sum of its parts. -/
theorem sum_nodeSum {n : ℕ} {f : ℂ → ℂ} (hf : f ∈ homogeneousFunctions n) :
    ∑ b ∈ range (n + 1), nodeSum n b f = f := by
  rw [← LinearMap.sum_apply]
  refine LinearMap.eqOn_span (g := .id) ?_ hf
  rintro _ ⟨j, rfl⟩
  rw [LinearMap.sum_apply, sum_congr rfl fun b hb =>
    nodeSum_pow (Nat.lt_succ_iff.1 (mem_range.1 hb)) (Nat.lt_succ_iff.1 j.2),
    sum_ite_eq' (range (n + 1)), if_pos (mem_range.2 j.2), LinearMap.id_apply]

/-! ### Types -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E) {n : ℕ}

/-- The multiplication by the complex number `c` for the complex structure `J`. -/
def complexSMul (c : ℂ) : E →L[ℝ] E := c.re • .id ℝ E + c.im • J

theorem complexSMul_apply (c : ℂ) (v : E) : complexSMul J c v = c.re • v + c.im • J v := rfl

theorem complexSMul_one (v : E) : complexSMul J 1 v = v := by simp [complexSMul_apply]

/-- The alternating form `η` of degree `n` has type `(b, n - b)`: multiplying all arguments by the
complex number `c` multiplies the value by `c ^ b * conj c ^ (n - b)`. -/
def IsType (b : ℕ) (η : E [⋀^Fin n]→L[ℝ] ℂ) : Prop :=
  ∀ (c : ℂ) (v : Fin n → E), η (fun i => complexSMul J c (v i)) = c ^ b * conj c ^ (n - b) * η v

/-- The component of type `(b, n - b)` of an alternating form of degree `n`. -/
def typePart (b : ℕ) : (E [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℂ] E [⋀^Fin n]→L[ℝ] ℂ where
  toFun η := ((n : ℂ) + 1)⁻¹ • ∑ k ∈ range (n + 1),
    (conj (rootNode n ^ k) ^ b * (rootNode n ^ k) ^ (n - b)) •
      η.compContinuousLinearMap (complexSMul J (rootNode n ^ k))
  map_add' η θ := by
    ext v
    simp [ContinuousAlternatingMap.sum_apply, mul_add, sum_add_distrib]
  map_smul' c η := by
    ext v
    simp [ContinuousAlternatingMap.sum_apply, mul_sum, mul_left_comm c]

variable {J}

theorem typePart_apply (b : ℕ) (η : E [⋀^Fin n]→L[ℝ] ℂ) (v : Fin n → E) :
    typePart J b η v = nodeSum n b (fun c => η fun i => complexSMul J c (v i)) 1 := by
  change (((n : ℂ) + 1)⁻¹ • ∑ k ∈ range (n + 1),
    (conj (rootNode n ^ k) ^ b * (rootNode n ^ k) ^ (n - b)) •
      η.compContinuousLinearMap (complexSMul J (rootNode n ^ k))) v = ((n : ℂ) + 1)⁻¹ * ∑ k ∈ _, _
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  simp only [mul_one]
  rfl

theorem continuous_typePart (b : ℕ) :
    Continuous (typePart J b : (E [⋀^Fin n]→L[ℝ] ℂ) → E [⋀^Fin n]→L[ℝ] ℂ) := by
  have h (c : ℂ) : Continuous fun η : E [⋀^Fin n]→L[ℝ] ℂ =>
      η.compContinuousLinearMap (complexSMul J c) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (complexSMul J c)).continuous
  exact (continuous_finsetSum _ fun k _ => (h (rootNode n ^ k)).const_smul
    (conj (rootNode n ^ k) ^ b * (rootNode n ^ k) ^ (n - b))).const_smul ((n : ℂ) + 1)⁻¹

/-- The components of a form that has a type. -/
theorem typePart_eq_of_isType {b j : ℕ} (hb : b ≤ n) (hj : j ≤ n) {η : E [⋀^Fin n]→L[ℝ] ℂ}
    (h : IsType J j η) : typePart J b η = if b = j then η else 0 := by
  ext v
  have h1 : (fun c => η fun i => complexSMul J c (v i)) = η v • fun c => c ^ j * conj c ^ (n - j) :=
    funext fun c => (h c v).trans (mul_comm _ _)
  rw [typePart_apply, h1, map_smul, nodeSum_pow hb hj]
  split_ifs <;> simp

/-- A form is the sum of its components. -/
theorem sum_typePart (η : E [⋀^Fin n]→L[ℝ] ℂ) : ∑ b ∈ range (n + 1), typePart J b η = η := by
  ext v
  have h := congrFun (sum_nodeSum (multilinear_mem_homogeneousFunctions η.toMultilinearMap v
    fun i => J (v i))) 1
  simp only [ContinuousAlternatingMap.sum_apply, typePart_apply]
  rw [Finset.sum_apply] at h
  exact h.trans (congrArg η (funext fun i => complexSMul_one J (v i)))

/-- The components of a form have types. -/
theorem isType_typePart (hJ : ∀ v, J (J v) = -v) {b : ℕ} (hb : b ≤ n) (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    IsType J b (typePart J b η) := by
  intro c v
  have h1 (c' : ℂ) (v : E) : complexSMul J c' (complexSMul J c v) = complexSMul J (c' * c) v := by
    simp only [complexSMul_apply, map_add, map_smul, hJ, Complex.mul_re, Complex.mul_im]
    module
  have h2 := nodeSum_apply_eq hb (multilinear_mem_homogeneousFunctions η.toMultilinearMap v
    fun i => J (v i)) c
  rw [typePart_apply, typePart_apply]
  refine Eq.trans ?_ h2
  change ((n : ℂ) + 1)⁻¹ * ∑ k ∈ _, _ = ((n : ℂ) + 1)⁻¹ * ∑ k ∈ _, _
  simp only [h1, mul_one]
  rfl

variable (J) in
/-- The sum of the components of the types `(b, n - b)` with `b ≥ a`. -/
def hodgePart (a : ℕ) : (E [⋀^Fin n]→L[ℝ] ℂ) →ₗ[ℂ] E [⋀^Fin n]→L[ℝ] ℂ :=
  ∑ b ∈ Ico a (n + 1), typePart J b

theorem hodgePart_apply (a : ℕ) (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    hodgePart J a η = ∑ b ∈ Ico a (n + 1), typePart J b η := LinearMap.sum_apply _ _ _

theorem hodgePart_zero (η : E [⋀^Fin n]→L[ℝ] ℂ) : hodgePart J 0 η = η := by
  rw [hodgePart_apply, ← range_eq_Ico, sum_typePart]

theorem hodgePart_of_lt {a : ℕ} (h : n < a) (η : E [⋀^Fin n]→L[ℝ] ℂ) : hodgePart J a η = 0 := by
  rw [hodgePart_apply, Ico_eq_empty_of_le (by omega), sum_empty]

theorem hodgePart_eq_of_isType {a b : ℕ} (hb : b ≤ n) {η : E [⋀^Fin n]→L[ℝ] ℂ}
    (h : IsType J b η) : hodgePart J a η = if a ≤ b then η else 0 := by
  rw [hodgePart_apply, sum_congr rfl fun j hj =>
    typePart_eq_of_isType (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2) hb h, sum_ite_eq']
  exact if_congr (by simp [hb]) rfl rfl

theorem hodgePart_hodgePart (hJ : ∀ v, J (J v) = -v) (a b : ℕ) (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    hodgePart J a (hodgePart J b η) = hodgePart J (max a b) η := by
  rw [hodgePart_apply b, map_sum, sum_congr rfl fun j hj =>
    hodgePart_eq_of_isType (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2)
      (isType_typePart hJ (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2) η), ← sum_filter, hodgePart_apply]
  exact sum_congr (by ext j; simp; omega) fun _ _ => rfl

/-- The components of a pull-back along a linear map that commutes with the complex structures. -/
theorem typePart_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {J' : E' →L[ℝ] E'} {L : E' →L[ℝ] E} (hL : ∀ v, L (J' v) = J (L v)) (b : ℕ)
    (η : E [⋀^Fin n]→L[ℝ] ℂ) : typePart J' b (η.compContinuousLinearMap L) =
      (typePart J b η).compContinuousLinearMap L := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, typePart_apply, typePart_apply]
  refine congrFun (congrArg (nodeSum n b) (funext fun c => congrArg η (funext fun i => ?_))) 1
  simp [complexSMul_apply, hL]

/-- A form that one number `c`, all of whose powers are different, multiplies like the forms of a
type has this type. -/
theorem isType_of_apply_eq (hJ : ∀ v, J (J v) = -v) {b : ℕ} (hb : b ≤ n) {η : E [⋀^Fin n]→L[ℝ] ℂ}
    {c : ℂ} (hc : ∀ i ≤ n, c ^ i * conj c ^ (n - i) = c ^ b * conj c ^ (n - b) → i = b)
    (h : ∀ v : Fin n → E, η (fun i => complexSMul J c (v i)) = c ^ b * conj c ^ (n - b) * η v) :
    IsType J b η := by
  have h0 (i : ℕ) (hi : i ∈ range (n + 1)) (hib : i ≠ b) : typePart J i η = 0 := by
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    ext v
    have h1 := typePart_compContinuousLinearMap (J := J) (J' := J) (L := complexSMul J c)
      (fun v => by simp only [complexSMul_apply, map_add, map_smul]) i η
    have h2 : η.compContinuousLinearMap (complexSMul J c) = (c ^ b * conj c ^ (n - b)) • η :=
      ContinuousAlternatingMap.ext h
    rw [h2, map_smul] at h1
    have h3 := (isType_typePart hJ hi' η c v).symm.trans (DFunLike.congr_fun h1 v).symm
    by_contra h4
    exact hib (hc i hi' (mul_right_cancel₀ h4 h3))
  rw [← sum_typePart (J := J) η, sum_eq_single_of_mem b (by simpa using hb) h0]
  exact isType_typePart hJ hb η

/-- The complex conjugate of an alternating form. -/
def conjForm (η : E [⋀^Fin n]→L[ℝ] ℂ) : E [⋀^Fin n]→L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap η

theorem conjForm_apply (η : E [⋀^Fin n]→L[ℝ] ℂ) (v : Fin n → E) :
    conjForm η v = conj (η v) := rfl

/-- The conjugate of a form of type `(b, n - b)` has type `(n - b, b)`. -/
theorem IsType.conjForm {b : ℕ} (hb : b ≤ n) {η : E [⋀^Fin n]→L[ℝ] ℂ} (h : IsType J b η) :
    IsType J (n - b) (conjForm η) := fun c v => by
  rw [conjForm_apply, h, map_mul, map_mul, map_pow, map_pow, Complex.conj_conj, conjForm_apply,
    Nat.sub_sub_self hb]
  ring

/-- The components of the conjugate of a form. -/
theorem hodgePart_conjForm (hJ : ∀ v, J (J v) = -v) {a : ℕ} (ha : a ≤ n + 1)
    (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    hodgePart J a (conjForm η) = conjForm (η - hodgePart J (n + 1 - a) η) := by
  have hadd (η θ : E [⋀^Fin n]→L[ℝ] ℂ) : conjForm (η + θ) = conjForm η + conjForm θ := by
    ext v
    simp [conjForm_apply]
  let C : (E [⋀^Fin n]→L[ℝ] ℂ) →+ E [⋀^Fin n]→L[ℝ] ℂ := .mk' conjForm hadd
  change hodgePart J a (C η) = C _
  conv_lhs => rw [← sum_typePart (J := J) η, map_sum, map_sum]
  conv_rhs => rw [← sum_typePart (J := J) η, map_sum, ← sum_sub_distrib, map_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.lt_succ_iff.1 (mem_range.1 hb)
  have h := isType_typePart hJ hb' η
  rw [hodgePart_eq_of_isType hb' h]
  refine (hodgePart_eq_of_isType (Nat.sub_le n b) (h.conjForm hb')).trans ?_
  split_ifs
  · omega
  · rw [sub_zero]
    rfl
  · rw [sub_self, map_zero]
  · omega

end Forms

end FurtherNotions.DeligneWeight
