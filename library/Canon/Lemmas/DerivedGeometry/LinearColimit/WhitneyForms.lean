import Canon.DerivedGeometry.DG.PolynomialForms
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Whitney forms

For functions `f₀, …, f_d` on a simplex the form `∑ⱼ (-1)ʲ fⱼ df₀ ⋯ d̂fⱼ ⋯ df_d` is multilinear
and alternating. At the barycentric coordinates of a face, times `d!`, it is the Whitney form of
that face. Whitney forms pull back to sums of Whitney forms, and the differential of one is the
sum over the vertices of the forms of the face with that vertex added in front.

* `DerivedGeometry.PolynomialForm.wedgeGradients`: the form `df₁ ⋯ df_d`.
* `DerivedGeometry.PolynomialForm.alternatingSum`: the form above.
* `DerivedGeometry.PolynomialForm.whitneyForm`: the Whitney form of a face.
-/

universe u

open Finset

noncomputable section

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {m n : ℕ}

/-- A function as a form of degree zero. -/
abbrev function : MvPolynomial (Fin m) k →ₗ[k] PolynomialForm k m :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin m) k) (PolynomialForm k m)).toLinearMap

/-- The differential of a function, as a linear map. -/
abbrev functionD : MvPolynomial (Fin m) k →ₗ[k] PolynomialForm k m :=
  d ∘ₗ function

theorem functionD_apply (f : MvPolynomial (Fin m) k) :
    functionD f = ExteriorAlgebra.ι (MvPolynomial (Fin m) k) (gradient f) :=
  d_algebraMap f

theorem parity_functionD (f : MvPolynomial (Fin m) k) :
    parity (functionD f) = -functionD f := by
  rw [functionD_apply, parity, CliffordAlgebra.involute_ι]

theorem functionD_mul_self (f : MvPolynomial (Fin m) k) : functionD f * functionD f = 0 := by
  rw [functionD_apply, ExteriorAlgebra.ι_sq_zero]

theorem functionD_mul_swap (f g : MvPolynomial (Fin m) k) :
    functionD f * functionD g = -(functionD g * functionD f) := by
  rw [functionD_apply, functionD_apply, eq_neg_iff_add_eq_zero, ExteriorAlgebra.ι_add_mul_swap]

variable (k m) in
/-- The product of the differentials of a list of functions. -/
def wedgeGradients : ∀ l : ℕ,
    MultilinearMap k (fun _ : Fin l => MvPolynomial (Fin m) k) (PolynomialForm k m)
  | 0 => MultilinearMap.constOfIsEmpty k _ 1
  | l + 1 => LinearMap.uncurryLeft
      { toFun := fun f => (LinearMap.mulLeft k (functionD f)).compMultilinearMap (wedgeGradients l)
        map_add' := fun f g => MultilinearMap.ext fun x => by simp [add_mul]
        map_smul' := fun c f => MultilinearMap.ext fun x => by simp }

theorem wedgeGradients_zero (x : Fin 0 → MvPolynomial (Fin m) k) : wedgeGradients k m 0 x = 1 :=
  rfl

theorem wedgeGradients_cons {l : ℕ} (f : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    wedgeGradients k m (l + 1) (Fin.cons f x) = functionD f * wedgeGradients k m l x := by
  simp [wedgeGradients]

variable (k m) in
/-- The alternating sum of the products of a function and the differentials of the others. -/
def alternatingSum : ∀ l : ℕ,
    MultilinearMap k (fun _ : Fin l => MvPolynomial (Fin m) k) (PolynomialForm k m)
  | 0 => 0
  | l + 1 => LinearMap.uncurryLeft
      { toFun := fun f => (LinearMap.mulLeft k (function f)).compMultilinearMap
          (wedgeGradients k m l) -
            (LinearMap.mulLeft k (functionD f)).compMultilinearMap (alternatingSum l)
        map_add' := fun f g => MultilinearMap.ext fun x => by simp [add_mul]; abel
        map_smul' := fun c f => MultilinearMap.ext fun x => by simp [smul_sub] }

theorem alternatingSum_zero (x : Fin 0 → MvPolynomial (Fin m) k) : alternatingSum k m 0 x = 0 :=
  rfl

theorem alternatingSum_cons {l : ℕ} (f : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    alternatingSum k m (l + 1) (Fin.cons f x) =
      function f * wedgeGradients k m l x - functionD f * alternatingSum k m l x := by
  simp [alternatingSum]

/-! ### Differentials and degrees -/

theorem d_wedgeGradients {l : ℕ} (x : Fin l → MvPolynomial (Fin m) k) :
    d (wedgeGradients k m l x) = 0 := by
  induction l with
  | zero =>
    rw [wedgeGradients_zero, ← map_one (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m)),
      d_algebraMap, gradient_one, map_zero]
  | succ l ih =>
    rw [← Fin.cons_self_tail x, wedgeGradients_cons, d_mul, ih, mul_zero, add_zero]
    rw [LinearMap.comp_apply, d_d, zero_mul]

theorem d_alternatingSum {l : ℕ} (x : Fin l → MvPolynomial (Fin m) k) :
    d (alternatingSum k m l x) = l • wedgeGradients k m l x := by
  induction l with
  | zero => rw [alternatingSum_zero, map_zero, zero_nsmul]
  | succ l ih =>
    rw [← Fin.cons_self_tail x, alternatingSum_cons, wedgeGradients_cons, map_sub, d_mul, d_mul,
      d_wedgeGradients, ih, parity_functionD, mul_zero, add_zero, neg_mul, mul_smul_comm]
    rw [show d (functionD (x 0)) = 0 from d_d _, zero_mul, zero_add, sub_neg_eq_add, succ_nsmul']
    rfl

theorem function_mem (f : MvPolynomial (Fin m) k) : function f ∈ deg k m 0 :=
  mem_deg_iff.2 (Or.inr ⟨0, by simp, SetLike.algebraMap_mem_graded
    (fun i : ℕ => ⋀[MvPolynomial (Fin m) k]^i (Fin m → MvPolynomial (Fin m) k)) f⟩)

theorem functionD_mem (f : MvPolynomial (Fin m) k) : functionD f ∈ deg k m (-1) := by
  simpa using d_mem_deg (function_mem f)

theorem wedgeGradients_mem {l : ℕ} (x : Fin l → MvPolynomial (Fin m) k) :
    wedgeGradients k m l x ∈ deg k m (-(l : ℤ)) := by
  induction l with
  | zero => simpa [wedgeGradients_zero] using deg_one_mem
  | succ l ih =>
    rw [← Fin.cons_self_tail x, wedgeGradients_cons]
    simpa [add_comm] using deg_mul_mem (functionD_mem (x 0)) (ih (Fin.tail x))

theorem alternatingSum_mem {l : ℕ} (x : Fin (l + 1) → MvPolynomial (Fin m) k) :
    alternatingSum k m (l + 1) x ∈ deg k m (-(l : ℤ)) := by
  induction l with
  | zero =>
    rw [← Fin.cons_self_tail x, alternatingSum_cons, alternatingSum_zero, mul_zero, sub_zero,
      wedgeGradients_zero, mul_one]
    simpa using function_mem (x 0)
  | succ l ih =>
    rw [← Fin.cons_self_tail x, alternatingSum_cons]
    refine sub_mem ?_ ?_
    · simpa using deg_mul_mem (function_mem (x 0)) (wedgeGradients_mem (Fin.tail x))
    · simpa [add_comm] using deg_mul_mem (functionD_mem (x 0)) (ih (Fin.tail x))

/-! ### Alternation -/

theorem wedgeGradients_insertNth {l : ℕ} (j : Fin (l + 1)) (f : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    wedgeGradients k m (l + 1) (Fin.insertNth j f x) =
      (-1 : ℤ) ^ (j : ℕ) • wedgeGradients k m (l + 1) (Fin.cons f x) := by
  induction l with
  | zero => simp [Fin.fin_one_eq_zero j]
  | succ l ih =>
    cases j using Fin.cases with
    | zero => simp
    | succ i =>
      rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons, wedgeGradients_cons, ih,
        wedgeGradients_cons, wedgeGradients_cons, wedgeGradients_cons, mul_smul_comm,
        ← mul_assoc, functionD_mul_swap, neg_mul, mul_assoc, smul_neg, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul]

theorem alternatingSum_cons_cons {l : ℕ} (f g : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    alternatingSum k m (l + 1 + 1) (Fin.cons f (Fin.cons g x)) =
      (function f * functionD g - function g * functionD f) * wedgeGradients k m l x +
        functionD f * functionD g * alternatingSum k m l x := by
  rw [alternatingSum_cons, wedgeGradients_cons, alternatingSum_cons]
  have h : functionD f * function g = function g * functionD f :=
    (Algebra.commutes g (functionD f)).symm
  rw [sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, h]
  abel

theorem alternatingSum_cons_swap {l : ℕ} (f g : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    alternatingSum k m (l + 1 + 1) (Fin.cons f (Fin.cons g x)) =
      -alternatingSum k m (l + 1 + 1) (Fin.cons g (Fin.cons f x)) := by
  rw [alternatingSum_cons_cons, alternatingSum_cons_cons, functionD_mul_swap f g, neg_mul,
    sub_mul, sub_mul]
  abel

theorem alternatingSum_insertNth {l : ℕ} (j : Fin (l + 1)) (f : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) :
    alternatingSum k m (l + 1) (Fin.insertNth j f x) =
      (-1 : ℤ) ^ (j : ℕ) • alternatingSum k m (l + 1) (Fin.cons f x) := by
  induction l with
  | zero => simp [Fin.fin_one_eq_zero j]
  | succ l ih =>
    cases j using Fin.cases with
    | zero => simp
    | succ i =>
      rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons, alternatingSum_cons,
        wedgeGradients_insertNth, ih, mul_smul_comm, mul_smul_comm, ← smul_sub,
        ← alternatingSum_cons, alternatingSum_cons_swap, smul_neg, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul]

theorem alternating_eq_zero_of_mem {l : ℕ} (f : MvPolynomial (Fin m) k)
    (x : Fin l → MvPolynomial (Fin m) k) (h : ∃ i, x i = f) :
    wedgeGradients k m (l + 1) (Fin.cons f x) = 0 ∧
      alternatingSum k m (l + 1) (Fin.cons f x) = 0 := by
  induction l with
  | zero => exact h.elim fun i _ => i.elim0
  | succ l ih =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨a, y, rfl⟩ : ∃ a y, x = Fin.cons a y := ⟨_, _, (Fin.cons_self_tail x).symm⟩
    cases i using Fin.cases with
    | zero =>
      obtain rfl : a = f := by simpa using hi
      rw [wedgeGradients_cons, wedgeGradients_cons, ← mul_assoc, functionD_mul_self, zero_mul,
        alternatingSum_cons_cons, sub_self, zero_mul, functionD_mul_self, zero_mul, add_zero]
      exact ⟨rfl, rfl⟩
    | succ i =>
      obtain ⟨h₁, h₂⟩ := ih y ⟨i, by simpa using hi⟩
      constructor
      · rw [wedgeGradients_cons, wedgeGradients_cons, ← mul_assoc, functionD_mul_swap, neg_mul,
          mul_assoc, ← wedgeGradients_cons, h₁, mul_zero, neg_zero]
      · rw [alternatingSum_cons_swap, alternatingSum_cons, h₁, h₂, mul_zero, mul_zero, sub_zero,
          neg_zero]

/-! ### Pullbacks -/

theorem pullback_function (θ : Fin (n + 1) → Fin (m + 1)) (f : MvPolynomial (Fin m) k) :
    pullback θ (function f) = function (coordinateMap θ f) :=
  pullback_algebraMap θ f

theorem pullback_functionD (θ : Fin (n + 1) → Fin (m + 1)) (f : MvPolynomial (Fin m) k) :
    pullback θ (functionD f) = functionD (coordinateMap θ f) :=
  (pullback_d θ _).trans (congrArg d (pullback_function θ f))

theorem pullback_wedgeGradients (θ : Fin (n + 1) → Fin (m + 1)) {l : ℕ}
    (x : Fin l → MvPolynomial (Fin m) k) :
    pullback θ (wedgeGradients k m l x) = wedgeGradients k n l (coordinateMap θ ∘ x) := by
  induction l with
  | zero => rw [wedgeGradients_zero, wedgeGradients_zero, map_one]
  | succ l ih =>
    rw [← Fin.cons_self_tail x, Fin.comp_cons, wedgeGradients_cons, wedgeGradients_cons, map_mul,
      pullback_functionD, ih]

theorem pullback_alternatingSum (θ : Fin (n + 1) → Fin (m + 1)) {l : ℕ}
    (x : Fin l → MvPolynomial (Fin m) k) :
    pullback θ (alternatingSum k m l x) = alternatingSum k n l (coordinateMap θ ∘ x) := by
  induction l with
  | zero => rw [alternatingSum_zero, alternatingSum_zero, map_zero]
  | succ l ih =>
    rw [← Fin.cons_self_tail x, Fin.comp_cons, alternatingSum_cons, alternatingSum_cons, map_sub,
      map_mul, map_mul, pullback_function, pullback_functionD, pullback_wedgeGradients, ih]

/-! ### Whitney forms -/

variable (k) in
/-- The Whitney form of the face with the given vertices. -/
def whitneyForm {l : ℕ} (I : Fin (l + 1) → Fin (m + 1)) : PolynomialForm k m :=
  l.factorial • alternatingSum k m (l + 1) (vertexCoordinate ∘ I)

theorem whitneyForm_eq_zero {l : ℕ} {v : Fin (m + 1)} {I : Fin (l + 1) → Fin (m + 1)}
    (h : ∃ i, I i = v) : whitneyForm k (Fin.cons v I) = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [whitneyForm, Fin.comp_cons,
    (alternating_eq_zero_of_mem (vertexCoordinate v) _ ⟨i, congrArg vertexCoordinate hi⟩).2,
    smul_zero]

theorem whitneyForm_insertNth {l : ℕ} (j : Fin (l + 2)) (v : Fin (m + 1))
    (I : Fin (l + 1) → Fin (m + 1)) :
    whitneyForm k (Fin.insertNth j v I) = (-1 : ℤ) ^ (j : ℕ) • whitneyForm k (Fin.cons v I) := by
  rw [whitneyForm, whitneyForm, Fin.comp_cons, smul_comm ((-1 : ℤ) ^ (j : ℕ)),
    ← alternatingSum_insertNth]
  congr 2
  funext i
  cases i using Fin.succAboveCases j with
  | x => simp
  | p i => simp

theorem whitneyForm_mem {l : ℕ} (I : Fin (l + 1) → Fin (m + 1)) :
    whitneyForm k I ∈ deg k m (-(l : ℤ)) :=
  nsmul_mem (alternatingSum_mem _) _

/-- The differential of a Whitney form: sum over the vertices added in front. -/
theorem d_whitneyForm {l : ℕ} (I : Fin (l + 1) → Fin (m + 1)) :
    d (whitneyForm k I) = ∑ v, whitneyForm k (Fin.cons v I) := by
  simp only [whitneyForm, Fin.comp_cons]
  rw [map_nsmul, d_alternatingSum, ← smul_assoc, smul_eq_mul, mul_comm, ← Nat.factorial_succ,
    ← Finset.smul_sum]
  congr 1
  simp only [alternatingSum_cons]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum,
    sum_vertexCoordinate, functionD_apply, gradient_one, map_zero, zero_mul, sub_zero]
  rw [AlgHom.toLinearMap_apply, map_one, one_mul]

/-- A Whitney form pulls back to the sum over the lifts of its vertices. -/
theorem pullback_whitneyForm (θ : Fin (n + 1) → Fin (m + 1)) {l : ℕ}
    (I : Fin (l + 1) → Fin (m + 1)) :
    pullback θ (whitneyForm k I) =
      ∑ J ∈ Fintype.piFinset (fun i => univ.filter fun a => θ a = I i), whitneyForm k J := by
  simp only [whitneyForm]
  rw [map_nsmul, pullback_alternatingSum, ← Finset.smul_sum]
  congr 1
  rw [show coordinateMap θ ∘ (vertexCoordinate (k := k) ∘ I) = fun i =>
    ∑ a ∈ univ.filter (fun a => θ a = I i), vertexCoordinate a from
      funext fun i => coordinateMap_vertexCoordinate θ (I i)]
  exact MultilinearMap.map_sum_finset _ (fun _ a => vertexCoordinate a) _

end DerivedGeometry.PolynomialForm
