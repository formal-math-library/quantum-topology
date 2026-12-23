/-
The recursion for the coefficients of a heat parametrix of a Laplace type operator.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Polynomial

/-!
# The recursion of the heat parametrix

For an operator `-∑ a i j ∂ᵢ∂ⱼ + ∑ b i ∂ᵢ + c` with `a i j 0 = δ i j`, the formal solution of the
heat equation starting at the delta function is `G t z · ∑ t ^ (j/2) p j (z / √t)` with `G` the
Euclidean heat kernel.  The polynomials `p j` are found from the homogeneous Taylor terms of the
coefficients by inverting `j/2 + w·∇/2 - Δ`, which is triangular in the degree.  The file also
computes `p 2` and `p 4` modulo a filtration of the coefficient algebra, as is needed for the
supertrace of the heat kernel of a Dirac operator.
-/

open Finset AddMonoidAlgebra

noncomputable section

namespace HeatParametrix

variable {A : Type*} [Ring A] [Algebra ℝ A] {d : ℕ}

/-- The derivative conjugated by the Gaussian: `∂ᵢ - w i / 2`. -/
def gaussDeriv (i : Fin d) : Poly A d →ₗ[ℝ] Poly A d :=
  pderiv i - (2⁻¹ : ℝ) • LinearMap.mulLeft ℝ (var i)

/-- The value of `gaussDeriv` on a polynomial. -/
theorem gaussDeriv_apply (i : Fin d) (p : Poly A d) :
    gaussDeriv i p = pderiv i p - (2⁻¹ : ℝ) • (var i * p) := rfl

/-- The conjugated derivative preserves coefficient spaces. -/
theorem gaussDeriv_mem_coeffsIn {S : Submodule ℝ A} (i : Fin d) {p : Poly A d}
    (hp : p ∈ CoeffsIn S) : gaussDeriv i p ∈ CoeffsIn S :=
  sub_mem (pderiv_mem_coeffsIn i hp) (Submodule.smul_mem _ _ (var_mul_mem_coeffsIn i hp))

/-- The conjugated derivative of a constant. -/
theorem gaussDeriv_const (i : Fin d) (a : A) :
    gaussDeriv i (single 0 a : Poly A d) = single (Pi.single i 1) (-(2⁻¹ : ℝ) • a) := by
  simp [gaussDeriv_apply, var, single_mul_single]

/-- The operator `c + w·∇/2 - Δ` that the heat equation leaves on polynomials. -/
def leading (c : ℝ) : Poly A d →ₗ[ℝ] Poly A d :=
  c • LinearMap.id + (2⁻¹ : ℝ) • ∑ i, (LinearMap.mulLeft ℝ (var i)).comp (pderiv i)
    - ∑ i, (pderiv i).comp (pderiv i)

/-- The leading operator commutes with constant factors on the right. -/
theorem leading_mul_const (c : ℝ) (p : Poly A d) (a : A) :
    leading c (p * single 0 a) = leading c p * single 0 a := by
  simp [leading, pderiv_mul_const, mul_assoc, sub_mul, add_mul, sum_mul]

/-- The leading operator on a monomial. -/
theorem leading_single (c : ℝ) (α : Fin d → ℕ) (a : A) :
    leading c (single α a) = (c + deg α / 2) • single α a
      - ∑ i, if 2 ≤ α i then ((α i : ℝ) * (α i - 1)) • single (α - Pi.single i 2) a else 0 := by
  have h1 : ∀ i, var i * pderiv i (single α a) = (α i : ℝ) • single α a := by
    intro i
    rw [pderiv_single, var, single_mul_single, one_mul, smul_single]
    rcases Nat.eq_zero_or_pos (α i) with h | h
    · simp [h]
    · congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
        omega
      · simp [hj]
  have h2 : ∀ i, pderiv i (pderiv i (single α a)) =
      if 2 ≤ α i then ((α i : ℝ) * (α i - 1)) • single (α - Pi.single i 2) a else 0 := by
    intro i
    rw [pderiv_single, pderiv_single]
    split
    · rename_i h
      have e : α - Pi.single i 1 - Pi.single i 1 = α - Pi.single i 2 := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp only [Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hj]
      rw [smul_single, e, smul_smul, Pi.sub_apply, Pi.single_eq_same,
        Nat.cast_sub (by omega), mul_comm]
      norm_num
    · rename_i h
      rw [smul_smul, Pi.sub_apply, Pi.single_eq_same, show α i - 1 = 0 by omega]
      simp
  simp only [leading, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, h1, h2]
  rw [← Finset.sum_smul, smul_smul, ← add_smul, deg, Nat.cast_sum]
  ring_nf

/-- The solution of `leading c p = w ^ α`. -/
def solMono (c : ℝ) (α : Fin d → ℕ) : Poly A d :=
  (c + deg α / 2)⁻¹ • (single α 1 + ∑ i, if _h : 2 ≤ α i then
    ((α i : ℝ) * (α i - 1)) • solMono c (α - Pi.single i 2) else 0)
termination_by deg α
decreasing_by have := deg_sub_single_add _h; omega

/-- `solMono` solves the leading equation. -/
theorem leading_solMono {c : ℝ} (hc : 0 < c) (α : Fin d → ℕ) :
    leading c (solMono c α : Poly A d) = single α 1 := by
  induction hn : deg α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    have hne : c + (deg α : ℝ) / 2 ≠ 0 := by positivity
    rw [solMono, map_smul, map_add, leading_single, map_sum,
      show ∑ i, leading c (if _h : 2 ≤ α i then
          ((α i : ℝ) * (α i - 1)) • (solMono c (α - Pi.single i 2) : Poly A d) else 0)
        = ∑ i, if 2 ≤ α i then ((α i : ℝ) * (α i - 1)) • single (α - Pi.single i 2) 1 else 0
        from sum_congr rfl fun i _ => ?_]
    · rw [sub_add_cancel, inv_smul_smul₀ hne]
    · by_cases h : 2 ≤ α i
      · have := deg_sub_single_add h
        rw [dif_pos h, if_pos h, map_smul, ih _ (by omega) _ rfl]
      · rw [dif_neg h, if_neg h, map_zero]

/-- The coefficients of `solMono` are real. -/
theorem solMono_mem_coeffsIn (c : ℝ) (α : Fin d → ℕ) :
    (solMono c α : Poly A d) ∈ CoeffsIn (Submodule.span ℝ {(1 : A)}) := by
  induction hn : deg α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rw [solMono]
    refine Submodule.smul_mem _ _ (add_mem (single_mem_coeffsIn
      (Submodule.subset_span (Set.mem_singleton _))) (sum_mem fun i _ => ?_))
    by_cases h : 2 ≤ α i
    · have := deg_sub_single_add h
      rw [dif_pos h]
      exact Submodule.smul_mem _ _ (ih _ (by omega) _ rfl)
    · rw [dif_neg h]
      exact zero_mem _

/-- Multiplication on the right by a constant, as a linear map in the constant. -/
def constMul (q : Poly A d) : A →ₗ[ℝ] Poly A d where
  toFun a := q * single 0 a
  map_add' a b := by rw [single_add, mul_add]
  map_smul' r a := by simp [← smul_single]

/-- The solution operator of the leading equation. -/
def sol (c : ℝ) : Poly A d →ₗ[ℝ] Poly A d := polyLift fun α => constMul (solMono c α)

/-- The solution operator on a monomial. -/
theorem sol_single (c : ℝ) (α : Fin d → ℕ) (a : A) :
    sol c (single α a) = solMono c α * single 0 a := by
  simp [sol, constMul]

/-- `sol c` is a right inverse of `leading c`. -/
theorem leading_sol {c : ℝ} (hc : 0 < c) (q : Poly A d) : leading c (sol c q) = q := by
  induction q using induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single α a => rw [sol_single, leading_mul_const, leading_solMono hc, single_mul_single,
      add_zero, one_mul]

/-- The solution operator preserves coefficient spaces. -/
theorem sol_mem_coeffsIn {S : Submodule ℝ A} (c : ℝ) {q : Poly A d} (hq : q ∈ CoeffsIn S) :
    sol c q ∈ CoeffsIn S :=
  map_mem_coeffsIn (fun α a ha => by
    rw [sol_single]
    refine mul_mem_coeffsIn (T := S) (fun x hx b hb => ?_) (solMono_mem_coeffsIn c α)
      (single_mem_coeffsIn ha)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simpa using S.smul_mem r hb) hq

/-- The solution for a constant right-hand side. -/
theorem sol_const {c : ℝ} (a : A) :
    sol c (single 0 a : Poly A d) = single 0 (c⁻¹ • a) := by
  rw [sol_single, solMono]
  simp [deg, single_mul_single]

/-- The solution for a quadratic monomial on the diagonal. -/
theorem sol_single_two (c : ℝ) (i : Fin d) (a : A) :
    sol c (single (Pi.single i 2) a : Poly A d)
      = single (Pi.single i 2) ((c + 1)⁻¹ • a) + single 0 (((c + 1)⁻¹ * (2 * c⁻¹)) • a) := by
  rw [sol_single, solMono, Finset.sum_eq_single i
    (fun j _ hj => by rw [dif_neg]; simp [hj]) (by simp)]
  have e : (Pi.single i 2 : Fin d → ℕ) - Pi.single i 2 = 0 := funext fun j => Nat.sub_self _
  rw [dif_pos (by simp), Pi.single_eq_same, e, solMono]
  simp [deg, Finset.sum_pi_single', add_mul, smul_add, single_mul_single, smul_smul]
  norm_num [mul_assoc]

/-- The solution for a product of two different variables. -/
theorem sol_single_mixed (c : ℝ) {i j : Fin d} (hij : i ≠ j) (a : A) :
    sol c (single (Pi.single i 1 + Pi.single j 1) a : Poly A d)
      = single (Pi.single i 1 + Pi.single j 1) ((c + 1)⁻¹ • a) := by
  rw [sol_single, solMono, Finset.sum_eq_zero, deg_add, deg_single, deg_single]
  · norm_num [single_mul_single]
  · intro k _
    rw [dif_neg]
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · simp [hki, Pi.single_apply]
      split <;> omega

/-- The homogeneous Taylor terms of the coefficients of a Laplace type operator
`-∑ a i j ∂ᵢ∂ⱼ + ∑ b i ∂ᵢ + c` at a point where the second order part is Euclidean. -/
structure Jet (A : Type*) [Semiring A] (d : ℕ) where
  /-- The Taylor terms of the second order coefficients, by degree. -/
  a : Fin d → Fin d → ℕ → Poly A d
  /-- The Taylor terms of the first order coefficients. -/
  b : Fin d → ℕ → Poly A d
  /-- The Taylor terms of the zeroth order coefficient. -/
  c : ℕ → Poly A d

/-- The part of the operator of order `k` in the scaling `z = √t w`, on polynomials: the first order
terms enter from order one on, the zeroth order terms from order two on. -/
def Jet.step (J : Jet A d) (k : ℕ) : Poly A d →ₗ[ℝ] Poly A d :=
  -(∑ i, ∑ j, (LinearMap.mulLeft ℝ (J.a i j k)).comp ((gaussDeriv i).comp (gaussDeriv j)))
    + (if 1 ≤ k then ∑ i, (LinearMap.mulLeft ℝ (J.b i (k - 1))).comp (gaussDeriv i) else 0)
    + (if 2 ≤ k then LinearMap.mulLeft ℝ (J.c (k - 2)) else 0)

/-- The value of `Jet.step` in positive order. -/
theorem Jet.step_apply (J : Jet A d) {k : ℕ} (hk : 1 ≤ k) (p : Poly A d) :
    J.step k p = -(∑ i, ∑ j, J.a i j k * gaussDeriv i (gaussDeriv j p))
      + ∑ i, J.b i (k - 1) * gaussDeriv i p + (if 2 ≤ k then J.c (k - 2) * p else 0) := by
  simp only [Jet.step, if_pos hk]
  split <;> simp

/-- The polynomials of the parametrix. -/
def Jet.coef (J : Jet A d) : ℕ → Poly A d
  | 0 => 1
  | n + 1 => -sol (((n : ℝ) + 1) / 2) (∑ k : Fin (n + 1), J.step (k + 1) (J.coef (n - k)))
termination_by n => n
decreasing_by omega

/-- The recursion solved by the polynomials of the parametrix. -/
theorem Jet.leading_coef (J : Jet A d) (n : ℕ) :
    leading (((n : ℝ) + 1) / 2) (J.coef (n + 1))
      + ∑ k ∈ range (n + 1), J.step (k + 1) (J.coef (n - k)) = 0 := by
  rw [Jet.coef, map_neg, leading_sol (by positivity),
    Fin.sum_univ_eq_sum_range (fun k => J.step (k + 1) (J.coef (n - k))) (n + 1)]
  exact neg_add_cancel _

/-- The leading operator annihilates the zeroth polynomial. -/
theorem Jet.leading_coef_zero (J : Jet A d) : leading 0 (J.coef 0) = 0 := by
  rw [Jet.coef, AddMonoidAlgebra.one_def, leading_single]
  simp [deg]

/-- A jet is filtered by `F` when its terms lie in the steps allowed by the Clifford degree: the
second order terms in `F 0`, the first order terms in `F 2` and at the centre in `F 0`, and the
zeroth order terms in `F 2` up to degree one and in `F 4` beyond. -/
structure Jet.IsFiltered (J : Jet A d) (F : ℕ → Submodule ℝ A) : Prop where
  /-- The filtration increases. -/
  mono : Monotone F
  /-- The filtration is multiplicative. -/
  mul_mem : ∀ {i j : ℕ} {x y : A}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  /-- The unit has degree zero. -/
  one_mem : (1 : A) ∈ F 0
  /-- The second order terms are scalar. -/
  a_mem : ∀ i j m, J.a i j m ∈ CoeffsIn (F 0)
  /-- The first order terms at the centre are scalar. -/
  b_zero_mem : ∀ i, J.b i 0 ∈ CoeffsIn (F 0)
  /-- The first order terms have degree at most two. -/
  b_mem : ∀ i m, J.b i m ∈ CoeffsIn (F 2)
  /-- The zeroth order terms of low order have degree at most two. -/
  c_low_mem : ∀ m ≤ 1, J.c m ∈ CoeffsIn (F 2)
  /-- The zeroth order terms have degree at most four. -/
  c_mem : ∀ m, J.c m ∈ CoeffsIn (F 4)

namespace Jet.IsFiltered

variable {J : Jet A d} {F : ℕ → Submodule ℝ A} (h : J.IsFiltered F)
include h

/-- Products of coefficient spaces in the filtration. -/
theorem mul_mem' {e e' n : ℕ} (hn : e + e' ≤ n) {p q : Poly A d} (hp : p ∈ CoeffsIn (F e))
    (hq : q ∈ CoeffsIn (F e')) : p * q ∈ CoeffsIn (F n) :=
  mul_mem_coeffsIn (fun _ hx _ hy => h.mono hn (h.mul_mem hx hy)) hp hq

/-- The step of order one does not raise the degree. -/
theorem step_one_mem {e : ℕ} {p : Poly A d} (hp : p ∈ CoeffsIn (F e)) :
    J.step 1 p ∈ CoeffsIn (F e) := by
  rw [step_apply _ le_rfl, if_neg (by omega)]
  refine add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
    (sum_mem fun i _ => ?_)) (zero_mem _)
  · exact h.mul_mem' (zero_add e).le (h.a_mem i j 1)
      (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ hp))
  · exact h.mul_mem' (zero_add e).le (h.b_zero_mem i) (gaussDeriv_mem_coeffsIn _ hp)

/-- The steps of order two and three raise the degree by two. -/
theorem step_low_mem {e k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 3) {p : Poly A d}
    (hp : p ∈ CoeffsIn (F e)) : J.step k p ∈ CoeffsIn (F (e + 2)) := by
  rw [step_apply _ (by omega), if_pos hk]
  refine add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
    (sum_mem fun i _ => ?_)) (h.mul_mem' (by omega) (h.c_low_mem _ (by omega)) hp)
  · exact h.mul_mem' (by omega) (h.a_mem i j k)
      (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ hp))
  · exact h.mul_mem' (by omega) (h.b_mem i _) (gaussDeriv_mem_coeffsIn _ hp)

/-- The step of order `k` raises the degree by at most `k`. -/
theorem step_mem {e k : ℕ} (hk : 1 ≤ k) {p : Poly A d} (hp : p ∈ CoeffsIn (F e)) :
    J.step k p ∈ CoeffsIn (F (e + k)) := by
  rcases (show k = 1 ∨ (2 ≤ k ∧ k ≤ 3) ∨ 4 ≤ k by omega) with rfl | ⟨h1, h2⟩ | h4
  · exact coeffsIn_mono (h.mono (by omega)) (h.step_one_mem hp)
  · exact coeffsIn_mono (h.mono (by omega)) (h.step_low_mem h1 h2 hp)
  rw [step_apply _ hk, if_pos (by omega)]
  refine add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
    (sum_mem fun i _ => ?_)) (h.mul_mem' (by omega) (h.c_mem _) hp)
  · exact h.mul_mem' (by omega) (h.a_mem i j k)
      (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ hp))
  · exact h.mul_mem' (by omega) (h.b_mem i _) (gaussDeriv_mem_coeffsIn _ hp)

/-- The `n`-th polynomial of the parametrix has degree at most `n`. -/
theorem coef_mem (n : ℕ) : J.coef n ∈ CoeffsIn (F n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Jet.coef, AddMonoidAlgebra.one_def]
      exact single_mem_coeffsIn h.one_mem
    rw [Jet.coef]
    refine neg_mem (sol_mem_coeffsIn _ (sum_mem fun k _ => ?_))
    exact coeffsIn_mono (h.mono (by omega)) (h.step_mem (by omega) (ih (n - k) (by omega)))

/-- The first polynomial is scalar. -/
theorem coef_one_mem : J.coef 1 ∈ CoeffsIn (F 0) := by
  have h0 : J.coef 0 ∈ CoeffsIn (F 0) := h.coef_mem 0
  rw [Jet.coef]
  refine neg_mem (sol_mem_coeffsIn _ ?_)
  simpa using h.step_one_mem h0

end Jet.IsFiltered

/-- The leading symbols of a filtered jet: the zeroth order term at the centre is `E` below
degree two, the linear first order term is the antisymmetric matrix `B`, and the quadratic
zeroth order term is `Q` below degree four. -/
structure Jet.HasSymbols (J : Jet A d) (F : ℕ → Submodule ℝ A) (E : A)
    (B Q : Fin d → Fin d → A) : Prop extends J.IsFiltered F where
  /-- The symbol `E` has degree two. -/
  E_mem : E ∈ F 2
  /-- The entries of `B` have degree two. -/
  B_mem : ∀ i j, B i j ∈ F 2
  /-- The matrix `B` is antisymmetric. -/
  B_antisymm : ∀ i j, B j i = -B i j
  /-- The zeroth order term at the centre. -/
  c_zero : J.c 0 - single 0 E ∈ CoeffsIn (F 1)
  /-- The linear first order term. -/
  b_one : ∀ i, J.b i 1 - ∑ j, single (Pi.single j 1) (B i j) ∈ CoeffsIn (F 1)
  /-- The quadratic zeroth order term. -/
  c_two : J.c 2 - ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) (Q i j) ∈ CoeffsIn (F 3)

namespace Jet.HasSymbols

variable {J : Jet A d} {F : ℕ → Submodule ℝ A} {E : A} {B Q : Fin d → Fin d → A}
  (h : J.HasSymbols F E B Q)
include h

/-- An antisymmetric first order symbol annihilates a constant times the Gaussian. -/
theorem rotation_const_eq_zero (a : A) :
    ∑ i, (∑ j, single (Pi.single j 1) (B i j)) * gaussDeriv i (single 0 a : Poly A d) = 0 := by
  simp only [gaussDeriv_const, sum_mul, single_mul_single]
  refine (smul_eq_zero_iff_right (two_ne_zero (α := ℝ))).1 ?_
  rw [two_smul, add_eq_zero_iff_eq_neg]
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h.B_antisymm i j, add_comm (Pi.single j 1), neg_mul, single_neg]

/-- The second polynomial is `-E` below degree two. -/
theorem coef_two : J.coef 2 + single 0 E ∈ CoeffsIn (F 1) := by
  have hF := h.toIsFiltered
  have h1 : J.step 1 (J.coef 1) ∈ CoeffsIn (F 1) :=
    coeffsIn_mono (hF.mono zero_le_one) (hF.step_one_mem hF.coef_one_mem)
  have h0 : J.coef 0 = single 0 1 := by rw [Jet.coef, AddMonoidAlgebra.one_def]
  have h2 : J.step 2 (J.coef 0) - single 0 E ∈ CoeffsIn (F 1) := by
    rw [step_apply _ (by omega), if_pos le_rfl, h0, ← AddMonoidAlgebra.one_def, mul_one]
    have e : -(∑ i, ∑ j, J.a i j 2 * gaussDeriv i (gaussDeriv j (1 : Poly A d)))
        + ∑ i, J.b i 1 * gaussDeriv i 1 + J.c 0 - single 0 E
      = -(∑ i, ∑ j, J.a i j 2 * gaussDeriv i (gaussDeriv j (1 : Poly A d)))
        + ∑ i, (J.b i 1 - ∑ j, single (Pi.single j 1) (B i j)) * gaussDeriv i 1
        + (J.c 0 - single 0 E) := by
      simp only [sub_mul, sum_sub_distrib]
      rw [AddMonoidAlgebra.one_def, h.rotation_const_eq_zero]
      abel
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, e]
    have h1' : (1 : Poly A d) ∈ CoeffsIn (F 0) := single_mem_coeffsIn hF.one_mem
    refine add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
      (sum_mem fun i _ => ?_)) h.c_zero
    · exact hF.mul_mem' (by omega) (hF.a_mem i j 2)
        (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ h1'))
    · exact hF.mul_mem' (by omega) (h.b_one i) (gaussDeriv_mem_coeffsIn _ h1')
  rw [Jet.coef, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, tsub_zero, tsub_self, Nat.cast_one]
  have e : single 0 E = sol (((1 : ℝ) + 1) / 2) (single 0 E : Poly A d) := by
    rw [sol_const]; norm_num
  rw [e, neg_add_eq_sub, ← map_sub, show single 0 E - (J.step 1 (J.coef 1) + J.step 2 (J.coef 0))
    = -((J.step 2 (J.coef 0) - single 0 E) + J.step 1 (J.coef 1)) by abel]
  exact sol_mem_coeffsIn _ (neg_mem (add_mem h2 h1))

/-- The fourth polynomial is `E²/2 - ∑ Q i j w i w j / 3 - ∑ Q i i / 3` below degree four. -/
theorem coef_four :
    J.coef 4 - (single 0 ((2⁻¹ : ℝ) • (E * E) - (3⁻¹ : ℝ) • ∑ i, Q i i)
      - ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) ((3⁻¹ : ℝ) • Q i j))
      ∈ CoeffsIn (F 3) := by
  have hF := h.toIsFiltered
  have hE := h.coef_two
  set Qp : Poly A d := ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) (Q i j)
  have h1 : J.step 1 (J.coef 3) ∈ CoeffsIn (F 3) := hF.step_one_mem (hF.coef_mem 3)
  have h3 : J.step 3 (J.coef 1) ∈ CoeffsIn (F 3) :=
    coeffsIn_mono (hF.mono (by omega))
      (hF.step_low_mem (k := 3) (by omega) le_rfl hF.coef_one_mem)
  have hp2 : J.coef 2 ∈ CoeffsIn (F 2) := hF.coef_mem 2
  have h2 : J.step 2 (J.coef 2) + single 0 (E * E) ∈ CoeffsIn (F 3) := by
    have e : J.step 2 (J.coef 2) + single 0 (E * E)
      = -(∑ i, ∑ j, J.a i j 2 * gaussDeriv i (gaussDeriv j (J.coef 2)))
        + ∑ i, (J.b i 1 - ∑ j, single (Pi.single j 1) (B i j)) * gaussDeriv i (J.coef 2)
        + ∑ i, (∑ j, single (Pi.single j 1) (B i j)) * gaussDeriv i (J.coef 2 + single 0 E)
        + (J.c 0 - single 0 E) * J.coef 2 + single 0 E * (J.coef 2 + single 0 E) := by
      rw [step_apply _ (by omega), if_pos le_rfl]
      simp only [map_add, mul_add, sum_add_distrib, h.rotation_const_eq_zero, sub_mul,
        sum_sub_distrib, single_mul_single, add_zero]
      abel
    rw [e]
    refine add_mem (add_mem (add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
      (sum_mem fun i _ => ?_)) (sum_mem fun i _ => ?_)) ?_) ?_
    · exact hF.mul_mem' (by omega) (hF.a_mem i j 2)
        (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ hp2))
    · exact hF.mul_mem' (by omega) (h.b_one i) (gaussDeriv_mem_coeffsIn _ hp2)
    · exact hF.mul_mem' (by omega) (sum_mem fun j _ => single_mem_coeffsIn (h.B_mem i j))
        (gaussDeriv_mem_coeffsIn _ hE)
    · exact hF.mul_mem' (by omega) h.c_zero hp2
    · exact hF.mul_mem' (by omega) (single_mem_coeffsIn h.E_mem) hE
  have h4 : J.step 4 (J.coef 0) - Qp ∈ CoeffsIn (F 3) := by
    rw [step_apply _ (by omega), if_pos (by omega), Jet.coef, mul_one, add_sub_assoc]
    have h1' : (1 : Poly A d) ∈ CoeffsIn (F 0) := single_mem_coeffsIn hF.one_mem
    refine add_mem (add_mem (neg_mem (sum_mem fun i _ => sum_mem fun j _ => ?_))
      (sum_mem fun i _ => ?_)) h.c_two
    · exact hF.mul_mem' (by omega) (hF.a_mem i j 4)
        (gaussDeriv_mem_coeffsIn _ (gaussDeriv_mem_coeffsIn _ h1'))
    · exact hF.mul_mem' (by omega) (hF.b_mem i _) (gaussDeriv_mem_coeffsIn _ h1')
  have hQ : sol (((3 : ℝ) + 1) / 2) Qp
      = ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) ((3⁻¹ : ℝ) • Q i j)
        + single 0 ((3⁻¹ : ℝ) • ∑ i, Q i i) := by
    rw [show single 0 ((3⁻¹ : ℝ) • ∑ i, Q i i) =
        ∑ i, (single 0 ((3⁻¹ : ℝ) • Q i i) : Poly A d) from by
      rw [smul_sum]; exact map_sum (singleAddHom 0) _ _, ← sum_add_distrib]
    simp only [Qp, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have hj : ∀ j, sol (((3 : ℝ) + 1) / 2)
          (single (Pi.single i 1 + Pi.single j 1) (Q i j) : Poly A d)
        = single (Pi.single i 1 + Pi.single j 1) ((3⁻¹ : ℝ) • Q i j)
          + if i = j then single 0 ((3⁻¹ : ℝ) • Q i i) else 0 := by
      intro j
      rcases eq_or_ne i j with rfl | hij
      · rw [if_pos rfl, ← Pi.single_add, sol_single_two]
        norm_num
      · rw [if_neg hij, sol_single_mixed _ hij]
        norm_num
    simp only [hj, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [Jet.coef, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, tsub_zero,
    Nat.cast_ofNat, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, show (3 : ℕ) - 3 = 0 from rfl]
  have e : single 0 ((2⁻¹ : ℝ) • (E * E) - (3⁻¹ : ℝ) • ∑ i, Q i i)
      - ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) ((3⁻¹ : ℝ) • Q i j)
      = -sol (((3 : ℝ) + 1) / 2) (-single 0 (E * E) + Qp) := by
    rw [map_add, map_neg, hQ, sol_const, single_sub]
    norm_num
    abel
  rw [e]
  rw [neg_sub_neg, ← map_sub]
  refine sol_mem_coeffsIn _ ?_
  rw [show -single 0 (E * E) + Qp - (J.step 1 (J.coef 3) + J.step 2 (J.coef 2)
      + J.step 3 (J.coef 1) + J.step 4 (J.coef 0))
    = -(J.step 1 (J.coef 3) + (J.step 2 (J.coef 2) + single 0 (E * E))
      + J.step 3 (J.coef 1) + (J.step 4 (J.coef 0) - Qp)) by abel]
  exact neg_mem (add_mem (add_mem (add_mem h1 h2) h3) h4)

end Jet.HasSymbols

end HeatParametrix
