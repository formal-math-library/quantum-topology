/-
The linear bracket is a derivation of the bracket of densities.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Jacobi

/-!
# The linear bracket is a derivation of the bracket of densities

## Main results

* `BVTheory.WeightedAlgebra.leibniz`
-/

open scoped Manifold ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

section

variable {k n : ℕ} {E : FieldBundle n (Rn n)}

/-- The derivative in one place of a sum of arrays with coefficients. -/
theorem slotDeriv_sum_mul {ι : Type*} [Fintype ι] {F : ι → Kernel E k}
    {c : ι → (Fin k → Fin E.size) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (j : Fin k) (v : Rn n)
    (y : Fin k → Rn n) (γ : Fin k → Fin E.size) :
    slotDeriv (E := E) j v (fun y γ => ∑ i, c i γ * F i y γ) y γ =
      ∑ i, c i γ * slotDeriv j v (F i) y γ := by
  have h : ∀ i γ, ContDiff ℝ ∞ fun y => F i y γ := fun i => contDiff_pi.1 (hF i)
  rw [slotDeriv_apply _ _ (contDiff_pi.2 fun γ => ContDiff.sum fun i _ =>
    contDiff_const.mul (h i γ)), fderiv_fun_sum fun i _ =>
      ((h i γ).differentiable (by simp) _).const_mul _, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul ((h i γ).differentiable (by simp) _), smul_apply, slotDeriv_apply _ _ (hF i)]
  rfl

/-- The derivative in one place of a combination of two arrays. -/
theorem slotDeriv_smul_sub {s t : Kernel E k} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (p q : ℝ)
    (j : Fin k) (v : Rn n) :
    slotDeriv (E := E) j v (p • s - q • t) = p • slotDeriv j v s - q • slotDeriv j v t := by
  funext y
  have h1 := hs.differentiable (by simp) y
  have h2 := ht.differentiable (by simp) y
  simp only [slotDeriv, fderiv_sub (h1.const_smul p) (h2.const_smul q), fderiv_const_smul h1,
    fderiv_const_smul h2]
  rfl

end

namespace WeightedAlgebra

section

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The coefficient of `a` in the product of `e_i`, `b` and `c`. -/
def derivConst (i : Fin n) (b c a : Fin A.size) : ℝ := ∑ g, A.mul b c g * A.linearConst i g a

theorem sum_linearConst_mul_mul (i : Fin n) (b c a : Fin A.size) :
    ∑ g, A.linearConst i b g * A.mul g c a = A.derivConst i b c a := by
  simp only [linearConst, derivConst, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun g h => A.mul b c g * _)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [_root_.mul_assoc, ← Finset.mul_sum, A.mul_assoc, mul_left_comm (A.mul b c _)]

theorem derivConst_swap (i : Fin n) (b c a : Fin A.size) :
    A.derivConst i c b a = (-1) ^ (A.degree b * A.degree c) * A.derivConst i b c a := by
  simp only [derivConst, A.mul_swap b c, Finset.mul_sum, _root_.mul_assoc]

/-- The linear bracket changes the parity. -/
theorem parity_of_linearConst {i : Fin n} {b g : Fin A.size} (h : A.linearConst i b g ≠ 0) :
    A.parity g = -A.parity b := by
  rw [parity, ← A.degree_of_linearConst h, zpow_add₀ (by norm_num), zpow_one, mul_neg_one, parity]

end

variable {n : ℕ} (A : WeightedAlgebra (n + 1)) {t : Kernel A.fields 2}
  {D : Fin (n + 1) → Fin 2 → Fin 2 → (Fin 2 → Fin A.size) → ℝ}

/-- The bracket of densities after the linear bracket of the first place. -/
theorem bracket_two_applyFirst_one (ht : ContDiff ℝ ∞ t) (x : Rn (n + 1)) (a : Fin A.size)
    (hD : ∀ i p q β, D i p q β = slotDeriv (E := A.fields) p (EuclideanSpace.single i 1)
      (slotDeriv (E := A.fields) q (firstVector n) t) (fun _ => x) β) :
    A.bracket 2 (applyFirst (k := 1) (l := 1) (A.bracket 1) t) x a =
      ∑ b, ∑ c, ∑ i, -(A.parity b * A.derivConst i b c a) *
        (A.weight c * D i 0 0 ![b, c] - A.weight b * D i 0 1 ![b, c]) := by
  let F (p : Fin (n + 1) × Fin A.size) : Kernel A.fields 2 := fun y γ =>
    slotDeriv (E := A.fields) 0 (EuclideanSpace.single p.1 1) t y ![p.2, γ 1]
  have hF (p) : ContDiff ℝ ∞ (F p) :=
    contDiff_pi.2 fun γ => contDiff_pi.1 (contDiff_slotDeriv 0 _ ht) _
  have h1 : applyFirst (k := 1) (l := 1) (A.bracket 1) t = fun y γ =>
      ∑ p, A.linearConst p.1 p.2 (γ 0) * F p y γ := by
    funext y γ
    rw [applyFirst_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
    refine (slotDeriv_append ht _ _ _ _ _ _).trans ?_
    refine congrArg₂ (slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1) t) ?_ ?_ <;>
      funext j <;> fin_cases j <;> rfl
  have h2 (q : Fin 2) (g c : Fin A.size) : slotDeriv (E := A.fields) q (firstVector n)
      (applyFirst (k := 1) (l := 1) (A.bracket 1) t) (fun _ => x) ![g, c] =
        ∑ i, ∑ b, A.linearConst i b g * D i 0 q ![b, c] := by
    rw [h1]
    refine (slotDeriv_sum_mul hF q _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
    rw [hD, slotDeriv_comm _ _ _ _ ht, slotDeriv_apply _ _ (hF _),
      slotDeriv_apply _ _ (contDiff_slotDeriv _ _ ht)]
    rfl
  have h3 : A.bracket 2 (applyFirst (k := 1) (l := 1) (A.bracket 1) t) x a =
      ∑ g, ∑ c, ∑ i, ∑ b, A.parity g * A.mul g c a * A.linearConst i b g *
        (A.weight c * D i 0 0 ![b, c] - A.weight g * D i 0 1 ![b, c]) := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
    refine (congrArg₂ (fun y z => A.parity g * A.mul g c a * (A.weight c * y - A.weight g * z))
      (h2 0 g c) (h2 1 g c)).trans ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h3]
  refine (Finset.sum_congr rfl fun g _ => (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans
    Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i _ => ?_))))
  rw [← sum_linearConst_mul_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : A.linearConst i b g = 0
  · simp [h]
  · rw [A.weight_of_linearConst h, A.parity_of_linearConst h]
    ring

/-- The linear bracket after the bracket of densities. -/
theorem bracket_one_applyFirst_two (ht : ContDiff ℝ ∞ t) (x : Rn (n + 1)) (a : Fin A.size)
    (hD : ∀ i p q β, D i p q β = slotDeriv (E := A.fields) p (EuclideanSpace.single i 1)
      (slotDeriv (E := A.fields) q (firstVector n) t) (fun _ => x) β) :
    A.bracket 1 (applyFirst (k := 2) (l := 0) (A.bracket 2) t) x a =
      ∑ b, ∑ c, ∑ i, A.parity b * A.derivConst i b c a *
        (A.weight c * (D i 0 0 ![b, c] + D i 1 0 ![b, c]) -
          A.weight b * (D i 0 1 ![b, c] + D i 1 1 ![b, c])) := by
  let T (p : Fin A.size × Fin A.size) : Kernel A.fields 2 :=
    A.weight p.2 • slotDeriv (E := A.fields) 0 (firstVector n) t -
      A.weight p.1 • slotDeriv (E := A.fields) 1 (firstVector n) t
  have hT (p) : ContDiff ℝ ∞ (T p) :=
    ((contDiff_slotDeriv 0 (firstVector n) ht).const_smul (A.weight p.2)).sub
      ((contDiff_slotDeriv 1 (firstVector n) ht).const_smul (A.weight p.1))
  let F (p : Fin A.size × Fin A.size) : Kernel A.fields 1 := fun y _ =>
    T p (y ∘ fun _ => 0) ![p.1, p.2]
  have hF (p) : ContDiff ℝ ∞ (F p) := contDiff_pi.2 fun γ =>
    (contDiff_pi.1 (hT p) _).comp (contDiff_pi.2 fun _ => contDiff_apply ℝ _ 0)
  have h1 : applyFirst (k := 2) (l := 0) (A.bracket 2) t = fun y γ =>
      ∑ p, A.parity p.1 * A.mul p.1 p.2 (γ 0) * F p y γ := by
    funext y γ
    rw [applyFirst_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg _ ?_
    have e (i : Fin 2) := (slotDeriv_append (l := 0) ht i (firstVector n) (fun _ => y 0)
      (y ∘ Fin.natAdd 1) ![b, c] (γ ∘ Fin.natAdd 1)).trans
        (congrArg₂ (slotDeriv (E := A.fields) i (firstVector n) t)
          (show _ = y ∘ fun _ => 0 by funext j; fin_cases j <;> rfl)
          (show _ = ![b, c] by funext j; fin_cases j <;> rfl))
    exact congrArg₂ (fun y z => A.weight c * y - A.weight b * z) (e 0) (e 1)
  have h2 (i : Fin (n + 1)) (g : Fin A.size) : slotDeriv (E := A.fields) 0
      (EuclideanSpace.single i 1) (applyFirst (k := 2) (l := 0) (A.bracket 2) t) (fun _ => x)
        (fun _ => g) = ∑ b, ∑ c, A.parity b * A.mul b c g *
          (A.weight c * (D i 0 0 ![b, c] + D i 1 0 ![b, c]) -
            A.weight b * (D i 0 1 ![b, c] + D i 1 1 ![b, c])) := by
    rw [h1]
    refine (slotDeriv_sum_mul hF 0 _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => congrArg _ ?_
    refine (slotDeriv_comp (fun _ => (0 : Fin 1)) (fun _ => ![b, c]) (hT (b, c)) 0 _ _ _).trans ?_
    simp only [if_true, Fin.sum_univ_two, T, slotDeriv_smul_sub (contDiff_slotDeriv 0 _ ht)
      (contDiff_slotDeriv 1 _ ht), hD, Function.comp_def]
    show A.weight c * _ - A.weight b * _ + (A.weight c * _ - A.weight b * _) = _
    ring
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun g _ =>
    (congrArg _ (h2 i g)).trans ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun b _ =>
      Finset.mul_sum ..))).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
        Finset.sum_comm))).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [derivConst, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by ring

/-- The linear bracket is a derivation of the bracket of densities. -/
theorem leibniz {s : Kernel A.fields 2} (hs : ContDiff ℝ ∞ s) (x : Rn (n + 1)) (a : Fin A.size) :
    A.bracket 2 (applyFirst (k := 1) (l := 1) (A.bracket 1) s) x a +
      A.bracket 2 (applyFirst (k := 1) (l := 1) (A.bracket 1) (reindex (Equiv.swap 0 1) s)) x a +
        A.bracket 1 (applyFirst (k := 2) (l := 0) (A.bracket 2) s) x a = 0 := by
  let D (i : Fin (n + 1)) (p q : Fin 2) (β : Fin 2 → Fin A.size) : ℝ :=
    slotDeriv (E := A.fields) p (EuclideanSpace.single i 1)
      (slotDeriv (E := A.fields) q (firstVector n) s) (fun _ => x) β
  have h2 := A.bracket_two_applyFirst_one (t := reindex (Equiv.swap 0 1) s)
    (isSmoothKernel_iff_contDiff.1 ((isSmoothKernel_iff_contDiff.2 hs).reindex _)) x a
    (D := fun i p q β => koszulSign (E := A.fields) (Equiv.swap 0 1) β *
      D i ((Equiv.swap 0 1).symm p) ((Equiv.swap 0 1).symm q) (β ∘ Equiv.swap 0 1))
    fun i p q β => by
      rw [slotDeriv_reindex _ _ _ hs, slotDeriv_reindex _ _ _ (contDiff_slotDeriv _ _ hs)]
      rfl
  have k (b c : Fin A.size) : koszulSign (E := A.fields) (Equiv.swap 0 1) ![c, b] =
      A.passSign b c := by
    simp [koszulSign, Fin.prod_univ_two, passSign]
  have e (b c : Fin A.size) : (![c, b] ∘ Equiv.swap 0 1 : Fin 2 → Fin A.size) = ![b, c] := by
    funext j
    fin_cases j <;> rfl
  rw [A.bracket_two_applyFirst_one hs x a (D := D) fun _ _ _ _ => rfl, h2,
    A.bracket_one_applyFirst_two hs x a (D := D) fun _ _ _ _ => rfl,
    Finset.sum_comm (f := fun b c => ∑ i, -(A.parity b * A.derivConst i b c a) *
      (A.weight c * (koszulSign (E := A.fields) (Equiv.swap 0 1) ![b, c] * _) - _))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun i _ => ?_
  have h : A.passSign b c * A.parity c * A.derivConst i c b a =
      -(A.parity b * A.derivConst i b c a) := by
    rw [A.derivConst_swap i b c, ← _root_.mul_assoc, A.passSign_mul_parity, neg_mul]
  rw [k, e, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linear_combination (-(A.weight b * D i 1 1 ![b, c]) + A.weight c * D i 1 0 ![b, c]) * h

end WeightedAlgebra

end BVTheory
