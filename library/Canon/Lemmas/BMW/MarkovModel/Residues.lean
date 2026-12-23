import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Partial fractions of the generating functions of the quantum dimensions

For real numbers `L i`, `i < k`, put `t i = exp (i θ L i)`, `p = exp (-2 i θ)`, and let `N` be a
monic quadratic polynomial.  The rational function

`N y / (y (y ^ 2 - p)) * ∏ i, (y - p t i) (y - p / t i) / ((y - t i) (y - 1 / t i))`

has its residue at `t i` proportional to the ratio of the Weyl products at `L + 2 δ i` and at `L`,
if the short or long root factor `h` of the type is tied to `N` by
`N t (1 - p) / (t ^ 2 - 1) = κ h (L + 2) / h L`.  This is proved where the poles are simple and is
carried to all `L` at which the ratios make sense by continuity.

## Main definitions

* `BMW.Residues.phase θ L`: the number `exp (i θ L)`.
* `BMW.Residues.rowFactor θ L y`: the factor of one row.
* `BMW.Residues.weylRatio θ h L i x`: the ratio of the Weyl products when `L i` becomes `x`.

## Main results

* `BMW.Residues.partial_fraction`: the partial fraction decomposition.
-/

open Filter Topology Finset Complex

namespace BMW

namespace Residues

/-- The point `exp (i θ L)` of the unit circle. -/
noncomputable def phase (θ L : ℝ) : ℂ :=
  Complex.exp ((θ * L : ℝ) * I)

/-- Phases multiply by adding the arguments. -/
theorem phase_add (θ L M : ℝ) : phase θ (L + M) = phase θ L * phase θ M := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The phase at zero is one. -/
@[simp]
theorem phase_zero (θ : ℝ) : phase θ 0 = 1 := by simp [phase]

/-- Phases do not vanish. -/
theorem phase_ne_zero (θ L : ℝ) : phase θ L ≠ 0 :=
  Complex.exp_ne_zero _

/-- The phase at the opposite argument is the inverse. -/
theorem phase_neg (θ L : ℝ) : phase θ (-L) = (phase θ L)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← phase_add, neg_add_cancel, phase_zero])

/-- Phases are continuous in the argument. -/
theorem continuous_phase (θ : ℝ) : Continuous (phase θ) := by
  unfold phase
  fun_prop

/-- The sum of a phase and its inverse is twice a cosine. -/
theorem phase_add_phase_neg (θ L : ℝ) :
    phase θ L + phase θ (-L) = 2 * (Real.cos (θ * L) : ℂ) := by
  rw [phase, phase, Complex.ofReal_cos, Complex.two_cos]
  push_cast
  ring_nf

/-- Two equal phases have arguments that differ by a multiple of `2 π`. -/
theorem sin_eq_zero_of_phase_eq {θ A B : ℝ} (h : phase θ A = phase θ B) :
    Real.sin (θ * (A - B) / 2) = 0 := by
  have h1 : phase θ (A - B) = 1 := by
    rw [sub_eq_add_neg, phase_add, phase_neg, h, mul_inv_cancel₀ (phase_ne_zero θ B)]
  have h2 := congrArg Complex.re h1
  rw [phase, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    show θ * (A - B) = 2 * (θ * (A - B) / 2) by ring, Real.cos_two_mul'] at h2
  nlinarith [Real.sin_sq_add_cos_sq (θ * (A - B) / 2)]

/-- The factor of a row with shifted length `L` in the generating function. -/
noncomputable def rowFactor (θ L : ℝ) (y : ℂ) : ℂ :=
  (y - phase θ (L - 2)) * (y - phase θ (-L - 2)) / ((y - phase θ L) * (y - phase θ (-L)))

/-- The ratio of the Weyl products of the shifted rows after and before the row `i` is raised
from `x` to `x + 2`, where `x` is `L i` or `-L i`; `h` is the factor of the root that involves
one row only. -/
noncomputable def weylRatio (θ : ℝ) (h : ℝ → ℝ) {k : ℕ} (L : Fin k → ℝ) (i : Fin k) (x : ℝ) : ℝ :=
  h (x + 2) / h x * ∏ j ∈ univ.erase i,
    (Real.cos (θ * (x + 2)) - Real.cos (θ * L j)) / (Real.cos (θ * L i) - Real.cos (θ * L j))

/-- The factor of two rows at a node, in cosines. -/
theorem sub_mul_sub_phase (θ x M : ℝ) :
    (phase θ x - phase θ (M - 2)) * (phase θ x - phase θ (-M - 2)) =
      phase θ (-2) * phase θ x *
        (2 * ((Real.cos (θ * (x + 2)) : ℂ) - (Real.cos (θ * M) : ℂ))) := by
  rw [mul_sub 2, ← phase_add_phase_neg, ← phase_add_phase_neg, sub_eq_add_neg M,
    sub_eq_add_neg (-M), phase_add θ M, phase_add θ (-M), neg_add, phase_add θ x 2,
    phase_add θ (-x), phase_neg θ x, phase_neg θ M, phase_neg θ 2]
  have := phase_ne_zero θ x
  have := phase_ne_zero θ M
  have := phase_ne_zero θ 2
  field_simp
  ring

/-- The factor of two rows at a node, in cosines, without the shift. -/
theorem sub_mul_sub_phase' (θ x M : ℝ) :
    (phase θ x - phase θ M) * (phase θ x - phase θ (-M)) =
      phase θ x * (2 * ((Real.cos (θ * x) : ℂ) - (Real.cos (θ * M) : ℂ))) := by
  rw [mul_sub 2, ← phase_add_phase_neg, ← phase_add_phase_neg, phase_neg θ x, phase_neg θ M]
  have := phase_ne_zero θ x
  have := phase_ne_zero θ M
  field_simp
  ring

/-- A partial fraction decomposition at distinct nodes. -/
theorem sum_residue {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℂ}
    (hv : Function.Injective v) (P : Polynomial ℂ) (hP : P.degree < Fintype.card ι) {y : ℂ}
    (hy : ∀ i, y ≠ v i) :
    P.eval y / ∏ i, (y - v i) =
      ∑ i, P.eval (v i) / (∏ j ∈ univ.erase i, (v i - v j)) / (y - v i) := by
  have hne : (∏ i, (y - v i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hy i)
  rw [div_eq_iff hne]
  nth_rewrite 1 [Lagrange.eq_interpolate (f := P) (s := univ) (v := v) hv.injOn
    (by simpa using hP)]
  rw [Lagrange.eval_interpolate_not_at_node _ fun i _ => hy i, Lagrange.eval_nodal, mul_comm]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) rfl
  rw [Lagrange.nodalWeight, prod_inv_distrib]
  ring

section Identity

variable {k : ℕ} (θ : ℝ) (L : Fin k → ℝ)

/-- The nodes: the phases of `± L i`, then `0` and `± exp (-i θ)`. -/
noncomputable def node : (Fin k × Bool) ⊕ Fin 3 → ℂ :=
  Sum.elim (fun ib => phase θ (bif ib.2 then L ib.1 else -L ib.1))
    ![0, phase θ (-1), -phase θ (-1)]

/-- The product over the rows in the generating function. -/
noncomputable def rowsProd (y : ℂ) : ℂ :=
  ∏ i, rowFactor θ (L i) y

variable {θ L}

/-- The product of the row factors at `0`. -/
theorem rowsProd_zero : rowsProd θ L 0 = phase θ (-2) ^ (2 * k) := by
  have h : ∀ i, rowFactor θ (L i) 0 = phase θ (-2) ^ 2 := fun i => by
    rw [rowFactor, sub_eq_add_neg (L i), sub_eq_add_neg (-L i), phase_add θ (L i),
      phase_add θ (-L i), phase_neg θ (L i)]
    have := phase_ne_zero θ (L i)
    field_simp
    ring
  rw [rowsProd, prod_congr rfl fun i _ => h i, prod_const, card_univ, Fintype.card_fin, pow_mul]

/-- The product of the row factors at a square root of `p`. -/
theorem rowsProd_sqrt {y : ℂ} (hy : y ^ 2 = phase θ (-2))
    (hne : ∀ i, y ≠ phase θ (L i) ∧ y ≠ phase θ (-L i)) :
    rowsProd θ L y = phase θ (-2) ^ k := by
  have h : ∀ i, rowFactor θ (L i) y = phase θ (-2) := fun i => by
    rw [rowFactor, div_eq_iff (mul_ne_zero (sub_ne_zero.2 (hne i).1) (sub_ne_zero.2 (hne i).2)),
      sub_eq_add_neg (L i), sub_eq_add_neg (-L i), phase_add θ (L i), phase_add θ (-L i),
      phase_neg θ (L i), ← hy]
    have := phase_ne_zero θ (L i)
    field_simp
    ring
  rw [rowsProd, prod_congr rfl fun i _ => h i, prod_const, card_univ, Fintype.card_fin]

variable {h : ℝ → ℝ} {β γ κ : ℂ}

/-- The decomposition when the poles are simple. -/
theorem partial_fraction_of_injective (hv : Function.Injective (node θ L))
    (hc : ∀ i j, i ≠ j → Real.cos (θ * L i) ≠ Real.cos (θ * L j))
    (hN : ∀ x : ℝ, phase θ x ^ 2 ≠ 1 → h x ≠ 0 →
      (phase θ x ^ 2 + β * phase θ x + γ) * (1 - phase θ (-2)) / (phase θ x ^ 2 - 1) =
        κ * ((h (x + 2) / h x : ℝ) : ℂ))
    (hh : ∀ i, h (L i) ≠ 0 ∧ h (-L i) ≠ 0) {y : ℂ} (hy : ∀ a, y ≠ node θ L a) :
    (y ^ 2 + β * y + γ) / (y * (y ^ 2 - phase θ (-2))) * rowsProd θ L y =
      κ * phase θ (-2) ^ (k - 1) * ∑ i, ((weylRatio θ h L i (L i) : ℂ) / (y - phase θ (L i)) +
          (weylRatio θ h L i (-L i) : ℂ) / (y - phase θ (-L i))) +
        (-γ / phase θ (-2) * phase θ (-2) ^ (2 * k)) / y +
        (phase θ (-2) + β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y - phase θ (-1)) +
        (phase θ (-2) - β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y + phase θ (-1)) := by
  classical
  set p := phase θ (-2) with hp
  set s := phase θ (-1) with hs
  have hsp : s ^ 2 = p := by rw [hs, hp, sq, ← phase_add]; norm_num
  have hs0 : s ≠ 0 := phase_ne_zero _ _
  have hp0 : p ≠ 0 := phase_ne_zero _ _
  set P : Polynomial ℂ := (Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ) *
    ∏ i : Fin k, ((Polynomial.X - Polynomial.C (phase θ (L i - 2))) *
      (Polynomial.X - Polynomial.C (phase θ (-L i - 2)))) with hP
  have heval : ∀ w, P.eval w = (w ^ 2 + β * w + γ) *
      ∏ i, ((w - phase θ (L i - 2)) * (w - phase θ (-L i - 2))) := fun w => by
    simp [hP, Polynomial.eval_prod]
  have hdeg : P.degree < Fintype.card ((Fin k × Bool) ⊕ Fin 3) := by
    rw [hP]
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_lt]
    refine lt_of_le_of_lt (b := 2 + k * 2) (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (by compute_degree) ((Polynomial.natDegree_prod_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ => 2) fun i _ => by compute_degree).trans ?_)))) (by omega)
    simp
  have hden : ∀ w, ∏ a, (w - node θ L a) =
      (w * (w ^ 2 - p)) * ∏ i, ((w - phase θ (L i)) * (w - phase θ (-L i))) := fun w => by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_three]
    simp only [node, Sum.elim_inl, Sum.elim_inr, Fintype.prod_bool, cond_true, cond_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← hsp]
    ring
  have herase : ∀ a, ∏ b ∈ univ.erase a, (node θ L a - node θ L b) =
      ∏ b, if b = a then 1 else node θ L a - node θ L b := fun a => by
    rw [← mul_prod_erase univ (fun b => if b = a then 1 else node θ L a - node θ L b)
      (mem_univ a), if_pos rfl, one_mul]
    exact prod_congr rfl fun b hb => by rw [if_neg (ne_of_mem_erase hb)]
  have hbool : ∀ (i : Fin k) (b : Bool), P.eval (node θ L (Sum.inl (i, b))) /
      (∏ c ∈ univ.erase (Sum.inl (i, b)), (node θ L (Sum.inl (i, b)) - node θ L c)) =
      κ * p ^ (k - 1) * (weylRatio θ h L i (bif b then L i else -L i) : ℂ) := by
    intro i b
    set x := bif b then L i else -L i with hx
    have hcx : Real.cos (θ * x) = Real.cos (θ * L i) := by
      cases b <;> simp [hx]
    have hnode : node θ L (Sum.inl (i, b)) = phase θ x := rfl
    have hother : node θ L (Sum.inl (i, !b)) = phase θ (-x) := by
      cases b <;> simp [hx, node]
    have hopp : phase θ x - phase θ (-x) ≠ 0 := by
      rw [← hother, ← hnode]
      exact sub_ne_zero.2 (hv.ne (by cases b <;> simp))
    have hsq : phase θ x ^ 2 ≠ 1 := fun hsq => hopp (by
      rw [phase_neg, sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by rw [← sq]; exact hsq))
    have hfixed : phase θ x * (phase θ x ^ 2 - p) ≠ 0 := by
      refine mul_ne_zero (phase_ne_zero θ x) ?_
      rw [← hsp, sq_sub_sq]
      refine mul_ne_zero ?_ (sub_ne_zero.2 ?_)
      · rw [← sub_neg_eq_add, ← hnode]
        exact sub_ne_zero.2 fun e => Sum.inl_ne_inr (hv (e.trans (by simp [node, hs]) :
          node θ L (Sum.inl (i, b)) = node θ L (Sum.inr 2)))
      · rw [← hnode]
        exact fun e => Sum.inl_ne_inr (hv (e.trans (by simp [node, hs]) :
          node θ L (Sum.inl (i, b)) = node θ L (Sum.inr 1)))
    have hsplit : ∏ c, (if c = Sum.inl (i, b) then 1 else
        node θ L (Sum.inl (i, b)) - node θ L c) =
        phase θ x * (phase θ x ^ 2 - p) * ((phase θ x - phase θ (-x)) *
          ∏ j ∈ univ.erase i, ((phase θ x - phase θ (L j)) * (phase θ x - phase θ (-L j)))) := by
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_three,
        ← mul_prod_erase univ _ (mem_univ i), hnode]
      have h1 : ∏ c : Bool, (if (Sum.inl (i, c) : (Fin k × Bool) ⊕ Fin 3) = Sum.inl (i, b) then 1
          else phase θ x - node θ L (Sum.inl (i, c))) = phase θ x - phase θ (-x) := by
        rw [Fintype.prod_bool, ← hother]
        cases b <;> simp
      have h2 : ∀ j ∈ univ.erase i, ∏ c : Bool,
          (if (Sum.inl (j, c) : (Fin k × Bool) ⊕ Fin 3) = Sum.inl (i, b) then 1
            else phase θ x - node θ L (Sum.inl (j, c))) =
          (phase θ x - phase θ (L j)) * (phase θ x - phase θ (-L j)) := fun j hj => by
        simp [node, ne_of_mem_erase hj]
      rw [h1, prod_congr rfl h2]
      simp only [node, Sum.elim_inr, reduceCtorEq, if_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero,
        ← hsp, ← hs]
      ring
    have hhx : h x ≠ 0 := by cases b <;> simp [hx, (hh i).1, (hh i).2]
    rw [herase, hsplit, hnode, heval, ← mul_prod_erase univ _ (mem_univ i)]
    have hii : (phase θ x - phase θ (L i - 2)) * (phase θ x - phase θ (-L i - 2)) =
        (1 - p) * (phase θ x ^ 2 - p) := by
      rw [sub_eq_add_neg (L i), sub_eq_add_neg (-L i), phase_add θ (L i), phase_add θ (-L i),
        phase_neg θ (L i), ← hp]
      have := phase_ne_zero θ (L i)
      cases b
      · simp only [hx, cond_false, phase_neg]
        field_simp
      · simp only [hx, cond_true]
        field_simp
    rw [hii, prod_congr rfl fun j _ => sub_mul_sub_phase θ x (L j),
      prod_congr rfl fun j _ => sub_mul_sub_phase' θ x (L j), prod_mul_distrib, prod_mul_distrib,
      prod_mul_distrib, prod_const, prod_mul_distrib, prod_const, prod_const, prod_mul_distrib,
      prod_const]
    have hi := hN x hsq hhx
    have hcard : (univ.erase i).card = k - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hR : (weylRatio θ h L i x : ℂ) = ((h (x + 2) / h x : ℝ) : ℂ) *
        ((∏ j ∈ univ.erase i, ((Real.cos (θ * (x + 2)) : ℂ) - (Real.cos (θ * L j) : ℂ))) /
          ∏ j ∈ univ.erase i, ((Real.cos (θ * x) : ℂ) - (Real.cos (θ * L j) : ℂ))) := by
      rw [← prod_div_distrib, weylRatio]
      simp [hcx]
    rw [hR, hcard, ← hp]
    have hcne : ∏ j ∈ univ.erase i, ((Real.cos (θ * x) : ℂ) - (Real.cos (θ * L j) : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun j hj => by
        rw [hcx, ← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
        exact hc i j (ne_of_mem_erase hj).symm
    generalize (∏ j ∈ univ.erase i, ((Real.cos (θ * (x + 2)) : ℂ) - (Real.cos (θ * L j) : ℂ))) = A
    generalize hB : (∏ j ∈ univ.erase i, ((Real.cos (θ * x) : ℂ) - (Real.cos (θ * L j) : ℂ))) = B
    rw [hB] at hcne
    rw [show κ * p ^ (k - 1) * (((h (x + 2) / h x : ℝ) : ℂ) * (A / B)) =
      (κ * ((h (x + 2) / h x : ℝ) : ℂ)) * p ^ (k - 1) * (A / B) by ring, ← hi]
    have hxi : phase θ x - phase θ (-x) = (phase θ x ^ 2 - 1) / phase θ x := by
      rw [phase_neg, eq_div_iff (phase_ne_zero θ x), sub_mul, inv_mul_cancel₀ (phase_ne_zero θ x)]
      ring
    rw [hxi]
    obtain ⟨hx0, hx2⟩ := mul_ne_zero_iff.1 hfixed
    have : phase θ x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hsq
    field_simp
  have hrow : ∀ w, (∀ i, w ≠ phase θ (L i) ∧ w ≠ phase θ (-L i)) →
      P.eval w / ∏ i, ((w - phase θ (L i)) * (w - phase θ (-L i))) =
        (w ^ 2 + β * w + γ) * rowsProd θ L w := fun w hw => by
    rw [heval, rowsProd, mul_div_assoc, ← prod_div_distrib]
    rfl
  have hdistinct : ∀ r : Fin 3, ∀ i, node θ L (Sum.inr r) ≠ phase θ (L i) ∧
      node θ L (Sum.inr r) ≠ phase θ (-L i) := fun r i =>
    ⟨hv.ne (a₂ := Sum.inl (i, true)) (by simp), hv.ne (a₂ := Sum.inl (i, false)) (by simp)⟩
  have hfix : ∀ r : Fin 3, P.eval (node θ L (Sum.inr r)) /
      (∏ c ∈ univ.erase (Sum.inr r), (node θ L (Sum.inr r) - node θ L c)) =
      ((node θ L (Sum.inr r)) ^ 2 + β * node θ L (Sum.inr r) + γ) *
        rowsProd θ L (node θ L (Sum.inr r)) /
        ∏ r' ∈ univ.erase r, (node θ L (Sum.inr r) - node θ L (Sum.inr r')) := by
    intro r
    rw [herase, Fintype.prod_sum_type, Fintype.prod_prod_type]
    have h1 : ∀ i : Fin k, ∏ c : Bool,
        (if (Sum.inl (i, c) : (Fin k × Bool) ⊕ Fin 3) = Sum.inr r then 1
          else node θ L (Sum.inr r) - node θ L (Sum.inl (i, c))) =
        (node θ L (Sum.inr r) - phase θ (L i)) * (node θ L (Sum.inr r) - phase θ (-L i)) :=
      fun i => by simp [node]
    have h2 : ∏ r' : Fin 3, (if (Sum.inr r' : (Fin k × Bool) ⊕ Fin 3) = Sum.inr r then 1
          else node θ L (Sum.inr r) - node θ L (Sum.inr r')) =
        ∏ r' ∈ univ.erase r, (node θ L (Sum.inr r) - node θ L (Sum.inr r')) := by
      rw [← mul_prod_erase univ _ (mem_univ r), if_pos rfl, one_mul]
      exact prod_congr rfl fun b hb => by simp [ne_of_mem_erase hb]
    rw [prod_congr rfl fun i _ => h1 i, h2, ← div_div, hrow _ (hdistinct r)]
  have hmain := sum_residue hv P hdeg hy
  rw [hden, mul_comm (y * (y ^ 2 - p)), ← div_div,
    hrow y fun i => ⟨hy (Sum.inl (i, true)), hy (Sum.inl (i, false))⟩] at hmain
  rw [div_mul_eq_mul_div, hmain, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_sum,
    Fin.sum_univ_three, add_assoc (Finset.sum _ _), add_assoc (Finset.sum _ _)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, hbool, hbool]
    simp only [node, Sum.elim_inl, cond_true, cond_false]
    ring
  · rw [hfix, hfix, hfix]
    have e0 : node θ L (Sum.inr 0) = 0 := rfl
    have e1 : node θ L (Sum.inr 1) = s := rfl
    have e2 : node θ L (Sum.inr 2) = -s := rfl
    have hw1 : rowsProd θ L s = p ^ k := rowsProd_sqrt hsp fun i => e1 ▸ hdistinct 1 i
    have hw2 : rowsProd θ L (-s) = p ^ k :=
      rowsProd_sqrt ((neg_sq s).trans hsp) fun i => e2 ▸ hdistinct 2 i
    rw [show (univ.erase (0 : Fin 3)) = {1, 2} from rfl,
      show (univ.erase (1 : Fin 3)) = {0, 2} from rfl,
      show (univ.erase (2 : Fin 3)) = {0, 1} from rfl,
      prod_pair (by decide), prod_pair (by decide), prod_pair (by decide), e0, e1, e2, hw1, hw2,
      rowsProd_zero, ← hp, show (0 - s) * (0 - -s) = -p by rw [← hsp]; ring,
      show (s - 0) * (s - -s) = 2 * p by rw [← hsp]; ring,
      show (-s - 0) * (-s - s) = 2 * p by rw [← hsp]; ring, sub_zero, sub_neg_eq_add, neg_sq,
      hsp]
    ring

/-- A function with an isolated zero on a line: if `b ≠ 0`, then `sin (a + b t) ≠ 0` for all small
`t ≠ 0`. -/
theorem eventually_sin_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.sin (a + b * t) ≠ 0 := by
  by_cases ha : Real.sin a = 0
  · have hd : HasDerivAt (fun t => Real.sin (a + b * t)) (Real.cos (a + b * 0) * (b * 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).sin
    refine hd.eventually_ne ?_
    rw [mul_zero, add_zero, mul_one]
    refine mul_ne_zero (fun hc => ?_) hb
    have := Real.sin_sq_add_cos_sq a
    rw [ha, hc] at this
    norm_num at this
  · have hc : Continuous fun t : ℝ => Real.sin (a + b * t) := by fun_prop
    exact ((hc.tendsto' 0 (Real.sin a) (by simp)).eventually_ne ha).filter_mono
      nhdsWithin_le_nhds

/-- Along the line `L i + (i + 1) t` the poles are simple for small `t ≠ 0`. -/
theorem eventually_injective_node (hθ : θ ≠ 0) (L : Fin k → ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective (node θ fun i => L i + ((i : ℕ) + 1) * t) := by
  have hpair : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ a b : Fin k × Bool, a ≠ b →
      Real.sin (θ * ((bif a.2 then (L a.1 + ((a.1 : ℕ) + 1) * t)
        else -(L a.1 + ((a.1 : ℕ) + 1) * t)) -
        (bif b.2 then (L b.1 + ((b.1 : ℕ) + 1) * t) else -(L b.1 + ((b.1 : ℕ) + 1) * t))) / 2) ≠
        0 := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    set ca : ℝ := bif a.2 then 1 else -1
    set cb : ℝ := bif b.2 then 1 else -1
    have hb : θ * (ca * ((a.1 : ℕ) + 1) - cb * ((b.1 : ℕ) + 1)) / 2 ≠ 0 := by
      refine div_ne_zero (mul_ne_zero hθ fun he => hab ?_) two_ne_zero
      obtain ⟨i, u⟩ := a
      obtain ⟨j, w⟩ := b
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      cases u <;> cases w <;> simp [ca, cb] at he <;>
        first
          | (exfalso; linarith)
          | exact Prod.ext (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))) rfl
    filter_upwards [eventually_sin_ne_zero (θ * (ca * L a.1 - cb * L b.1) / 2) hb] with t ht _
    convert ht using 2
    simp only [ca, cb]
    cases a.2 <;> cases b.2 <;> simp <;> ring_nf
  have hfixed : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ a : Fin k × Bool,
      Real.sin (θ * ((bif a.2 then (L a.1 + ((a.1 : ℕ) + 1) * t)
        else -(L a.1 + ((a.1 : ℕ) + 1) * t)) + 1)) ≠ 0 := by
    refine eventually_all.2 fun a => ?_
    set ca : ℝ := bif a.2 then 1 else -1
    have hca : ca ≠ 0 := by unfold ca; cases a.2 <;> simp
    filter_upwards [eventually_sin_ne_zero (θ * (ca * L a.1 + 1))
      (b := θ * ca * ((a.1 : ℕ) + 1)) (mul_ne_zero (mul_ne_zero hθ hca) (by positivity))] with t ht
    convert ht using 2
    simp only [ca]
    cases a.2 <;> simp <;> ring_nf
  filter_upwards [hpair, hfixed] with t ht ht'
  have hs0 : phase θ (-1) ≠ 0 := phase_ne_zero θ (-1)
  have key : ∀ (a : Fin k × Bool) (r : Fin 3),
      node θ (fun i => L i + ((i : ℕ) + 1) * t) (Sum.inl a) ≠
        node θ (fun i => L i + ((i : ℕ) + 1) * t) (Sum.inr r) := by
    intro a r e
    have h2 := congrArg (fun w : ℂ => w ^ 2) e
    fin_cases r
    · exact phase_ne_zero _ _ e
    all_goals
      refine ht' a ?_
      simp [node, sq, ← phase_add] at h2
      rw [← sin_eq_zero_of_phase_eq h2]
      congr 1
      ring_nf
  rintro (a | r) (b | r') e
  · by_contra hne
    exact ht a b (fun e' => hne (by rw [e'])) (sin_eq_zero_of_phase_eq e)
  · exact absurd e (key a r')
  · exact absurd e.symm (key b r)
  · have h2 : phase θ (-1) ≠ -phase θ (-1) := fun h => hs0 (by linear_combination h / 2)
    have : r = r' := by
      fin_cases r <;> fin_cases r' <;>
        first
          | rfl
          | (exfalso; simp [node, hs0, hs0.symm, h2, h2.symm] at e)
    rw [this]

/-- **The partial fraction decomposition of the generating function of the quantum dimensions.**
It holds at every `L` whose cosines are distinct and where the root factors do not vanish, at
every `y` that is none of the poles. -/
theorem partial_fraction (hθ : θ ≠ 0) (hcont : Continuous h)
    (hc : ∀ i j, i ≠ j → Real.cos (θ * L i) ≠ Real.cos (θ * L j))
    (hN : ∀ x : ℝ, phase θ x ^ 2 ≠ 1 → h x ≠ 0 →
      (phase θ x ^ 2 + β * phase θ x + γ) * (1 - phase θ (-2)) / (phase θ x ^ 2 - 1) =
        κ * ((h (x + 2) / h x : ℝ) : ℂ))
    (hh : ∀ i, h (L i) ≠ 0 ∧ h (-L i) ≠ 0) {y : ℂ} (hy : ∀ a, y ≠ node θ L a) :
    (y ^ 2 + β * y + γ) / (y * (y ^ 2 - phase θ (-2))) * rowsProd θ L y =
      κ * phase θ (-2) ^ (k - 1) * ∑ i, ((weylRatio θ h L i (L i) : ℂ) / (y - phase θ (L i)) +
          (weylRatio θ h L i (-L i) : ℂ) / (y - phase θ (-L i))) +
        (-γ / phase θ (-2) * phase θ (-2) ^ (2 * k)) / y +
        (phase θ (-2) + β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y - phase θ (-1)) +
        (phase θ (-2) - β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y + phase θ (-1)) := by
  set M : ℝ → Fin k → ℝ := fun t i => L i + ((i : ℕ) + 1) * t with hM
  have hM0 : M 0 = L := by simp [hM]
  have hMi : ∀ i, Continuous fun t => M t i := fun i => by unfold M; fun_prop
  have hph := continuous_phase θ
  have hcos : ∀ i, Continuous fun t => Real.cos (θ * M t i) := fun i => by
    have := hMi i; fun_prop
  have hyi : ∀ i, y - phase θ (L i) ≠ 0 ∧ y - phase θ (-L i) ≠ 0 := fun i =>
    ⟨sub_ne_zero.2 (hy (Sum.inl (i, true))), sub_ne_zero.2 (hy (Sum.inl (i, false)))⟩
  have hrows : ContinuousAt (fun t => rowsProd θ (M t) y) 0 := by
    refine tendsto_finsetProd _ fun i _ => ?_
    refine ContinuousAt.div (by have := hMi i; fun_prop) (by have := hMi i; fun_prop) ?_
    rw [hM0]
    exact mul_ne_zero (hyi i).1 (hyi i).2
  have hW : ∀ (i : Fin k) (f : ℝ → ℝ), Continuous f → h (f 0) ≠ 0 →
      ContinuousAt (fun t => weylRatio θ h (M t) i (f t)) 0 := by
    intro i f hf hf0
    refine ContinuousAt.mul ?_ (tendsto_finsetProd _ fun j hj => ?_)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hf0
    · refine ContinuousAt.div (by have := hcos j; fun_prop) (by have := hcos i; have := hcos j; fun_prop) ?_
      rw [hM0, sub_ne_zero]
      exact hc i j (ne_of_mem_erase hj).symm
  have hsum : ContinuousAt (fun t => ∑ i,
      ((weylRatio θ h (M t) i (M t i) : ℂ) / (y - phase θ (M t i)) +
        (weylRatio θ h (M t) i (-M t i) : ℂ) / (y - phase θ (-M t i)))) 0 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 := Complex.continuous_ofReal.continuousAt.comp
      (hW i (fun t => M t i) (hMi i) (by rw [hM0]; exact (hh i).1))
    have h2 := Complex.continuous_ofReal.continuousAt.comp
      (hW i (fun t => -M t i) (hMi i).neg (by rw [hM0]; exact (hh i).2))
    have := hMi i
    exact (h1.div (by fun_prop) (by rw [hM0]; exact (hyi i).1)).add
      (h2.div (by fun_prop) (by rw [hM0]; exact (hyi i).2))
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (y ^ 2 + β * y + γ) / (y * (y ^ 2 - phase θ (-2))) * rowsProd θ (M t) y =
      κ * phase θ (-2) ^ (k - 1) * ∑ i,
          ((weylRatio θ h (M t) i (M t i) : ℂ) / (y - phase θ (M t i)) +
            (weylRatio θ h (M t) i (-M t i) : ℂ) / (y - phase θ (-M t i))) +
        (-γ / phase θ (-2) * phase θ (-2) ^ (2 * k)) / y +
        (phase θ (-2) + β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y - phase θ (-1)) +
        (phase θ (-2) - β * phase θ (-1) + γ) / (2 * phase θ (-2)) * phase θ (-2) ^ k /
          (y + phase θ (-1)) := by
    have hne : ∀ {f : ℝ → ℝ} {a : ℝ}, Continuous f → f 0 ≠ a → ∀ᶠ t in 𝓝 0, f t ≠ a :=
      fun hf h0 => hf.continuousAt.eventually_ne h0
    have hc' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j →
        Real.cos (θ * M t i) ≠ Real.cos (θ * M t j) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      filter_upwards [hne (a := 0) ((hcos i).sub (hcos j))
        (by rw [Pi.sub_apply, hM0, sub_ne_zero]; exact hc i j hij)] with t ht _
      exact sub_ne_zero.1 ht
    have hh' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, h (M t i) ≠ 0 ∧ h (-M t i) ≠ 0 :=
      eventually_all.2 fun i =>
        (hne (hcont.comp (hMi i)) (by simpa [hM0] using (hh i).1)).and
          (hne (hcont.comp (hMi i).neg) (by simpa [hM0] using (hh i).2))
    have hy' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, y ≠ node θ (M t) a := by
      refine eventually_all.2 ?_
      rintro (⟨i, b⟩ | r)
      · refine ((Continuous.continuousAt ?_).eventually_ne ?_).mono fun t ht => Ne.symm ht
        · have := hMi i
          cases b <;> simp only [node, Sum.elim_inl, cond_false, cond_true] <;> fun_prop
        · rw [hM0]; exact (hy _).symm
      · exact Eventually.of_forall fun t => hy (Sum.inr r)
    filter_upwards [eventually_injective_node hθ L, hc'.filter_mono nhdsWithin_le_nhds,
      hh'.filter_mono nhdsWithin_le_nhds, hy'.filter_mono nhdsWithin_le_nhds] with t t1 t2 t3 t4
    exact partial_fraction_of_injective t1 t2 hN t3 t4
  have hL := ((continuousAt_const (y := (y ^ 2 + β * y + γ) / (y * (y ^ 2 - phase θ (-2))))).mul
    hrows).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hR := (((((continuousAt_const (y := κ * phase θ (-2) ^ (k - 1))).mul hsum).add
    (continuousAt_const (y := (-γ / phase θ (-2) * phase θ (-2) ^ (2 * k)) / y))).add
    (continuousAt_const (y := (phase θ (-2) + β * phase θ (-1) + γ) / (2 * phase θ (-2)) *
      phase θ (-2) ^ k / (y - phase θ (-1))))).add
    (continuousAt_const (y := (phase θ (-2) - β * phase θ (-1) + γ) / (2 * phase θ (-2)) *
      phase θ (-2) ^ k / (y + phase θ (-1))))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have := tendsto_nhds_unique (hL.congr' hev) hR
  simpa [hM0] using this

end Identity

end Residues

end BMW
