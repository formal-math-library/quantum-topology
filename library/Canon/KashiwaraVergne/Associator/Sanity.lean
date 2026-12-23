import Canon.KashiwaraVergne.Associator
import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KZAssociator.Drinfeld
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.OppositeOrder
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.Swap
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.ZetaValues

/-!
# Tests for Drinfeld associators

Values and properties of `KV.shuffles`, `KV.Ass.IsGroupLike`, `KV.assocAut` and
`KV.IsDrinfeldAssociator`, and of the two sides of the hexagon and pentagon equations: the
group-like series `1` and `e^x`, the operators `Φ^{i,j,k}` for `Φ = 1`, `A`, `B`, `e^A`, the
failure of the hexagon equation for `Φ = 1`, and the terms of degree at most two of every
Drinfeld associator, `Φ = 1 - [A, B] / 24 + ⋯`, whose operator `Φ^{1,2,3}` is the exponential
of a tangential derivation. The second hexagon equation is the first one with the strands `1` and
`3` exchanged; the pentagon equation does not follow from the other conditions. One section links
the notions with `Associator.IsGroupLike` and `Associator.IsDrinfeldAssociator`, which describe
group-like series by the coproduct and Drinfeld associators by relations in the algebra of
horizontal chord diagrams: a Drinfeld associator `Ψ` with parameter `μ ≠ 0` in that sense gives the
Drinfeld associator `Ψ(μ⁻¹ B, μ⁻¹ A)` in the sense of `KV.IsDrinfeldAssociator`, for `μ = 1` all
of these arise so, and the Knizhnik–Zamolodchikov associator gives a Drinfeld associator with
complex coefficients.
-/

namespace KV.AssociatorSanity

open KV Ass IsDrinfeldAssociator

variable {K : Type*} [Field K]

/-! ### Shuffles -/

/-- The two shuffles of two letters. -/
theorem shuffles_singleton {X : Type*} (a b : X) : shuffles [a] [b] = [[a, b], [b, a]] :=
  rfl

/-- The three shuffles of a word of two letters with a letter. -/
theorem shuffles_pair_singleton {X : Type*} (a b c : X) :
    shuffles [a, b] [c] = [[a, b, c], [a, c, b], [c, a, b]] :=
  rfl

/-- The count of shuffles, for the recursion step that peels the first letter of the first
word. -/
theorem length_shufflesAux {X : Type*} (a : X) (u : List X) (r : List X → List (List X))
    (hr : ∀ v, (r v).length = (u.length + v.length).choose u.length) (v : List X) :
    (shufflesAux a u r v).length = (u.length + 1 + v.length).choose (u.length + 1) := by
  induction v with
  | nil => simp [shufflesAux]
  | cons b v ih =>
    simp only [shufflesAux, List.length_append, List.length_map, hr, ih, List.length_cons]
    rw [show u.length + 1 + (v.length + 1) = (u.length + 1 + v.length) + 1 by ring,
      Nat.choose_succ_succ, show u.length + (v.length + 1) = u.length + 1 + v.length by ring]

/-- Two words of lengths `p` and `q` have `(p + q).choose p` shuffles. -/
theorem length_shuffles {X : Type*} (u v : List X) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u generalizing v with
  | nil => simp [shuffles]
  | cons a u ih => exact length_shufflesAux a u (shuffles u) ih v

/-! ### Group-like series -/

/-- The series `1` is group-like. -/
theorem isGroupLike_one {X : Type*} : Ass.IsGroupLike (1 : Ass K X) := by
  classical
  refine ⟨by simp [coeff_one], fun u v => ?_⟩
  simp only [coeff_one]
  by_cases hu : u = []
  · subst hu
    simp [shuffles]
  · rw [if_neg hu, zero_mul]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hlen := length_of_mem_shuffles u v w hw
    rw [if_neg]
    intro h
    subst h
    have : u.length = 0 := by simp at hlen; omega
    exact hu (List.length_eq_zero_iff.mp this)

/-- The exponential `e^x` of a letter, with rational coefficients, is group-like: the two sides
of the condition for words of lengths `p` and `q` are `1 / (p! q!)` and
`(p + q).choose p / (p + q)!`. -/
theorem isGroupLike_exp_gen :
    Ass.IsGroupLike (GradedCompletion.exp (gen () : Ass ℚ Unit)) := by
  have hc : ∀ w : List Unit, coeff w (GradedCompletion.exp (gen () : Ass ℚ Unit)) =
      (w.length.factorial : ℚ)⁻¹ := by
    intro w
    have h := coeff_exp_gen (K := ℚ) () w
    rwa [if_pos (List.ext_get (by simp) fun _ _ _ => rfl : w = List.replicate w.length ())] at h
  refine ⟨by simp [hc], fun u v => ?_⟩
  have hsum : ((shuffles u v).map fun w =>
      coeff w (GradedCompletion.exp (gen () : Ass ℚ Unit))) =
      List.replicate ((u.length + v.length).choose u.length)
        (((u.length + v.length).factorial : ℚ)⁻¹) := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, length_shuffles], fun c hc' => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc'
    rw [hc, length_of_mem_shuffles u v w hw]
  rw [hsum, List.sum_replicate, hc, hc, nsmul_eq_mul]
  have h1 : ((u.length.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((v.length.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (((u.length + v.length).factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((u.length + v.length).choose u.length : ℚ) * (u.length.factorial : ℚ) *
      (v.length.factorial : ℚ) = ((u.length + v.length).factorial : ℚ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial u.length v.length
    rw [Nat.add_comm, Nat.choose_symm_add] at this
    rw [Nat.add_comm u.length v.length]
    exact_mod_cast this
  field_simp
  rw [← h4]
  ring

/-- The series `0` is not group-like. -/
theorem not_isGroupLike_zero {X : Type*} : ¬ Ass.IsGroupLike (0 : Ass K X) := by
  intro h
  simpa using h.1

/-- The series `0` with rational coefficients is not group-like: the constant term of a
group-like series is `1`, although both sides of the condition on the coefficients vanish for
the series `0`. -/
theorem not_isGroupLike_zero_rat : ¬ Ass.IsGroupLike (0 : Ass ℚ (Fin 2)) :=
  not_isGroupLike_zero

/-- The series `1 + x` is not group-like. -/
theorem not_isGroupLike_one_add_gen : ¬ Ass.IsGroupLike (1 + gen () : Ass K Unit) := by
  intro h
  have h2 := h.2 [()] [()]
  simp [shuffles, shufflesAux, coeff_one, coeff_gen] at h2

/-- In a group-like series the coefficient of `x x` is half the square of the coefficient of
`x`. -/
theorem IsGroupLike.coeff_sq {X : Type*} {Φ : Ass K X} (h : Ass.IsGroupLike Φ) (x : X) :
    coeff [x] Φ * coeff [x] Φ = 2 * coeff [x, x] Φ :=
  _root_.KV.Ass.IsGroupLike.coeff_sq h x

/-- In a group-like series the coefficients of `x y` and `y x` add up to the product of the
coefficients of `x` and `y`. -/
theorem IsGroupLike.coeff_add_coeff {X : Type*} {Φ : Ass K X} (h : Ass.IsGroupLike Φ) (x y : X) :
    coeff [x, y] Φ + coeff [y, x] Φ = coeff [x] Φ * coeff [y] Φ :=
  _root_.KV.Ass.IsGroupLike.coeff_add_coeff h x y

/-! ### The operators `Φ^{i,j,k}` -/

/-- For `Φ = 1` the operator `Φ^{i,j,k}` is the identity. -/
theorem assocAut_one {n : ℕ} (i j k : Fin n) : assocAut (1 : Ass K (Fin 2)) i j k = 1 :=
  opEval_one _

/-- For `Φ = A` the operator `Φ^{i,j,k}` is the derivation of `t^{i,j}`. -/
theorem assocAut_gen_zero {n : ℕ} (i j k : Fin n) :
    assocAut (gen 0 : Ass K (Fin 2)) i j k = tupleDer (infBraid K n i j) :=
  opEval_gen _ 0

/-- For `Φ = B` the operator `Φ^{i,j,k}` is the derivation of `t^{j,k}`. -/
theorem assocAut_gen_one {n : ℕ} (i j k : Fin n) :
    assocAut (gen 1 : Ass K (Fin 2)) i j k = tupleDer (infBraid K n j k) :=
  opEval_gen _ 1

/-- At coinciding strands `i = j` the derivation of `t^{i,i}` is zero: for `Φ = A` the
operator `Φ^{i,i,k}` is zero. -/
theorem assocAut_gen_zero_self {n : ℕ} (i k : Fin n) :
    assocAut (gen 0 : Ass K (Fin 2)) i i k = 0 := by
  rw [assocAut_gen_zero, ← tupleDer_zero]
  apply tupleDer_congr
  intro l
  by_cases hl : l = i <;> simp [infBraid, hl]

/-- For `Φ = A` the operator `Φ^{1,2,3}` sends `x_1` to `[x_1, x_2]`, in which `x_1 x_2` has
coefficient `1`: the first variable of `Φ` is replaced by `t^{1,2}`, not by `t^{2,3}`, which
kills `x_1`. -/
theorem coeff_assocAut_gen_zero :
    coeff [0, 1] (assocAut (gen 0 : Ass ℚ (Fin 2)) (0 : Fin 3) 1 2 (gen 0)) = 1 := by
  rw [assocAut_gen_zero]
  simp [tupleDer_gen, infBraid, coeff_gen_mul, coeff_gen]

/-- For `Φ = B` the operator `Φ^{1,2,3}` sends `x_2` to `[x_2, x_3]`, in which `x_2 x_3` has
coefficient `1`: the second variable of `Φ` is replaced by `t^{2,3}`, not by `t^{1,3}`, which
kills `x_2`. -/
theorem coeff_assocAut_gen_one :
    coeff [1, 2] (assocAut (gen 1 : Ass ℚ (Fin 2)) (0 : Fin 3) 1 2 (gen 1)) = 1 := by
  rw [assocAut_gen_one]
  simp [tupleDer_gen, infBraid, coeff_gen_mul, coeff_gen]

/-- `Φ ↦ Φ^{i,j,k}` sends products of series to composites of operators. -/
theorem assocAut_mul {n : ℕ} (Φ Ψ : Ass K (Fin 2)) (i j k : Fin n) :
    assocAut (Φ * Ψ) i j k = assocAut Φ i j k * assocAut Ψ i j k :=
  opEval_mul (raisesDegree_pair _ _) Φ Ψ

/-- For the group-like series `Φ = e^A` the operator `Φ^{i,j,k}` is the tangential automorphism
`exp (t^{i,j})`. -/
theorem assocAut_exp_gen_zero [CharZero K] {n : ℕ} (i j k : Fin n) :
    assocAut (GradedCompletion.exp (gen 0 : Ass K (Fin 2))) i j k = tanExp (infBraid K n i j) := by
  have h : (![tupleDer (infBraid K n i j), tupleDer (infBraid K n j k)] : Fin 2 → _) =
      fun y => tupleDer (![infBraid K n i j, infBraid K n j k] y) := by
    funext y; fin_cases y <;> rfl
  unfold assocAut
  rw [h]
  exact opEval_exp_gen _ 0

/-- For the group-like series `Φ = e^B` the operator `Φ^{i,j,k}` is the tangential automorphism
`exp (t^{j,k})`. -/
theorem assocAut_exp_gen_one [CharZero K] {n : ℕ} (i j k : Fin n) :
    assocAut (GradedCompletion.exp (gen 1 : Ass K (Fin 2))) i j k = tanExp (infBraid K n j k) := by
  have h : (![tupleDer (infBraid K n i j), tupleDer (infBraid K n j k)] : Fin 2 → _) =
      fun y => tupleDer (![infBraid K n i j, infBraid K n j k] y) := by
    funext y; fin_cases y <;> rfl
  unfold assocAut
  rw [h]
  exact opEval_exp_gen _ 1

/-! ### The half exponentials -/

/-- `e^{a/2} e^{a/2} = e^a`. -/
theorem expHalf_mul_self [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    expHalf a * expHalf a = tanExp a := by
  unfold expHalf
  rw [← tanExp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  norm_num

/-- The coefficient of `x y` in `e^{t/2}(x)`, for `t = (y, x)`, is `1 / 2`. -/
theorem coeff_expHalf_infBraid :
    coeff [0, 1] (expHalf (infBraid ℚ 2 0 1) (gen 0)) = 1 / 2 := by
  unfold expHalf
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_smul, tupleDer_gen, tupleDer_mul, infBraid,
    coeff_mul, coeff_gen]

/-! ### The hexagon and pentagon equations -/

/-- For `Φ = 1` and the strands `1, 1, 2` the hexagon equation reads `e^t = e^{t/2} e^{t/2}`,
and holds. -/
theorem hexagonDefect_one_degenerate [CharZero K] :
    hexagonDefect (n := 2) (1 : Ass K (Fin 2)) ![0, 0, 1] = 0 := by
  have h : expHalf (infBraid K 2 0 1 + infBraid K 2 0 1) = tanExp (infBraid K 2 0 1) := by
    unfold expHalf
    rw [← two_smul K (infBraid K 2 0 1), smul_smul]
    norm_num
  simp only [hexagonDefect, assocAut_one, mul_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [expHalf_mul_self, h]
  exact LinearMap.ext fun f => by simp

/-- For `Φ = 1` the two sides of the first hexagon equation, applied to `x`, agree in degree
two: both have the term `[x, z] / 2`. -/
theorem coeff_hexagonDefect_one_xz :
    coeff [0, 2] (hexagonDefect (n := 3) (1 : Ass ℚ (Fin 2)) ![0, 1, 2] (gen 0)) = 0 := by
  have h23 : expHalf (infBraid ℚ 3 1 2) (gen 0) = gen 0 := by
    unfold expHalf
    exact tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_smul, tupleDer_gen, infBraid])
  simp only [hexagonDefect, assocAut_one, mul_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    LinearMap.sub_apply, Module.End.mul_apply, h23, map_sub]
  unfold expHalf
  rw [coeff_tanExp, coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_smul, tupleDer_add, tupleDer_gen, tupleDer_mul,
    infBraid, coeff_mul, coeff_gen]

/-- For `Φ = 1` the two sides of the first hexagon equation, applied to `x`, differ in degree
three: `e^{(t^{1,3} + t^{2,3})/2}(x)` has the term `[x, [z, y]] / 8`, in which `x z y` has
coefficient `1 / 8`, and `e^{t^{1,3}/2} e^{t^{2,3}/2}(x)` has no such term. -/
theorem coeff_hexagonDefect_one_xzy [CharZero K] :
    coeff [0, 2, 1] (hexagonDefect (n := 3) (1 : Ass K (Fin 2)) ![0, 1, 2] (gen 0)) = 1 / 8 := by
  have h23 : expHalf (infBraid K 3 1 2) (gen 0) = gen 0 := by
    unfold expHalf
    exact tanExp_apply_of_tupleDer_eq_zero _ (by simp [tupleDer_smul, tupleDer_gen, infBraid])
  simp only [hexagonDefect, assocAut_one, mul_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    LinearMap.sub_apply, Module.End.mul_apply, h23, map_sub]
  unfold expHalf
  rw [coeff_tanExp, coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_smul, tupleDer_add, tupleDer_gen, tupleDer_mul,
    infBraid, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, smul_sub, smul_add, coeff_gen_mul,
    coeff_mul_gen, coeff_gen, Nat.factorial]
  norm_num

/-- For the group-like series `Φ = e^A` the five factors of the right side of the hexagon equation
are tangential automorphisms, whose derivations `t^{2,1}`, `t^{1,3} / 2`, `t^{1,3}`, `t^{2,3} / 2`
and `t^{3,2}` add up in degree two, while the left side gives `(t^{1,3} + t^{2,3}) / 2`: on `x`
the coefficient of `x z` in the difference is `1 / 2 - 3 / 2 = -1`. -/
theorem coeff_hexagonDefect_exp_gen [CharZero K] :
    coeff [0, 2] (hexagonDefect (n := 3) (GradedCompletion.exp (gen 0 : Ass K (Fin 2))) ![0, 1, 2]
      (gen 0)) = -1 := by
  have h0 : (gen 0 : Ass K (Fin 3)) - (gen 0 + 0) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 3)) 3 := by simp
  obtain ⟨h1, h1'⟩ := tanExp_sub_gen_add_mem (infBraid K 3 2 1) h0 (Submodule.zero_mem _)
  obtain ⟨h2, h2'⟩ := tanExp_sub_gen_add_mem ((1 / 2 : K) • infBraid K 3 1 2) h1 h1'
  obtain ⟨h3, h3'⟩ := tanExp_sub_gen_add_mem (infBraid K 3 0 2) h2 h2'
  obtain ⟨h4, h4'⟩ := tanExp_sub_gen_add_mem ((1 / 2 : K) • infBraid K 3 0 2) h3 h3'
  obtain ⟨h5, -⟩ := tanExp_sub_gen_add_mem (infBraid K 3 1 0) h4 h4'
  obtain ⟨hL, -⟩ := tanExp_sub_gen_add_mem
    ((1 / 2 : K) • (infBraid K 3 0 2 + infBraid K 3 1 2)) h0 (Submodule.zero_mem _)
  simp only [hexagonDefect, expHalf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, LinearMap.sub_apply,
    Module.End.mul_apply, map_sub]
  rw [assocAut_exp_gen_zero, assocAut_exp_gen_zero, assocAut_exp_gen_zero]
  rw [coeff_eq_of_sub_mem_degreeGE h5 (by simp), coeff_eq_of_sub_mem_degreeGE hL (by simp)]
  simp [tupleDer_smul, tupleDer_add, tupleDer_gen, infBraid, coeff_mul, coeff_gen,
    Finset.sum_range_succ]

/-- For the group-like series `Φ = e^B` the derivations of `Φ^{2,1,3}`, `Φ^{1,3,2}` and `Φ^{3,2,1}`
are `t^{1,3}`, `t^{3,2}` and `t^{2,1}`: in degree two the difference of the two sides of the hexagon
equation is `-(t^{1,2} + t^{1,3} + t^{2,3})`, which takes `x` to `-[x, y] - [x, z]`. -/
theorem coeff_hexagonDefect_exp_gen_one [CharZero K] :
    coeff [0, 1] (hexagonDefect (n := 3) (GradedCompletion.exp (gen 1 : Ass K (Fin 2))) ![0, 1, 2]
      (gen 0)) = -1 ∧
    coeff [0, 2] (hexagonDefect (n := 3) (GradedCompletion.exp (gen 1 : Ass K (Fin 2))) ![0, 1, 2]
      (gen 0)) = -1 := by
  have h0 : (gen 0 : Ass K (Fin 3)) - (gen 0 + 0) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 3)) 3 := by simp
  obtain ⟨h1, h1'⟩ := tanExp_sub_gen_add_mem (infBraid K 3 1 0) h0 (Submodule.zero_mem _)
  obtain ⟨h2, h2'⟩ := tanExp_sub_gen_add_mem ((1 / 2 : K) • infBraid K 3 1 2) h1 h1'
  obtain ⟨h3, h3'⟩ := tanExp_sub_gen_add_mem (infBraid K 3 2 1) h2 h2'
  obtain ⟨h4, h4'⟩ := tanExp_sub_gen_add_mem ((1 / 2 : K) • infBraid K 3 0 2) h3 h3'
  obtain ⟨h5, -⟩ := tanExp_sub_gen_add_mem (infBraid K 3 0 2) h4 h4'
  obtain ⟨hL, -⟩ := tanExp_sub_gen_add_mem
    ((1 / 2 : K) • (infBraid K 3 0 2 + infBraid K 3 1 2)) h0 (Submodule.zero_mem _)
  simp only [hexagonDefect, expHalf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, LinearMap.sub_apply,
    Module.End.mul_apply, map_sub]
  rw [assocAut_exp_gen_one, assocAut_exp_gen_one, assocAut_exp_gen_one]
  constructor <;>
  rw [coeff_eq_of_sub_mem_degreeGE h5 (by simp), coeff_eq_of_sub_mem_degreeGE hL (by simp)] <;>
  simp [tupleDer_smul, tupleDer_add, tupleDer_gen, infBraid, coeff_mul, coeff_gen,
    Finset.sum_range_succ]

/-- The series `1` satisfies the pentagon equation. -/
theorem pentagonDefect_one : pentagonDefect (1 : Ass K (Fin 2)) = 0 := by
  simp only [pentagonDefect, assocAut_one, opEval_one, mul_one]
  exact LinearMap.ext fun f => by simp

/-- For `Φ = A` the two sides of the pentagon equation are `(t^{1,3} + t^{2,3}) t^{1,2}` and
`t^{1,2} (t^{1,2} + t^{1,3}) t^{2,3}`; applied to `x_1` the first gives `[[x_1, x_2], x_3]`, in
which `x_3 x_1 x_2` has coefficient `-1`, and the second gives zero. -/
theorem coeff_pentagonDefect_gen :
    coeff [2, 0, 1] (pentagonDefect (gen 0 : Ass ℚ (Fin 2)) (gen 0)) = -1 := by
  simp only [pentagonDefect, assocAut, opEval_gen, Matrix.cons_val_zero,
    LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  simp [tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_assoc,
    coeff_gen_mul, coeff_mul_gen, coeff_gen]

/-- For `Φ = A + B` the right factor acts first on both sides of the pentagon equation: on `x_1` the
left side `(t^{1,3} + t^{2,3} + t^{3,4}) (t^{1,2} + t^{2,3} + t^{2,4})` gives `[[x_1, x_2], x_3]`,
while with the factors exchanged it would give `[[x_1, x_3], x_2]`, and the right side gives zero,
since its right factor `t^{2,3} + t^{3,4}` kills `x_1`. -/
theorem pentagonDefect_gen_add_gen :
    pentagonDefect (gen 0 + gen 1 : Ass ℚ (Fin 2)) (gen 0) =
      (gen 0 * gen 1 - gen 1 * gen 0) * gen 2 - gen 2 * (gen 0 * gen 1 - gen 1 * gen 0) := by
  simp only [pentagonDefect, assocAut, opEval_add (raisesDegree_pair _ _), opEval_gen,
    Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.add_apply]
  simp [tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_assoc]
  abel

/-- For `Φ = A + B` the word `x_1 x_2 x_3` occurs in the value of the left side on `x_1`, which is
`[[x_1, x_2], x_3]`, and not in that of the right side. -/
theorem coeff_pentagonDefect_add_left :
    coeff [0, 1, 2] (pentagonDefect (gen 0 + gen 1 : Ass ℚ (Fin 2)) (gen 0)) = 1 := by
  rw [pentagonDefect_gen_add_gen]
  simp [mul_sub, sub_mul, mul_assoc, coeff_gen_mul, coeff_gen]

/-- For `Φ = A + B` the factors of the right side act from right to left as well: on `x_4` the word
`x_3 x_1 x_2 x_4` has coefficient `2` in the difference of the two sides, in which it would not occur
if the three factors stood in the opposite order. -/
theorem coeff_pentagonDefect_add_right :
    coeff [2, 0, 1, 3] (pentagonDefect (gen 0 + gen 1 : Ass ℚ (Fin 2)) (gen 3)) = 2 := by
  simp only [pentagonDefect, assocAut, opEval_add (raisesDegree_pair _ _), opEval_gen,
    Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  simp [tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_assoc,
    coeff_gen_mul, coeff_mul_gen, coeff_gen, one_add_one_eq_two]

/-- For `Φ = B` the right side of the pentagon equation is `t^{2,3} (t^{2,4} + t^{3,4}) t^{3,4}`; in
its value on `x_4` the word `x_2 x_3 x_4 x_3` has coefficient `1`, and it does not occur in the left
side. With `t^{2,4}` or `t^{3,4}` alone in the middle the coefficient would be `-1` or `2`. -/
theorem coeff_pentagonDefect_gen_one :
    coeff [1, 2, 3, 2] (pentagonDefect (gen 1 : Ass ℚ (Fin 2)) (gen 3)) = -1 := by
  simp only [pentagonDefect, assocAut, opEval_gen, Matrix.cons_val_one, LinearMap.sub_apply,
    Module.End.mul_apply]
  simp [tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul, mul_add,
    mul_assoc, coeff_gen_mul, coeff_mul_gen, coeff_gen]

/-! ### The hexagon equation under permutations of the strands -/

section Strands

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- The series in `n` variables with the variables renamed. -/
noncomputable abbrev rename : Ass K (Fin n) →ₗ[K] Ass K (Fin n) :=
  subst fun x => gen (σ x)

/-- Renaming on a variable. -/
theorem rename_gen (k : Fin n) : rename σ (gen k : Ass K (Fin n)) = gen (σ k) :=
  subst_gen_of_coeff_nil (by simp [coeff_gen])

/-- Renaming takes the tangential derivation of a tuple to that of the renamed tuple. -/
theorem rename_tupleDer {a b : Fin n → Ass K (Fin n)} (h : ∀ k, b (σ k) = rename σ (a k))
    (f : Ass K (Fin n)) : rename σ (tupleDer a f) = tupleDer b (rename σ f) := by
  refine (isFilteredAlgHom_subst _).apply_tupleDer a b (fun k => ?_) f
  rw [tupleDer_gen, rename_gen, tupleDer_gen, map_sub, subst_mul, subst_mul, rename_gen, h]

/-- Renaming takes `t^{i,j}` to that of the renamed strands. -/
theorem infBraid_rename (i j k : Fin n) :
    infBraid K n (σ i) (σ j) (σ k) = rename σ (infBraid K n i j k) := by
  unfold infBraid
  simp only [σ.injective.eq_iff]
  split_ifs <;> simp only [rename_gen, map_zero]

/-- Renaming takes `Φ^{i,j,k}` to that of the renamed strands. -/
theorem rename_assocAut (Φ : Ass K (Fin 2)) (i j k : Fin n) (f : Ass K (Fin n)) :
    rename σ (assocAut Φ i j k f) = assocAut Φ (σ i) (σ j) (σ k) (rename σ f) := by
  have hR : ∀ (i j k : Fin n) (y : Fin 2), RaisesDegree
      ((![tupleDer (infBraid K n i j), tupleDer (infBraid K n j k)] : Fin 2 → _) y) := by
    intro i j k y
    fin_cases y <;> exact raisesDegree_tupleDer _
  refine apply_opEval (isFilteredAlgHom_subst _).2.2 (hR i j k) (fun y g => ?_) (fun d g => ?_) f
  · fin_cases y <;> exact rename_tupleDer σ (infBraid_rename σ _ _) g
  · simpa using lift_apply_mem_degreeGE (hR (σ i) (σ j) (σ k)) (Ass.component_mem d Φ)
      (Ass.mem_degreeGE_iff.2 fun d hd => by omega : g ∈
        GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 0)

/-- Renaming takes the hexagon equation for three strands to that for the renamed strands. -/
theorem rename_hexagonDefect (Φ : Ass K (Fin 2)) (s : Fin 3 → Fin n) (f : Ass K (Fin n)) :
    rename σ (hexagonDefect Φ s f) = hexagonDefect Φ (σ ∘ s) (rename σ f) := by
  have hE : ∀ {a b : Fin n → Ass K (Fin n)}, (∀ k, b (σ k) = rename σ (a k)) →
      ∀ f, rename σ (expHalf a f) = expHalf b (rename σ f) := fun {a b} h f =>
    (isFilteredAlgHom_subst _).apply_tanExp (fun g => rename_tupleDer σ (fun k => by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, h]) g) f
  simp only [hexagonDefect, LinearMap.sub_apply, Module.End.mul_apply, map_sub, rename_assocAut,
    Function.comp_apply]
  rw [hE (b := infBraid K n (σ (s 0)) (σ (s 2)) + infBraid K n (σ (s 1)) (σ (s 2))) fun k => by
    rw [Pi.add_apply, Pi.add_apply, map_add, infBraid_rename, infBraid_rename],
    hE (infBraid_rename σ _ _), rename_assocAut, hE (infBraid_rename σ _ _), rename_assocAut]

/-- The hexagon equation for three strands holds when it holds for the strands renamed by a
permutation. -/
theorem hexagonDefect_eq_zero_of_perm {Φ : Ass K (Fin 2)} {s : Fin 3 → Fin n}
    (h : hexagonDefect Φ (σ ∘ s) = 0) : hexagonDefect Φ s = 0 := by
  have hinv : ∀ f : Ass K (Fin n), rename σ.symm (rename σ f) = f := fun f => by
    rw [subst_subst _ _ fun x => by simp [coeff_gen]]
    simp only [rename_gen, Equiv.symm_apply_apply, subst_gen_self]
  refine LinearMap.ext fun f => ?_
  rw [← hinv (hexagonDefect Φ s f), rename_hexagonDefect, h, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- The second hexagon equation is the first with the strands `1` and `3` exchanged, so it follows
from the first. -/
theorem isDrinfeldAssociator_iff_hexagon [CharZero K] (Φ : Ass K (Fin 2)) :
    IsDrinfeldAssociator Φ ↔ Ass.IsGroupLike Φ ∧ subst ![gen 1, gen 0] Φ * Φ = 1 ∧
      pentagonDefect Φ = 0 ∧ hexagonDefect (n := 3) Φ ![0, 1, 2] = 0 := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    hexagonDefect_eq_zero_of_perm (Equiv.swap 0 2) ?_⟩⟩
  convert h.2.2.2 using 2
  decide

end Strands

/-! ### Drinfeld associators -/

/-- The series `1` is not a Drinfeld associator: it fails the first hexagon equation, since
`t^{1,3}` and `t^{2,3}` do not commute. -/
theorem not_isDrinfeldAssociator_one [CharZero K] :
    ¬ IsDrinfeldAssociator (1 : Ass K (Fin 2)) := by
  intro h
  have h2 := coeff_hexagonDefect_one_xzy (K := K)
  rw [h.2.2.2.1] at h2
  norm_num at h2

/-- The series `1` with rational coefficients is not a Drinfeld associator, although it is
group-like and satisfies the inversion relation and the pentagon equation. -/
theorem not_isDrinfeldAssociator_one_rat : ¬ IsDrinfeldAssociator (1 : Ass ℚ (Fin 2)) :=
  not_isDrinfeldAssociator_one

/-- The series `0` is not a Drinfeld associator. -/
theorem not_isDrinfeldAssociator_zero [CharZero K] :
    ¬ IsDrinfeldAssociator (0 : Ass K (Fin 2)) :=
  fun h => not_isGroupLike_zero h.1

/-- A Drinfeld associator has constant term `1`. -/
theorem IsDrinfeldAssociator.coeff_nil [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) : coeff [] Φ = 1 :=
  h.1.1

/-- A Drinfeld associator has no term of degree one: in degree one the pentagon equation reads
`α t^{1,2} + β t^{3,4} = 0` for the coefficients `α` of `A` and `β` of `B`. -/
theorem IsDrinfeldAssociator.coeff_letter [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) (y : Fin 2) : coeff [y] Φ = 0 :=
  _root_.KV.IsDrinfeldAssociator.coeff_letter h y

/-- Every Drinfeld associator starts as `Φ(A, B) = 1 - [A, B] / 24 + ⋯`: the coefficient of
`A B` is `-1 / 24`. This is Proposition 9.1 of the source: the term of degree two of
`log Φ^{1,2,3}` is `-[t^{1,2}, t^{2,3}] / 24 = [t^{1,3}, t^{2,3}] / 24`, the tuple
`([y, z], [z, x], [x, y]) / 24`, on which the functional `π` of the source takes the value
`1 / 8`. The group-like series `Φ` has no term of degree one, so its term of degree two is
`c [A, B]`, and the first hexagon equation in degree two reads
`(1 / 8 + 3 c) [t^{1,3}, t^{2,3}] = 0`; the value `1 / 24` reflects the exponentials `e^{t/2}` of
the hexagon equations. -/
theorem IsDrinfeldAssociator.coeff_AB [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) : coeff [0, 1] Φ = -(1 / 24) :=
  _root_.KV.IsDrinfeldAssociator.coeff_AB h

/-- In a Drinfeld associator the coefficient of `B A` is `1 / 24`. -/
theorem IsDrinfeldAssociator.coeff_BA [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) : coeff [1, 0] Φ = 1 / 24 := by
  have h1 := IsGroupLike.coeff_add_coeff h.1 0 1
  rw [h.coeff_letter 0, zero_mul, h.coeff_AB] at h1
  linear_combination h1

/-- The inversion relation for the operators `Φ^{i,j,k}` of a Drinfeld associator:
`Φ^{k,j,i}` is the inverse of `Φ^{i,j,k}`. In particular `Φ^{1,2,3} Φ^{3,2,1} = 1`, and the
operators `Φ^{1,3,2}`, `Φ^{2,3,1}` and `Φ^{1,2,3}` that stand in the hexagon equations of
`KV.IsDrinfeldAssociator` are the inverses of `Φ^{2,3,1}`, `Φ^{1,3,2}` and `Φ^{3,2,1}`. -/
theorem IsDrinfeldAssociator.assocAut_mul_assocAut [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) {n : ℕ} (i j k : Fin n) :
    assocAut Φ i j k * assocAut Φ k j i = 1 ∧ assocAut Φ k j i * assocAut Φ i j k = 1 :=
  _root_.KV.IsDrinfeldAssociator.assocAut_mul_assocAut h i j k

/-- For a Drinfeld associator `Φ` the operator `Φ^{1,2,3}` is a tangential automorphism, as in
the source, where `Φ(t^{1,2}, t^{2,3})` is an element of the subgroup `T_3` of `KV_3`: it is
the exponential of a tangential derivation `ψ` in three variables that kills `x + y + z` and
has `j(exp ψ) = 0`. -/
theorem IsDrinfeldAssociator.exists_tanExp_eq_assocAut [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) :
    ∃ ψ ∈ tder K 3, tanExp ψ = assocAut Φ 0 1 2 ∧
      tupleDer ψ (gen 0 + gen 1 + gen 2) = 0 ∧ jac ψ = 0 := by
  obtain ⟨ψ, hψ, h1, -, h2, h3, -⟩ := exists_tder_assocAut h
  exact ⟨ψ, hψ, h1, h2, h3⟩

/-- **Proposition 9.1 of the source.**  For a Drinfeld associator `Φ` with `Φ^{1,2,3} = exp ψ`, the
part of degree two of `ψ`, a tuple `(α [y, z], β [z, x], γ [x, y])`, has `α + β + γ = 1 / 8`. -/
theorem IsDrinfeldAssociator.exists_tanExp_and_pi_eq [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) :
    ∃ ψ ∈ tder K 3, tanExp ψ = assocAut Φ 0 1 2 ∧
      coeff [1, 2] (ψ 0) + coeff [2, 0] (ψ 1) + coeff [0, 1] (ψ 2) = 1 / 8 := by
  obtain ⟨ψ, hψ, h1, -, -, -, h2, -⟩ := exists_tder_assocAut h
  exact ⟨ψ, hψ, h1, (piTwo_homTuple_two ψ).symm.trans h2⟩

/-- **The order of the factors is that of the source.**  For a group-like series that satisfies the
pentagon equation and the first hexagon equation with the products in the opposite order, the sum of
the previous theorem is `-1 / 8`, against Proposition 9.1 of the source. -/
theorem exists_tanExp_and_pi_eq_of_opposite [CharZero K] {Φ : Ass K (Fin 2)}
    (hΦ : Ass.IsGroupLike Φ)
    (h1 : opEval Φ ![tupleDer (infBraid K 4 0 1), tupleDer (infBraid K 4 1 2 + infBraid K 4 1 3)] *
        opEval Φ ![tupleDer (infBraid K 4 0 2 + infBraid K 4 1 2), tupleDer (infBraid K 4 2 3)] =
      assocAut Φ 1 2 3 *
        opEval Φ ![tupleDer (infBraid K 4 0 1 + infBraid K 4 0 2),
          tupleDer (infBraid K 4 1 3 + infBraid K 4 2 3)] * assocAut Φ 0 1 2)
    (h2 : expHalf (infBraid K 3 0 2 + infBraid K 3 1 2) =
      assocAut Φ 2 1 0 * expHalf (infBraid K 3 1 2) * assocAut Φ 0 2 1 *
        expHalf (infBraid K 3 0 2) * assocAut Φ 1 0 2) :
    ∃ ψ ∈ tder K 3, tanExp ψ = assocAut Φ 0 1 2 ∧
      coeff [1, 2] (ψ 0) + coeff [2, 0] (ψ 1) + coeff [0, 1] (ψ 2) = -(1 / 8) :=
  RefinedNotions.DrinfeldSeries.exists_piTwo_eq_of_opposite hΦ h1 h2

/-! ### The pentagon equation does not follow from the other conditions -/

section Twist

variable [CharZero K]

/-- The series `e^A Φ(A, B) e^{-B}`. -/
noncomputable abbrev twist (Φ : Ass K (Fin 2)) : Ass K (Fin 2) :=
  GradedCompletion.exp (gen 0) * Φ * GradedCompletion.exp (-gen 1)

/-- The operators of the series `e^A Φ(A, B) e^{-B}`. -/
theorem assocAut_twist (Φ : Ass K (Fin 2)) {n : ℕ} (i j k : Fin n) :
    assocAut (twist Φ) i j k =
      tanExp (infBraid K n i j) * assocAut Φ i j k * tanExp (-infBraid K n j k) := by
  rw [assocAut_mul, assocAut_mul, assocAut_exp_gen_zero]
  congr 1
  refine left_inv_eq_right_inv (a := tanExp (infBraid K n j k)) ?_ (tanExp_mul_tanExp_neg _)
  rw [← assocAut_exp_gen_one i, ← assocAut_mul, exp_neg_mul_exp (by simp [coeff_gen]), assocAut_one]

/-- The exponentials of two commuting tangential derivations commute. -/
theorem conj_tanExp {n : ℕ} {a b : Fin n → Ass K (Fin n)} (h : Commute (tupleDer a) (tupleDer b)) :
    tanExp a * tanExp b * tanExp (-a) = tanExp b := by
  rw [← tanExp_add_of_commute _ _ h, add_comm, tanExp_add_of_commute _ _ h.symm, mul_assoc,
    tanExp_mul_tanExp_neg, mul_one]

/-- The series `e^A Φ(A, B) e^{-B}` satisfies the hexagon equations that `Φ` satisfies, since
`t^{i,j}` commutes with `t^{i,k} + t^{j,k}`. -/
theorem hexagonDefect_twist {Φ : Ass K (Fin 2)} {n : ℕ} {s : Fin 3 → Fin n}
    (hs : Function.Injective s) (h : hexagonDefect Φ s = 0) : hexagonDefect (twist Φ) s = 0 := by
  have hc : ∀ (a : Fin n → Ass K (Fin n)), tanExp (-a) * expHalf a * tanExp a = expHalf a :=
    fun a => by
      have := conj_tanExp (a := -a) (b := (1 / 2 : K) • a) (by
        rw [tupleDer_smul, ← neg_one_smul K a, tupleDer_smul]
        exact ((Commute.refl _).smul_left _).smul_right _)
      rwa [neg_neg] at this
  have h1 : expHalf (infBraid K n (s 0) (s 2) + infBraid K n (s 1) (s 2)) =
      assocAut Φ (s 1) (s 0) (s 2) * expHalf (infBraid K n (s 0) (s 2)) *
        assocAut Φ (s 0) (s 2) (s 1) * expHalf (infBraid K n (s 1) (s 2)) *
        assocAut Φ (s 2) (s 1) (s 0) := sub_eq_zero.1 h
  have h2 : expHalf (infBraid K n (s 0) (s 2) + infBraid K n (s 1) (s 2)) =
      assocAut (twist Φ) (s 1) (s 0) (s 2) * expHalf (infBraid K n (s 0) (s 2)) *
        assocAut (twist Φ) (s 0) (s 2) (s 1) * expHalf (infBraid K n (s 1) (s 2)) *
        assocAut (twist Φ) (s 2) (s 1) (s 0) := by
    rw [assocAut_twist, assocAut_twist, assocAut_twist, infBraid_comm n (s 2) (s 1)]
    rw [show ∀ t p t₁ e t₂ q t₃ f t₄ r t₅ : Module.End K (Ass K (Fin n)),
      t * p * t₁ * e * (t₂ * q * t₃) * f * (t₄ * r * t₅) =
        t * (p * (t₁ * e * t₂) * q * (t₃ * f * t₄) * r) * t₅ from fun _ _ _ _ _ _ _ _ _ _ _ => by
      simp only [mul_assoc], hc, hc, ← h1, infBraid_comm n (s 1) (s 0)]
    refine (conj_tanExp ?_).symm
    rw [tupleDer_smul]
    exact (commute_tupleDer_infBraid_add (hs.ne (by decide)) (hs.ne (by decide))
      (hs.ne (by decide))).smul_right _
  exact sub_eq_zero.2 h2

/-- **The pentagon equation does not follow from the other conditions** on a Drinfeld associator.
For a Drinfeld associator `Φ` the series `e^A Φ(A, B) e^{-B}` is group-like and satisfies the
inversion relation and both hexagon equations.  It has the terms `A - B` of degree one, so it fails
the pentagon equation. -/
theorem IsDrinfeldAssociator.pentagonDefect_twist_ne_zero {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) :
    Ass.IsGroupLike (twist Φ) ∧ subst ![gen 1, gen 0] (twist Φ) * twist Φ = 1 ∧
      hexagonDefect (n := 3) (twist Φ) ![0, 1, 2] = 0 ∧
      hexagonDefect (n := 3) (twist Φ) ![2, 1, 0] = 0 ∧ pentagonDefect (twist Φ) ≠ 0 := by
  have hg : ∀ f ∈ lie K (Fin 2), Associator.IsGroupLike (GradedCompletion.exp f) := fun f hf =>
    (isGroupLike_iff_log_mem_lie _).2 ⟨GradedCompletion.component_zero_exp f, by
      rwa [GradedCompletion.log_exp (component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hf))]⟩
  have hG : Ass.IsGroupLike (twist Φ) := (isGroupLike_iff_comul _).2
    (((hg _ (gen_mem_lie 0)).mul ((isGroupLike_iff_comul _).1 h.1)).mul
      (hg _ (Submodule.neg_mem _ (gen_mem_lie 1))))
  refine ⟨hG, ?_, hexagonDefect_twist (by decide) h.2.2.2.1,
    hexagonDefect_twist (by decide) h.2.2.2.2, fun hp => ?_⟩
  · have hT := isFilteredAlgHom_subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
    have h0 : ∀ x : Fin 2, coeff [] (gen x : Ass K (Fin 2)) = 0 := fun x => by simp [coeff_gen]
    have hx : ∀ x : Fin 2, subst ![gen 1, gen 0] (gen x : Ass K (Fin 2)) =
        (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x := fun x =>
      subst_gen_of_coeff_nil (by fin_cases x <;> simp [coeff_gen])
    rw [subst_mul, subst_mul, hT.map_exp (h0 0), hT.map_exp (by rw [map_neg, h0, neg_zero]),
      map_neg, hx, hx]
    change GradedCompletion.exp (gen 1) * _ * GradedCompletion.exp (-gen 0) *
      (GradedCompletion.exp (gen 0) * Φ * GradedCompletion.exp (-gen 1)) = 1
    rw [show ∀ a b c d e f : Ass K (Fin 2), a * b * c * (d * e * f) = a * (b * (c * d) * e) * f from
      fun _ _ _ _ _ _ => by simp only [mul_assoc], exp_neg_mul_exp (h0 0), mul_one, h.2.1, mul_one,
      exp_mul_exp_neg (h0 1)]
  · have hE : coeff [] (GradedCompletion.exp (-gen 1 : Ass K (Fin 2))) = 1 :=
      ((isGroupLike_iff_comul _).2 (hg _ (Submodule.neg_mem _ (gen_mem_lie 1)))).1
    have h1 : coeff [0] (GradedCompletion.exp (-gen 1 : Ass K (Fin 2))) = 0 := by
      simpa [coeff_mul, Finset.sum_range_succ, coeff_exp_gen, coeff_one] using
        congrArg (coeff [0]) (exp_neg_mul_exp (K := K) (h := gen (1 : Fin 2)) (by simp [coeff_gen]))
    have h0 := coeff_letter_of_pentagonDefect hG.1 hp 0
    simp [coeff_mul, Finset.sum_range_succ, coeff_exp_gen, h.1.1, h.coeff_letter, h1, hE] at h0

end Twist

/-! ### Links with `Associator.IsGroupLike` and `Associator.IsDrinfeldAssociator` -/

/-- The shuffle relations of `KV.Ass.IsGroupLike` say the same as `Associator.IsGroupLike`: the
identity `Δ Φ = Φ ⊗ Φ`, read degree by degree, for the coproduct of the free algebra for which
the letters are primitive. -/
theorem isGroupLike_iff_associatorIsGroupLike {X : Type*} (Φ : Ass K X) :
    Ass.IsGroupLike Φ ↔ Associator.IsGroupLike Φ :=
  isGroupLike_iff_comul Φ

/-- The series `e^x` is group-like in the sense of `Associator.IsGroupLike` as well. -/
theorem associatorIsGroupLike_exp_gen :
    Associator.IsGroupLike (GradedCompletion.exp (gen () : Ass ℚ Unit)) :=
  (isGroupLike_iff_associatorIsGroupLike _).1 isGroupLike_exp_gen

/-- The inversion relation `Φ(B, A) Φ(A, B) = 1` of `KV.IsDrinfeldAssociator`, written with the
substitution of series, is the relation `swap_mul` of `Associator.IsDrinfeldAssociator`, written
with `Associator.eval`. -/
theorem subst_swap_mul_eq_one_iff_eval (Φ : Ass K (Fin 2)) :
    subst ![gen 1, gen 0] Φ * Φ = 1 ↔
      Associator.eval Φ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) *
        Associator.eval Φ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 :=
  subst_swap_mul_eq_one_iff Φ

/-- A Drinfeld associator in the sense of `KV.IsDrinfeldAssociator` is group-like in the sense
of `Associator.IsGroupLike` and satisfies the inversion relation of
`Associator.IsDrinfeldAssociator`. -/
theorem IsDrinfeldAssociator.associatorIsGroupLike_and_swap_mul [CharZero K]
    {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    Associator.IsGroupLike Φ ∧
      Associator.eval Φ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) *
        Associator.eval Φ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 :=
  ⟨(isGroupLike_iff_associatorIsGroupLike Φ).1 h.1,
    (subst_swap_mul_eq_one_iff_eval Φ).1 h.2.1⟩

/-- A Drinfeld associator in the sense of `Associator.IsDrinfeldAssociator`, for any parameter
`μ`, satisfies the first two conditions of `KV.IsDrinfeldAssociator`: the shuffle relations and
the inversion relation. -/
theorem isGroupLike_and_swap_mul_of_associatorIsDrinfeldAssociator [CharZero K] {μ : K}
    {Φ : Ass K (Fin 2)} (h : Associator.IsDrinfeldAssociator μ Φ) :
    Ass.IsGroupLike Φ ∧ subst ![gen 1, gen 0] Φ * Φ = 1 :=
  ⟨(isGroupLike_iff_associatorIsGroupLike Φ).2 h.groupLike,
    (subst_swap_mul_eq_one_iff_eval Φ).2 h.swap_mul⟩

/-- A Drinfeld associator `Ψ` with parameter `μ ≠ 0` in the sense of
`Associator.IsDrinfeldAssociator`, where the pentagon relation is stated in the algebra of
horizontal chord diagrams on four strands and the hexagon relation for `A`, `B`, `C = -A - B`
with the exponentials `e^{μ A / 2}`, gives a Drinfeld associator in the sense of
`KV.IsDrinfeldAssociator`: the series `Φ(A, B) = Ψ(μ⁻¹ B, μ⁻¹ A)`. The variables are rescaled
because the hexagon equations of `KV.IsDrinfeldAssociator` have the parameter `1`, and
exchanged because the factors of the pentagon relation of `Associator.IsDrinfeldAssociator`
stand in the opposite order; by the inversion relation, `Ψ(B, A)` is the inverse of `Ψ(A, B)`. -/
theorem isDrinfeldAssociator_of_associatorIsDrinfeldAssociator [CharZero K] {μ : K}
    (hμ : μ ≠ 0) {Ψ : Ass K (Fin 2)} (h : Associator.IsDrinfeldAssociator μ Ψ) :
    IsDrinfeldAssociator (subst ![μ⁻¹ • gen 1, μ⁻¹ • gen 0] Ψ : Ass K (Fin 2)) :=
  isDrinfeldAssociator_subst_swap_smul hμ h

/-- For the parameter `μ = 1` the two notions differ by the exchange of the two variables: if
`Ψ` is a Drinfeld associator with parameter `1` in the sense of
`Associator.IsDrinfeldAssociator`, then `Ψ(B, A)` is a Drinfeld associator in the sense of
`KV.IsDrinfeldAssociator`. -/
theorem isDrinfeldAssociator_swap_of_associatorIsDrinfeldAssociator_one [CharZero K]
    {Ψ : Ass K (Fin 2)} (h : Associator.IsDrinfeldAssociator 1 Ψ) :
    IsDrinfeldAssociator (subst ![gen 1, gen 0] Ψ : Ass K (Fin 2)) := by
  have h1 := isDrinfeldAssociator_subst_swap_smul one_ne_zero h
  rwa [inv_one, one_smul, one_smul] at h1

/-- **The two notions agree up to the exchange of the two variables**: `Φ(A, B)` is a Drinfeld
associator in the sense of `KV.IsDrinfeldAssociator` exactly if `Φ(B, A)` satisfies Drinfeld's own
equations with the parameter `1`, in the algebras of horizontal chord diagrams. -/
theorem isDrinfeldAssociator_iff_swap [CharZero K] (Φ : Ass K (Fin 2)) :
    IsDrinfeldAssociator Φ ↔
      Associator.IsDrinfeldAssociator 1 (subst ![gen 1, gen 0] Φ : Ass K (Fin 2)) := by
  rw [← RefinedNotions.isDrinfeldAssociator_swap_iff, RefinedNotions.DrinfeldSeries.swap_swap]

/-- **The associators are the inverses of those of Drinfeld's paper**, as the source remarks after
its Proposition 9.3.  The inverse of a series `Ψ` that satisfies Drinfeld's equations with the
parameter `1` is a Drinfeld associator here, and `Ψ` itself is none. -/
theorem exists_inverse_isDrinfeldAssociator [CharZero K] {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator 1 Ψ) :
    (∃ Φ : Ass K (Fin 2), Φ * Ψ = 1 ∧ Ψ * Φ = 1 ∧ IsDrinfeldAssociator Φ) ∧
      ¬ IsDrinfeldAssociator Ψ := by
  have hΦ := isDrinfeldAssociator_swap_of_associatorIsDrinfeldAssociator_one h
  obtain ⟨h1, h2⟩ := isGroupLike_and_swap_mul_of_associatorIsDrinfeldAssociator h
  refine ⟨⟨_, h2, mul_eq_one_comm_of_coeff_nil h1.1 h2, hΦ⟩, fun hΨ => ?_⟩
  have h3 := congrArg (coeff [0, 1]) h2
  simp [coeff_mul, Finset.sum_range_succ, coeff_one, hΦ.1.1, hΨ.1.1,
    IsDrinfeldAssociator.coeff_letter hΦ, IsDrinfeldAssociator.coeff_AB hΦ,
    IsDrinfeldAssociator.coeff_AB hΨ] at h3

/-- The Knizhnik–Zamolodchikov associator `KZ.phi`, a Drinfeld associator with parameter
`2 π i` in the sense of `Associator.IsDrinfeldAssociator`, gives a Drinfeld associator with
complex coefficients in the sense of `KV.IsDrinfeldAssociator`: the series
`KZ.phi(B / (2 π i), A / (2 π i))`. -/
theorem isDrinfeldAssociator_kz :
    IsDrinfeldAssociator (subst ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] KZ.phi : Ass ℂ (Fin 2)) :=
  isDrinfeldAssociator_subst_swap_smul (by simp [Real.pi_ne_zero])
    Associator.isDrinfeldAssociator_phi

/-- **Example 9.1 of the source.**  In the logarithm of the Knizhnik–Zamolodchikov associator, the
Drinfeld associator of `isDrinfeldAssociator_kz`, the coefficient of `B ^ (n - 1) A` is
`-ζ(n) / (2 π i) ^ n`, with the sign that the source prints. -/
theorem coeff_log_kz {n : ℕ} (hn : 2 ≤ n) :
    coeff (List.replicate (n - 1) 1 ++ [0]) (GradedCompletion.log
      (subst ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] KZ.phi : Ass ℂ (Fin 2))) =
      -riemannZeta n / (2 * (Real.pi : ℂ) * Complex.I) ^ n :=
  RefinedNotions.DrinfeldSeries.coeff_log_kz hn

/-- Drinfeld associators with complex coefficients exist (Theorem 9.1 of the source, due to
Drinfeld, for the field of complex numbers). -/
theorem exists_isDrinfeldAssociator_complex : ∃ Φ : Ass ℂ (Fin 2), IsDrinfeldAssociator Φ :=
  ⟨_, isDrinfeldAssociator_kz⟩

/-! ### The pentagon equation does not follow from the other conditions -/

section Twist

variable [CharZero K] {Φ : Ass K (Fin 2)}

/-- The exponential of a Lie series is group-like. -/
theorem associatorIsGroupLike_exp {X : Type*} {f : Ass K X} (hf : f ∈ lie K X) :
    Associator.IsGroupLike (GradedCompletion.exp f) := by
  refine (isGroupLike_iff_log_mem_lie _).2 ⟨GradedCompletion.component_zero_exp f, ?_⟩
  rwa [GradedCompletion.log_exp (component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hf))]

/-- For the group-like series `Φ = e^{-B}` the operator `Φ^{i,j,k}` is the tangential automorphism
`exp (-t^{j,k})`. -/
theorem assocAut_exp_neg_gen_one {n : ℕ} (i j k : Fin n) :
    assocAut (GradedCompletion.exp (-gen 1 : Ass K (Fin 2))) i j k =
      tanExp (-infBraid K n j k) := by
  have h : (![tupleDer (infBraid K n i j), tupleDer (infBraid K n j k)] : Fin 2 → _) =
      fun y => tupleDer (![infBraid K n i j, infBraid K n j k] y) := by
    funext y; fin_cases y <;> rfl
  have h1 : assocAut (GradedCompletion.exp (gen 1 : Ass K (Fin 2))) i j k =
      tanExp (infBraid K n j k) := by
    unfold assocAut
    rw [h]
    exact opEval_exp_gen _ 1
  refine left_inv_eq_right_inv ?_ (tanExp_mul_tanExp_neg (infBraid K n j k))
  have h0 := GradedCompletion.exp_mul_exp_neg (x := (-gen 1 : Ass K (Fin 2)))
    (component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie (neg_mem (gen_mem_lie 1))))
  rw [neg_neg] at h0
  rw [← h1, ← assocAut_mul, h0, assocAut_one]

/-- With `Φ(A, B)` the series `e^A Φ(A, B) e^{-B}` satisfies the first hexagon equation as well: the
inner exponentials cancel, and `t^{1,2}` commutes with `t^{1,3} + t^{2,3}`. -/
theorem hexagonDefect_exp_mul_mul_exp_neg (h : hexagonDefect (n := 3) Φ ![0, 1, 2] = 0) :
    hexagonDefect (n := 3) (GradedCompletion.exp (gen 0) * Φ * GradedCompletion.exp (-gen 1))
      ![0, 1, 2] = 0 := by
  have ht : ∀ i j : Fin 3, infBraid K 3 j i = infBraid K 3 i j := fun i j => by
    funext k
    unfold infBraid
    split_ifs with h1 h2 h2 <;> simp_all
  have hE : ∀ {a b : Fin 3 → Ass K (Fin 3)}, Commute (tupleDer a) (tupleDer b) →
      Commute (tanExp a) (tanExp b) := fun {a b} hab => by
    rw [Commute, SemiconjBy, ← tanExp_add_of_commute a b hab, ← tanExp_add_of_commute b a hab.symm,
      add_comm]
  have hc : ∀ a : Fin 3 → Ass K (Fin 3), tanExp (-a) * expHalf a * tanExp a = expHalf a := by
    intro a
    have h1 : Commute (expHalf a) (tanExp a) := hE (by
      rw [tupleDer_smul]; exact (Commute.refl _).smul_left _)
    rw [mul_assoc, h1.eq, ← mul_assoc, tanExp_neg_mul_tanExp, one_mul]
  have hL : Commute (tanExp (infBraid K 3 0 1))
      (expHalf (infBraid K 3 0 2 + infBraid K 3 1 2)) := hE (by
    rw [tupleDer_smul]
    exact (commute_tupleDer_infBraid_add (by decide) (by decide) (by decide)).smul_right _)
  simp only [hexagonDefect, assocAut_mul, assocAut_exp_gen_zero, assocAut_exp_neg_gen_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ht 0 1, ht 1 2] at h ⊢
  have h' := LinearMap.ext fun f => sub_eq_zero.1 (LinearMap.congr_fun h f)
  refine LinearMap.ext fun f => sub_eq_zero.2 (LinearMap.congr_fun ?_ f)
  calc expHalf (infBraid K 3 0 2 + infBraid K 3 1 2)
      = tanExp (infBraid K 3 0 1) * expHalf (infBraid K 3 0 2 + infBraid K 3 1 2) *
          tanExp (-infBraid K 3 0 1) := by
        rw [hL.eq, mul_assoc, tanExp_mul_tanExp_neg, mul_one]
    _ = tanExp (infBraid K 3 0 1) * (assocAut Φ 1 0 2 * (tanExp (-infBraid K 3 0 2) *
          expHalf (infBraid K 3 0 2) * tanExp (infBraid K 3 0 2)) * assocAut Φ 0 2 1 *
          (tanExp (-infBraid K 3 1 2) * expHalf (infBraid K 3 1 2) * tanExp (infBraid K 3 1 2)) *
          assocAut Φ 2 1 0) * tanExp (-infBraid K 3 0 1) := by
        rw [h', hc, hc]
    _ = _ := by simp only [mul_assoc]

/-- With a Drinfeld associator `Φ(A, B)` the series `e^A Φ(A, B) e^{-B}` is group-like and satisfies
the inversion relation and both hexagon equations, but it is no Drinfeld associator: it has the term
`A`, which the pentagon equation excludes. -/
theorem not_isDrinfeldAssociator_twist (h : IsDrinfeldAssociator Φ) :
    let Ψ := GradedCompletion.exp (gen 0) * Φ * GradedCompletion.exp (-gen 1)
    Ass.IsGroupLike Ψ ∧ subst ![gen 1, gen 0] Ψ * Ψ = 1 ∧
      hexagonDefect (n := 3) Ψ ![0, 1, 2] = 0 ∧ hexagonDefect (n := 3) Ψ ![2, 1, 0] = 0 ∧
      ¬ IsDrinfeldAssociator Ψ := by
  have hg := fun y : Fin 2 => gen_mem_lie (K := K) y
  have h0 : ∀ f ∈ lie K (Fin 2), GradedCompletion.exp f * GradedCompletion.exp (-f) = 1 :=
    fun f hf => GradedCompletion.exp_mul_exp_neg
      (component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hf))
  have h1 : ∀ f ∈ lie K (Fin 2), GradedCompletion.exp (-f) * GradedCompletion.exp f = 1 :=
    fun f hf => by simpa using h0 (-f) (neg_mem hf)
  have hs : ∀ f ∈ lie K (Fin 2), subst ![gen 1, gen 0] (GradedCompletion.exp f) =
      GradedCompletion.exp (subst ![gen 1, gen 0] f : Ass K (Fin 2)) := fun f hf =>
    (isFilteredAlgHom_subst _).map_exp (coeff_nil_of_mem_lie hf)
  have hx : ∀ y : Fin 2, (subst ![gen 1, gen 0] (gen y) : Ass K (Fin 2)) = ![gen 1, gen 0] y :=
    fun y => subst_gen_of_coeff_nil (by fin_cases y <;> simp [coeff_gen])
  refine ⟨?_, ?_, hexagonDefect_exp_mul_mul_exp_neg h.2.2.2.1, ?_, fun h' => ?_⟩
  · exact (isGroupLike_iff_associatorIsGroupLike _).2 (((associatorIsGroupLike_exp (hg 0)).mul
      ((isGroupLike_iff_associatorIsGroupLike _).1 h.1)).mul
      (associatorIsGroupLike_exp (neg_mem (hg 1))))
  · rw [subst_mul, subst_mul, hs _ (hg 0), hs _ (neg_mem (hg 1)), map_neg, hx, hx]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ = GradedCompletion.exp (gen 1) * subst ![gen 1, gen 0] Φ *
        (GradedCompletion.exp (-gen 0) * GradedCompletion.exp (gen 0)) * Φ *
          GradedCompletion.exp (-gen 1) := by noncomm_ring
      _ = _ := by
        rw [h1 _ (hg 0), mul_one, mul_assoc _ _ Φ, h.2.1, mul_one, h0 _ (hg 1)]
  · refine hexagonDefect_eq_zero_of_perm (Equiv.swap 0 2) ?_
    convert hexagonDefect_exp_mul_mul_exp_neg h.2.2.2.1 using 2
    decide
  · have h2 := h'.coeff_letter 0
    have hm : ∀ f g : Ass K (Fin 2), coeff [0] (f * g) =
        coeff [] f * coeff [0] g + coeff [0] f * coeff [] g := fun f g => by
      simp [coeff_mul, Finset.sum_range_succ]
    have hn : ∀ f ∈ lie K (Fin 2), coeff [] (GradedCompletion.exp f) = 1 := fun f hf =>
      ((isGroupLike_iff_associatorIsGroupLike _).2 (associatorIsGroupLike_exp hf)).1
    have h3 := congrArg (coeff [0]) (h1 _ (hg 1))
    rw [hm, hn _ (hg 1), hn _ (neg_mem (hg 1)), coeff_exp_gen, coeff_one] at h3
    rw [hm, hm, hn _ (hg 0), hn _ (neg_mem (hg 1)), h.coeff_letter 0, h.1.1, coeff_exp_gen] at h2
    simp at h2 h3
    simp [h3] at h2

end Twist

/-- There is a group-like series with complex coefficients that satisfies the inversion relation and
both hexagon equations and is no Drinfeld associator: the pentagon equation is a condition of its
own. -/
theorem exists_hexagon_and_not_isDrinfeldAssociator :
    ∃ Φ : Ass ℂ (Fin 2), Ass.IsGroupLike Φ ∧ subst ![gen 1, gen 0] Φ * Φ = 1 ∧
      hexagonDefect (n := 3) Φ ![0, 1, 2] = 0 ∧ hexagonDefect (n := 3) Φ ![2, 1, 0] = 0 ∧
      ¬ IsDrinfeldAssociator Φ :=
  ⟨_, not_isDrinfeldAssociator_twist isDrinfeldAssociator_kz⟩

end KV.AssociatorSanity
