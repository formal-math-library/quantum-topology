import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KZAssociator.Drinfeld
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.Descent
import Canon.Lemmas.KashiwaraVergne.Commutation
import Canon.Lemmas.KashiwaraVergne.DufloDegreeFour
import Canon.Lemmas.KashiwaraVergne.DufloDegreeThree
import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.KashiwaraVergne.FirstEquationOnly
import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.PentagonDegreeTwo
import Canon.Lemmas.KashiwaraVergne.PentagonEquation
import Canon.Lemmas.KashiwaraVergne.PentagonInduction
import Canon.Lemmas.KashiwaraVergne.PentagonUnique
import Canon.Lemmas.KashiwaraVergne.SolutionOfAssociator
import Canon.Lemmas.KashiwaraVergne.Symmetry
import Canon.Lemmas.KashiwaraVergne.TauSolution
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# Tests for the Kashiwara–Vergne problem

Values and properties of `KV.tau`, `KV.pentagonSolution`, `KV.IsDufloFunction` and
`KV.IsSolution`: the terms of degree two of `τ(F)(x)` for `F = 1`, `F = R` and `F = exp(r/2)`;
for `F = exp u` with `F (x + y) = ch(x, y)`, the equations `τ(F) (x + y) = ch(x, y)`,
`τ(τ(F)) = F` and `Φ_F (x + y + z) = x + y + z`, the pentagon equation of `Φ_F`, the relation
`Φ_{τ(F)} = (Φ_F^{3,2,1})⁻¹` and `j(Φ_F) = 0` for a solution `F`; the twist formula for
`Φ_{F g}`, the value `π = 1 / 8` of the term of degree two of `log Φ_F`, the fibres
`{F exp(λ t)}` of `F ↦ Φ_F` on solutions (Proposition 7.2) and its inverse on solutions of the
pentagon equation (Theorem 7.1); that `τ` maps solutions to
solutions with the same Duflo function; the vanishing of the terms of
degree two of `Φ_F` for the cocycle `r = (y, 0)` and its term `[x, [y, z]] / 2` of degree three;
the constraints that the two Kashiwara–Vergne equations put on the terms of low degree of a
solution and of its Duflo function, the coefficients `1 / 48` of `s ^ 2` and `-1 / 5760` of
`s ^ 4` in the Duflo function of every solution, every rational number as the coefficient of
`s ^ 3` for some solution, and the fact that the terms of degree `0` and `1` of a series play no
role in the equation of a Duflo function, so that every series satisfying it gives a Duflo
function in `s ^ 2 K[[s]]`, which is unique, while the series `s` and `1` satisfy the equation
for the identity and are not Duflo functions; the Duflo function of the inner automorphisms
`exp(α t)`, `t = (y, x)`, and a tangential derivation, `(0, [x, [x, y]])`, whose automorphism
has no Duflo function, and a tangential automorphism that satisfies the first equation alone.
-/

namespace KV.SolutionSanity

open KV Ass

variable {K : Type*} [Field K]

/-! ### The involution `τ` -/

/-- The coefficient of `x y` in `τ(1)(x) = R e^{-t/2}(x)` is `1 - 1 / 2`. -/
theorem coeff_tau_one_xy :
    coeff [0, 1] (tau (1 : Module.End ℚ (Ass ℚ (Fin 2))) (gen 0)) = 1 / 2 := by
  unfold tau
  rw [← tanExp_zero, coeff_tanExp_swap_tanExp_gen _ _ _ (by simp)]
  simp [tupleDer_gen, tupleDer_zero, subst_mul, subst_gen_of_coeff_nil, coeff_gen, coeff_gen_mul,
    coeff_mul_gen]
  norm_num

/-- The coefficient of `y x` in `τ(1)(x) = R e^{-t/2}(x)` is `-(1 - 1 / 2)`. -/
theorem coeff_tau_one_yx :
    coeff [1, 0] (tau (1 : Module.End ℚ (Ass ℚ (Fin 2))) (gen 0)) = -(1 / 2) := by
  unfold tau
  rw [← tanExp_zero, coeff_tanExp_swap_tanExp_gen _ _ _ (by simp)]
  simp [tupleDer_gen, tupleDer_zero, subst_mul, subst_gen_of_coeff_nil, coeff_gen, coeff_gen_mul,
    coeff_mul_gen]
  norm_num

/-- The series `τ(1)(x) = R e^{-t/2}(x) = x + (x y - y x) / 2 + ⋯` starts with `x`: the
coefficient of `x` is `1`. -/
theorem coeff_tau_one_x :
    coeff [0] (tau (1 : Module.End ℚ (Ass ℚ (Fin 2))) (gen 0)) = 1 := by
  unfold tau
  rw [← tanExp_zero, coeff_tanExp_swap_tanExp_gen _ _ _ (by simp)]
  simp [tupleDer_gen, tupleDer_zero, subst_mul, subst_gen_of_coeff_nil, coeff_gen, coeff_gen_mul,
    coeff_mul_gen]

/-- For `F = exp(r/2)`, `r = (y, 0)`, the series `τ(F)(x)` and `F(x)` have the same coefficient
of `x y`, namely `1 / 2`: a symmetric solution may start with `r/2`. -/
theorem coeff_tau_tanExp_half_r :
    coeff [0, 1] (tau (tanExp ((1 / 2 : ℚ) • (![gen 1, 0] : Fin 2 → Ass ℚ (Fin 2)))) (gen 0)) =
      coeff [0, 1] (tanExp ((1 / 2 : ℚ) • (![gen 1, 0] : Fin 2 → Ass ℚ (Fin 2))) (gen 0)) := by
  unfold tau
  rw [coeff_tanExp_swap_tanExp_gen _ _ _ (by simp), coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, subst_mul,
    subst_gen_of_coeff_nil, coeff_gen, coeff_gen_mul, coeff_mul_gen]
  norm_num

/-- The automorphism `R = exp r` is not fixed by `τ`: the coefficient of `x y` is `1` in `R(x)`
and `1 / 2` in `τ(R)(x)`. -/
theorem tau_tanExp_r_ne :
    tau (tanExp ![(gen 1 : Ass ℚ (Fin 2)), 0]) ≠ tanExp ![(gen 1 : Ass ℚ (Fin 2)), 0] := by
  have hL : coeff [0, 1] (tau (tanExp ![(gen 1 : Ass ℚ (Fin 2)), 0]) (gen 0)) = 1 / 2 := by
    unfold tau
    rw [coeff_tanExp_swap_tanExp_gen _ _ _ (by simp)]
    simp [tupleDer_gen, subst_mul, subst_gen_of_coeff_nil, coeff_gen, coeff_gen_mul, coeff_mul_gen]
    norm_num
  have hR : coeff [0, 1] (tanExp ![(gen 1 : Ass ℚ (Fin 2)), 0] (gen 0)) = 1 := by
    rw [coeff_tanExp]
    simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]
  intro h
  rw [h, hR] at hL
  norm_num at hL

/-- Proposition 8.4 of the source, first equation: if `F (x + y) = ch(x, y)`, then
`τ(F) (x + y) = ch(x, y)`. -/
theorem tau_apply_add [CharZero K] {F : Module.End K (Ass K (Fin 2))}
    (hF : F (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tau F (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hE : tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) (gen 0 + gen 1 : Ass K (Fin 2)) =
      gen 0 + gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    simp only [tupleDer_smul, LinearMap.smul_apply, map_add, tupleDer_gen, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← smul_add]
    convert smul_zero (-(1 / 2 : K)) using 2
    abel
  have hS : (subst ![gen 1, gen 0] (gen 0 + gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) =
      gen 0 + gen 1 := by
    rw [map_add, subst_gen_of_coeff_nil (by simp [coeff_gen]),
      subst_gen_of_coeff_nil (by simp [coeff_gen])]
    simp [add_comm]
  have hS2 : (subst ![gen 1, gen 0] (ch (gen 0) (gen 1) : Ass K (Fin 2)) : Ass K (Fin 2)) =
      ch (gen 1) (gen 0) := by
    rw [(isFilteredAlgHom_subst _).map_ch hx hy, subst_gen_of_coeff_nil (by simp [coeff_gen]),
      subst_gen_of_coeff_nil (by simp [coeff_gen])]
    simp
  have hR : tanExp ![gen 1, 0] (gen 1 : Ass K (Fin 2)) = gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    simp [tupleDer_gen]
  unfold tau
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    hE, hS, hF, hS2, (isFilteredAlgHom_tanExp _).map_ch hy hx, hR, tanExp_r_gen_zero]
  symm
  apply eq_ch_of_exp_eq (coeff_nil_ch _ _)
  have hc := (isFilteredAlgHom_conj (exp_neg_mul_exp hy) (exp_mul_exp_neg hy)).map_exp hx
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc
  rw [exp_ch, mul_assoc, ← hc, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg hy, one_mul]

/-- `τ` maps tangential automorphisms to tangential automorphisms: for a tangential derivation
`u` in two variables, `τ(exp u) = R (exp u)^{2,1} e^{-t/2}` is `exp w` for a tangential
derivation `w`. -/
theorem exists_tanExp_eq_tau [CharZero K] {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    ∃ w ∈ tder K 2, tanExp w = tau (tanExp u) :=
  ⟨tauTuple u, tauTuple_mem_tder hu, tanExp_tauTuple hu⟩

/-- Proposition 8.4 of the source, `τ² = 1`: if `F = exp u` satisfies `F (x + y) = ch(x, y)`,
then `τ(τ(F)) = F`. -/
theorem tau_tau [CharZero K] (u : Fin 2 → Ass K (Fin 2))
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tau (tau (tanExp u)) = tanExp u := by
  have hFh := isFilteredAlgHom_tanExp u
  have hg : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have h1 : GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) *
      (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1)) = (1 : Ass K (Fin 2)) := by
    rw [mul_assoc, ← mul_assoc (GradedCompletion.exp (-gen 0)), exp_neg_mul_exp (hg 0), one_mul,
      exp_neg_mul_exp (hg 1)]
  have h2 : GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) *
      (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0)) = (1 : Ass K (Fin 2)) := by
    rw [mul_assoc, ← mul_assoc (GradedCompletion.exp (gen 1)), exp_mul_exp_neg (hg 1), one_mul,
      exp_mul_exp_neg (hg 0)]
  have hC := isFilteredAlgHom_conj h1 h2
  -- `e^{-t/2} e^{-t/2} = e^{-t}`
  have hEE : tanExp (-(1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) *
      tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) = tanExp ((-1 : K) • ![gen 1, gen 0]) := by
    rw [← tanExp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  -- the operator `τ(τ(F))` is `R R^{2,1} F e^{-t}`
  have e1 : tau (tau (tanExp u)) =
      (tanExp ![gen 1, 0] * subst ![gen 1, gen 0] * tanExp ![gen 1, 0] * subst ![gen 1, gen 0]) *
        tanExp u * ((subst ![gen 1, gen 0] * tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) *
          subst ![gen 1, gen 0]) * tanExp (-(1 / 2 : K) • ![gen 1, gen 0])) := by
    unfold tau
    simp only [mul_assoc]
  rw [e1, subst_swap_mul_tanExp_smul_t, hEE, tanExp_r_mul_swap]
  have hE2 := isFilteredAlgHom_tanExp ((-1 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))
  refine IsFilteredAlgHom.ext_gen ((hC.comp hFh).comp hE2) hFh fun k => ?_
  have hh : coeff [] ((-1 : K) • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hh' : coeff [] (-((-1 : K) • (gen 0 + gen 1)) : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hch : coeff [] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 0 := coeff_nil_ch _ _
  have e2 : tanExp u ((-1 : K) • (gen 0 + gen 1)) = -ch (gen 0) (gen 1) := by
    rw [map_smul, hF, neg_one_smul]
  have e3 : GradedCompletion.exp (-ch (gen 0) (gen 1) : Ass K (Fin 2)) *
      (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1)) = 1 := by
    rw [← exp_ch, exp_neg_mul_exp hch]
  rw [Module.End.mul_apply, Module.End.mul_apply, tanExp_smul_t_gen, hFh.2.1, hFh.2.1,
    hFh.map_exp hh, hFh.map_exp hh', map_neg, e2, neg_neg, exp_ch, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  calc GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) *
        (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) * tanExp u (gen k) *
          GradedCompletion.exp (-ch (gen 0) (gen 1)) *
          (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1))) =
      (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) *
        (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1))) * tanExp u (gen k) *
          (GradedCompletion.exp (-ch (gen 0) (gen 1)) *
          (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1))) := by
        simp only [mul_assoc]
    _ = _ := by rw [h1, e3, one_mul, mul_one]

/-- Proposition 8.4 of the source in full: `τ` maps the solutions of the generalized
Kashiwara–Vergne problem to solutions, with the same Duflo function. If `F = exp u` is a
solution, then `τ(F) = exp w` for a tangential derivation `w` that is a solution, and every
Duflo function of `F` is a Duflo function of `τ(F)`: the Jacobian cocycle of
`τ(F) = R F^{2,1} e^{-t/2}` is `R · j(F^{2,1})`, and `R` sends `ch(y, x)` to `ch(x, y)`. -/
theorem IsSolution.tau_tanExp [CharZero K] {u : tder K 2} (h : IsSolution u) :
    ∃ w : tder K 2,
      tanExp (w : Fin 2 → Ass K (Fin 2)) = tau (tanExp (u : Fin 2 → Ass K (Fin 2))) ∧
        IsSolution w ∧ ∀ a, IsDufloFunction u a → IsDufloFunction w a := by
  have h1 : tanExp (tauTuple (u : Fin 2 → Ass K (Fin 2))) (gen 0 + gen 1) =
      ch (gen 0) (gen 1) := by
    rw [tanExp_tauTuple u.2]
    exact tau_apply_add h.1
  obtain ⟨a, ha2, ha⟩ := h.2
  exact ⟨⟨tauTuple u, tauTuple_mem_tder u.2⟩, tanExp_tauTuple u.2,
    ⟨h1, a, ha2, jac_tauTuple u.2 a ha⟩, fun b hb => ⟨hb.1, jac_tauTuple u.2 b hb.2⟩⟩

/-! ### The solution `Φ_F` of the pentagon equation -/

/-- For `F = 1` the operator `Φ_F` is the identity. -/
theorem pentagonSolution_zero [CharZero K] : pentagonSolution (0 : Fin 2 → Ass K (Fin 2)) = 1 := by
  have h : ∀ s : Fin 3 → Option (Fin 2), ins s (0 : Fin 2 → Ass K (Fin 2)) = 0 := by
    intro s
    funext i
    simp only [ins, Pi.zero_apply]
    cases s i <;> simp
  simp [pentagonSolution, h, tanExp_zero]

/-- For a tuple `u = (0, b)` every factor of `Φ_F` fixes `x`, so `Φ_F(x) = x`. -/
theorem pentagonSolution_apply_gen_zero [CharZero K] (b : Ass K (Fin 2)) :
    pentagonSolution ![0, b] (gen 0) = gen 0 := by
  have h : ∀ s : Fin 3 → Option (Fin 2), (s 0 = none ∨ s 0 = some 0) →
      tupleDer (ins s ![0, b]) (gen 0 : Ass K (Fin 3)) = 0 := by
    intro s hs
    rw [tupleDer_gen]
    rcases hs with hs | hs <;> simp [ins, hs]
  have hp : ∀ s : Fin 3 → Option (Fin 2), (s 0 = none ∨ s 0 = some 0) →
      tanExp (ins s ![0, b]) (gen 0 : Ass K (Fin 3)) = gen 0 := fun s hs =>
    tanExp_apply_of_tupleDer_eq_zero _ (h s hs)
  have hn : ∀ s : Fin 3 → Option (Fin 2), (s 0 = none ∨ s 0 = some 0) →
      tanExp (-ins s ![0, b]) (gen 0 : Ass K (Fin 3)) = gen 0 := fun s hs =>
    tanExp_apply_of_tupleDer_eq_zero _ (by rw [tupleDer_neg, LinearMap.neg_apply, h s hs, neg_zero])
  simp only [pentagonSolution, Module.End.mul_apply]
  rw [hp _ (Or.inr rfl), hp _ (Or.inl rfl), hn _ (Or.inr rfl), hn _ (Or.inr rfl)]

/-- For the tuple `r = (y, 0)`, which is a cocycle (`r^{2,3} - r^{12,3} + r^{1,23} - r^{1,2} = 0`),
the series `Φ_F(x)` has no term of degree two: coefficient of `x z`. -/
theorem coeff_pentagonSolution_r_xz :
    coeff [0, 2] (pentagonSolution ![(gen 1 : Ass ℚ (Fin 2)), 0] (gen 0)) = 0 := by
  unfold pentagonSolution
  rw [coeff_tanExp_four_gen _ _ _ _ _ (by simp)]
  simp [tupleDer_gen, tupleDer_neg, ins, Finset.sum_filter, Fin.sum_univ_succ,
    subst_gen_of_coeff_nil, coeff_gen, coeff_mul_gen, mul_add, add_mul]

/-- For the tuple `r = (y, 0)` the series `Φ_F(x)` has no term of degree two: coefficient of
`x y`. -/
theorem coeff_pentagonSolution_r_xy :
    coeff [0, 1] (pentagonSolution ![(gen 1 : Ass ℚ (Fin 2)), 0] (gen 0)) = 0 := by
  unfold pentagonSolution
  rw [coeff_tanExp_four_gen _ _ _ _ _ (by simp)]
  simp [tupleDer_gen, tupleDer_neg, ins, Finset.sum_filter, Fin.sum_univ_succ,
    subst_gen_of_coeff_nil, coeff_gen, coeff_mul_gen, mul_add, add_mul]

/-- Proposition 7.4 of the source for `F = exp r`, `r = (y, 0)`: the term of degree three of
`Φ_F(x)` is `[x, [y, z]] / 2`, in which `x y z` has coefficient `1 / 2`. For the inverse
`(F^{1,23})⁻¹ (F^{2,3})⁻¹ F^{1,2} F^{12,3}` of `Φ_F` the coefficient is `-1 / 2`. -/
theorem coeff_pentagonSolution_r_xyz :
    coeff [0, 1, 2] (pentagonSolution ![(gen 1 : Ass ℚ (Fin 2)), 0] (gen 0)) = 1 / 2 := by
  unfold pentagonSolution
  have h := (((hasExpansion_tanExp
    (-ins ![some 0, some 0, some 1] ![(gen 1 : Ass ℚ (Fin 2)), 0])).mul
    (hasExpansion_tanExp (-ins ![some 0, some 1, none] ![(gen 1 : Ass ℚ (Fin 2)), 0]))).mul
    (hasExpansion_tanExp (ins ![none, some 0, some 1] ![(gen 1 : Ass ℚ (Fin 2)), 0]))).mul
    (hasExpansion_tanExp (ins ![some 0, some 1, some 1] ![(gen 1 : Ass ℚ (Fin 2)), 0]))
  rw [h.coeff_apply_gen 0 (by simp)]
  simp [tupleDer_gen, tupleDer_neg, tupleDer_mul, ins, Finset.sum_filter, Fin.sum_univ_succ,
    subst_gen_of_coeff_nil, coeff_gen, coeff_mul_gen, coeff_gen_mul, mul_add, add_mul, mul_sub,
    sub_mul, mul_assoc]

/-- For the tuple `r^{2,1} = (0, x)` the coefficient of `x y z` in `Φ_F(z)` is `-1 / 2`; with the
factors `(F^{12,3})⁻¹` and `(F^{1,2})⁻¹` in the other order it would be `1 / 2`. -/
theorem coeff_pentagonSolution_r_swap_xyz :
    coeff [0, 1, 2] (pentagonSolution ![0, (gen 0 : Ass ℚ (Fin 2))] (gen 2)) = -(1 / 2) := by
  unfold pentagonSolution
  have h := (((hasExpansion_tanExp
    (-ins ![some 0, some 0, some 1] ![0, (gen 0 : Ass ℚ (Fin 2))])).mul
    (hasExpansion_tanExp (-ins ![some 0, some 1, none] ![0, (gen 0 : Ass ℚ (Fin 2))]))).mul
    (hasExpansion_tanExp (ins ![none, some 0, some 1] ![0, (gen 0 : Ass ℚ (Fin 2))]))).mul
    (hasExpansion_tanExp (ins ![some 0, some 1, some 1] ![0, (gen 0 : Ass ℚ (Fin 2))]))
  rw [h.coeff_apply_gen 2 (by simp)]
  simp [tupleDer_gen, tupleDer_neg, tupleDer_mul, ins, Finset.sum_filter, Fin.sum_univ_succ,
    subst_gen_of_coeff_nil, coeff_gen, coeff_mul_gen, coeff_gen_mul, mul_add, add_mul, mul_sub,
    sub_mul, mul_assoc]
  norm_num

/-- Proposition 7.1 of the source, first step: if `F = exp u` satisfies `F (x + y) = ch(x, y)`,
then `Φ_F` fixes `x + y + z`. -/
theorem pentagonSolution_apply_sum [CharZero K] (u : Fin 2 → Ass K (Fin 2))
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 :=
  KV.pentagonSolution_apply_sum u hF

/-- `Φ_F` is a tangential automorphism: for a tangential derivation `u` in two variables it is
the exponential of exactly one tangential derivation `φ` in three variables. -/
theorem existsUnique_tanExp_eq_pentagonSolution [CharZero K] {u : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) :
    ∃! φ : Fin 3 → Ass K (Fin 3), φ ∈ tder K 3 ∧ tanExp φ = pentagonSolution u :=
  ⟨pentTuple u, ⟨pentTuple_mem_tder hu, tanExp_pentTuple hu⟩, fun _ hφ =>
    tanExp_injOn_tder hφ.1 (pentTuple_mem_tder hu) (hφ.2.trans (tanExp_pentTuple hu).symm)⟩

/-- Proposition 7.1 of the source: if `F = exp u` satisfies `F (x + y) = ch(x, y)`, then
`Φ_F = exp φ` satisfies the pentagon equation (26),
`Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}`, between operators on series in four
variables. -/
theorem pentagonSolution_pentagon [CharZero K] {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) {φ : Fin 3 → Ass K (Fin 3)}
    (hφ : φ ∈ tder K 3) (hφu : tanExp φ = pentagonSolution u) :
    tanExp (ins ![some 0, some 0, some 1, some 2] φ) *
        tanExp (ins ![some 0, some 1, some 2, some 2] φ) =
      tanExp (ins ![some 0, some 1, some 2, none] φ) *
        tanExp (ins ![some 0, some 1, some 1, some 2] φ) *
        tanExp (ins ![none, some 0, some 1, some 2] φ) :=
  pentagon_of_tanExp_eq_pentagonSolution hu hF hφ hφu

/-- Proposition 7.1 of the source: for a solution `F = exp u` of the generalized
Kashiwara–Vergne problem, `Φ_F = exp φ` has Jacobian cocycle `j(Φ_F) = 0`; with
`pentagonSolution_apply_sum` this places `Φ_F` in the group `KV_3` of the source. -/
theorem jac_eq_zero_of_tanExp_eq_pentagonSolution [CharZero K] {u : tder K 2}
    (hu : IsSolution u) {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution (u : Fin 2 → Ass K (Fin 2))) : jac φ = 0 :=
  jac_eq_zero_of_isSolution hu hφ hφu

/-- Proposition 8.5 of the source: if `F = exp u` satisfies `F (x + y) = ch(x, y)`, then
`Φ_{τ(F)} = (Φ_F^{3,2,1})⁻¹`, where `τ(F) = exp w` and `Φ_F = exp φ`. -/
theorem pentagonSolution_tau [CharZero K] {u w : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) (hw : w ∈ tder K 2)
    (hwu : tanExp w = tau (tanExp u)) {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution u) :
    pentagonSolution w * tanExp (ins ![some 2, some 1, some 0] φ) = 1 := by
  have e : w = tauTuple u :=
    tanExp_injOn_tder hw (tauTuple_mem_tder hu) (hwu.trans (tanExp_tauTuple hu).symm)
  rw [e]
  exact pentagonSolution_tauTuple_mul hu hF hφ hφu.symm
    (tupleDer_sum_eq_zero_of_tanExp_eq_pentagonSolution hF hφu)

/-! ### Duflo functions and solutions of the generalized Kashiwara–Vergne problem -/

/-- The coefficient of `x y` in the Campbell–Hausdorff series `ch(x, y) = x + y + [x, y] / 2 + ⋯`
is `1 / 2`. -/
theorem coeff_ch_xy [CharZero K] :
    coeff [0, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 2 := by
  rw [coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) (by simp)]
  simp [coeff_gen, coeff_gen_mul]

/-- The identity does not solve the generalized Kashiwara–Vergne problem: `ch(x, y)` is not
`x + y`. -/
theorem not_isSolution_zero [CharZero K] : ¬ IsSolution (0 : tder K 2) := by
  intro h
  have h1 := congrArg (coeff [0, 1]) h.1
  rw [coeff_ch_xy] at h1
  simp [tanExp_zero, coeff_gen] at h1

/-- The identity does not solve the generalized Kashiwara–Vergne problem over the rational
numbers. -/
theorem not_isSolution_zero_rat : ¬ IsSolution (0 : tder ℚ 2) :=
  not_isSolution_zero

/-- The first Kashiwara–Vergne equation in degree two: if `u = (a_1, a_2)` gives a solution,
the coefficient of `y` in `a_1` exceeds the coefficient of `x` in `a_2` by `1 / 2`. So the term
of degree one of `u` is `r / 2 + α t` for some `α`, with `r = (y, 0)` and `t = (y, x)`. -/
theorem IsSolution.coeff_sub_coeff [CharZero K] {u : tder K 2} (h : IsSolution u) :
    coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) - coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) =
      1 / 2 := by
  have h1 := congrArg (coeff [0, 1]) h.1
  rw [coeff_ch_xy] at h1
  have hx : (gen 0 + gen 1 : Ass K (Fin 2)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 1 :=
    Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1)
  have h2 := coeff_eq_of_sub_mem_degreeGE
    (tanExp_sub_add_mem_degreeGE (u : Fin 2 → Ass K (Fin 2)) hx) (w := [0, 1]) (by simp)
  rw [h2] at h1
  simp [tupleDer_gen, coeff_gen, coeff_gen_mul, coeff_mul_gen] at h1
  rw [sub_eq_add_neg, h1]
  norm_num

/-- The series `0` is a Duflo function of the identity, whose Jacobian cocycle is `0`. -/
theorem isDufloFunction_zero_zero [CharZero K] : IsDufloFunction (0 : tder K 2) 0 := by
  refine ⟨dvd_zero _, ?_⟩
  simp [jac_zero, evalSeries_zero]

/-- The tuple `α t`, `t = (y, x)`, is a tangential derivation. -/
theorem smul_t_mem_tder (α : K) :
    α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine (tder K 2).smul_mem α (mem_tder_iff.mpr fun k => ?_)
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [coeff_gen]⟩
  · exact ⟨gen_mem_lie 0, by simp [coeff_gen]⟩

/-- A Duflo function away from the identity: for `t = (y, x)` the automorphism `exp(α t)` is the
conjugation `f ↦ e^{-α (x + y)} f e^{α (x + y)}`; its Jacobian cocycle vanishes, so the zero
series is a Duflo function of it. -/
theorem isDufloFunction_smul_t [CharZero K] (α : K) :
    IsDufloFunction (⟨_, smul_t_mem_tder α⟩ : tder K 2) 0 := by
  have h : jac (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) = 0 := by
    refine (jac_eq_zero_iff fun k => ?_).2 ?_
    · fin_cases k <;> simp [coeff_gen]
    · rw [map_smul]
      have ht : (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) = infBraid K 2 0 1 := by
        funext k
        fin_cases k <;> simp [infBraid]
      rw [ht, div_infBraid (by decide), smul_zero]
  refine ⟨dvd_zero _, ?_⟩
  rw [h]
  simp [evalSeries_zero]

/-- The automorphism `exp(α t)` is not the identity for `α ≠ 0`: the coefficient of `x y` in the
image of `x` is `α`. -/
theorem coeff_tanExp_smul_t_xy [CharZero K] (α : K) :
    coeff [0, 1] (tanExp (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (gen 0)) = α := by
  rw [coeff_tanExp]
  simp [Finset.sum_range_succ, pow_succ, tupleDer_gen, tupleDer_mul, coeff_mul, coeff_gen]

/-- The terms of degree `0` and `1` of a power series play no role in the equation of a Duflo
function: if `j(F)`, for `F = exp u`, is the class of `a(x) + a(y) - a(ch(x, y))` for a power
series `a`, then `a` without its terms of degree `0` and `1` is a Duflo function of `F`. The
map `tr` kills the constants, and the class in `tr_2` of the Campbell–Hausdorff series
`ch(x, y)` is the class of `x + y`. -/
theorem isDufloFunction_sub_terms [CharZero K] (u : tder K 2) (a : PowerSeries K)
    (h : jac (u : Fin 2 → Ass K (Fin 2)) = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1)))) :
    IsDufloFunction u (a - PowerSeries.C (PowerSeries.coeff 0 a) -
      PowerSeries.coeff 1 a • PowerSeries.X) :=
  ⟨X_sq_dvd_sub_terms a, h.trans (tr.mk_duflo_sub_terms a).symm⟩

/-- A Duflo function lies in `s ^ 2 K[[s]]`: it has no terms of degree `0` and `1`. -/
theorem IsDufloFunction.coeff_zero_one [CharZero K] {u : tder K 2} {a : PowerSeries K}
    (h : IsDufloFunction u a) : PowerSeries.coeff 0 a = 0 ∧ PowerSeries.coeff 1 a = 0 :=
  ⟨PowerSeries.X_pow_dvd_iff.1 h.1 0 (by norm_num),
    PowerSeries.X_pow_dvd_iff.1 h.1 1 (by norm_num)⟩

/-- The Duflo function of a tangential automorphism is unique: two Duflo functions of the same
automorphism are equal. -/
theorem IsDufloFunction.unique [CharZero K] {u : tder K 2} {a b : PowerSeries K}
    (ha : IsDufloFunction u a) (hb : IsDufloFunction u b) : a = b := by
  have h : tr.mk (evalSeries (a - b) (gen 0) + evalSeries (a - b) (gen 1) -
      evalSeries (a - b) (ch (gen 0) (gen 1)) : Ass K (Fin 2)) = 0 := by
    have e : ∀ f : Ass K (Fin 2), evalSeries (a - b) f = evalSeries a f - evalSeries b f := by
      intro f
      rw [sub_eq_add_neg, evalSeries_add, ← neg_one_smul K b, evalSeries_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [e, e, e]
    have h1 := ha.2.symm.trans hb.2
    rw [← sub_eq_zero, ← map_sub] at h1
    rw [← h1]
    congr 1
    abel
  ext k
  by_cases hk : 2 ≤ k
  · have h2 := coeff_eq_zero_of_mk_duflo_eq_zero h hk
    rwa [map_sub, sub_eq_zero] at h2
  · rw [PowerSeries.X_pow_dvd_iff.1 ha.1 k (by omega),
      PowerSeries.X_pow_dvd_iff.1 hb.1 k (by omega)]

/-- The series `s` satisfies the equation of a Duflo function for the identity, over the
rational numbers: `j(1) = 0` is the class of `x + y - ch(x, y)`. It is not a Duflo function of
the identity, whose Duflo function is `0`: a Duflo function has no term of degree one. -/
theorem not_isDufloFunction_zero_X_rat :
    jac ((0 : tder ℚ 2) : Fin 2 → Ass ℚ (Fin 2)) =
        tr.mk (evalSeries PowerSeries.X (gen 0) + evalSeries PowerSeries.X (gen 1) -
          evalSeries PowerSeries.X (ch (gen 0) (gen 1))) ∧
      ¬ IsDufloFunction (0 : tder ℚ 2) PowerSeries.X := by
  constructor
  · have hx : coeff [] (gen 0 : Ass ℚ (Fin 2)) = 0 := by simp [coeff_gen]
    have hy : coeff [] (gen 1 : Ass ℚ (Fin 2)) = 0 := by simp [coeff_gen]
    rw [evalSeries_X hx, evalSeries_X hy, evalSeries_X (coeff_nil_ch _ _), map_sub,
      tr.mk_ch (gen_mem_lie 0) (gen_mem_lie 1), sub_self]
    exact jac_zero
  · intro h
    have h1 := (IsDufloFunction.coeff_zero_one h).2
    simp at h1

/-- The constant series `1` satisfies the equation of a Duflo function for the identity, over
the rational numbers, and is not a Duflo function of the identity: a Duflo function has no
constant term. -/
theorem not_isDufloFunction_zero_one_rat :
    jac ((0 : tder ℚ 2) : Fin 2 → Ass ℚ (Fin 2)) =
        tr.mk (evalSeries 1 (gen 0) + evalSeries 1 (gen 1) -
          evalSeries 1 (ch (gen 0) (gen 1))) ∧
      ¬ IsDufloFunction (0 : tder ℚ 2) 1 := by
  constructor
  · have e : (1 : PowerSeries ℚ) = PowerSeries.C 1 := (map_one _).symm
    rw [e, evalSeries_C, evalSeries_C, evalSeries_C, map_one, add_sub_cancel_right, tr.mk_one]
    exact jac_zero
  · intro h
    have h1 := (IsDufloFunction.coeff_zero_one h).1
    simp at h1

/-- The second equation of the generalized Kashiwara–Vergne problem asks that `j(F)` lies in
the image of `δ̃`, a map on all power series in one variable: `F = exp u` is a solution exactly
when `F (x + y) = ch(x, y)` and `j(F)` is the class of `a(x) + a(y) - a(ch(x, y))` for some
power series `a`, with or without terms of degree `0` and `1`. -/
theorem isSolution_iff_exists_jac_eq [CharZero K] (u : tder K 2) :
    IsSolution u ↔
      tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧
        ∃ a : PowerSeries K, jac (u : Fin 2 → Ass K (Fin 2)) =
          tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
            evalSeries a (ch (gen 0) (gen 1))) := by
  constructor
  · rintro ⟨h1, a, ha⟩
    exact ⟨h1, a, ha.2⟩
  · rintro ⟨h1, a, ha⟩
    exact ⟨h1, _, isDufloFunction_sub_terms u a ha⟩

/-- The second Kashiwara–Vergne equation in degree two: if `a` is a Duflo function of `exp u`
for `u = (A, B)`, the coefficients of `x y` in `B` and in `A` differ by `-2 a_2`, where `a_2` is
the coefficient of `s ^ 2` in `a`. In degree two `j(F)` is the divergence of `u`, the class of
`x y` times the difference of these coefficients, and the class of `a(x) + a(y) - a(ch(x, y))`
is `a_2` times the class of `x ^ 2 + y ^ 2 - (x + y) ^ 2`. -/
theorem IsDufloFunction.coeff_sub_coeff [CharZero K] {u : tder K 2} {a : PowerSeries K}
    (h2 : IsDufloFunction u a) :
    coeff [0, 1] ((u : Fin 2 → Ass K (Fin 2)) 1) -
        coeff [0, 1] ((u : Fin 2 → Ass K (Fin 2)) 0) = -2 * PowerSeries.coeff 2 a := by
  have hu := u.2
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hu
  replace h2 := h2.2
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at *
  have hA := (hu 0).1
  have hB := (hu 1).1
  have hAx : coeff [0] (v 0) = 0 := (hu 0).2
  have hBy : coeff [1] (v 1) = 0 := (hu 1).2
  have hA0 : coeff [] (v 0) = 0 := coeff_nil_of_mem_lie hA
  have hB0 : coeff [] (v 1) = 0 := coeff_nil_of_mem_lie hB
  have hAyx := coeff_pair_add_coeff_swap_of_mem_lie hA 0 1
  have hv0 : ∀ k, coeff [] (v k) = 0 := fun k => by fin_cases k <;> assumption
  -- the functional on `tr` that reads off the class of `x y`
  have hφc : ∀ f g : Ass K (Fin 2),
      (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (f * g) =
        (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (g * f) := by
    intro f g
    simp only [LinearMap.add_apply, coeff_mul, List.length_cons, List.length_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, List.take, List.drop]
    ring
  have hφ1 : (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) 1 = 0 := by
    simp [coeff_one]
  rw [jac] at h2
  have e4 := tr.apply_eq_of_mk_eq _ hφ1 hφc h2
  have hD : (∑ k, gen k * partialDeriv k (v k) : Ass K (Fin 2)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 2 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    match w, hw with
    | [], _ => simp [Fin.sum_univ_two, coeff_gen_mul]
    | [z], _ =>
      fin_cases z <;> simp [Fin.sum_univ_two, coeff_gen_mul, coeff_partialDeriv, hAx, hBy]
  have hm : ∀ (m : ℕ) (w : List (Fin 2)), w.length = 2 → 0 < m →
      coeff w ((tupleDer v ^ m) (∑ k, gen k * partialDeriv k (v k))) = 0 := by
    intro m w hw hm
    exact mem_degreeGE_iff_coeff.mp
      (tupleDer_pow_mem_degreeGE_mul v (fun k => mem_degreeGE_one_iff.mpr (hv0 k)) m hD) w
      (by rw [hw]; omega)
  have hc : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have c0 := hc [] (by simp)
  have c1 := hc [0] (by simp)
  have c2 := hc [1] (by simp)
  have c3 := hc [0, 1] (by simp)
  have c4 := hc [1, 0] (by simp)
  simp [coeff_gen, coeff_gen_mul] at c0 c1 c2 c3 c4
  simp only [LinearMap.add_apply, coeff_sum, map_sub, map_add, Ass.coeff_evalSeries,
    List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, map_smul,
    smul_eq_mul, hm 1 [0, 1] rfl one_pos, hm 2 [0, 1] rfl two_pos, hm 1 [1, 0] rfl one_pos,
    hm 2 [1, 0] rfl two_pos] at e4
  simp [Fin.sum_univ_two, coeff_gen, coeff_partialDeriv, coeff_one, pow_succ, coeff_mul,
    Finset.sum_range_succ, c0, c1, c2, c3, c4] at e4
  linear_combination e4 - hAyx

/-- The Duflo functions `a` of every solution have the coefficient `a_2 = 1 / 48`. This is
Proposition 6.2 of the source in degree two: the even part of a Duflo function is
`(1 / 2) log ((e^{s/2} - e^{-s/2}) / s) = s ^ 2 / 48 + ⋯`. Write `u = (A, B)` with
`A = p y + c [x, y] + ⋯` and `B = q x + d [x, y] + ⋯`. The first equation gives `p - q = 1 / 2`
in degree two and, on the words `x x y` and `x y y` in degree three, `c - q / 4 = 1 / 12` and
`d - p / 4 = -1 / 12`; the second equation in degree two gives `d - c = -2 a_2`. -/
theorem IsSolution.coeff_two [CharZero K] {u : tder K 2} {a : PowerSeries K}
    (h : IsSolution u) (ha : IsDufloFunction u a) : PowerSeries.coeff 2 a = 1 / 48 := by
  have e1 := IsSolution.coeff_sub_coeff h
  have e4 := IsDufloFunction.coeff_sub_coeff ha
  obtain ⟨h1, -⟩ := h
  have hu := u.2
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hu
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at *
  have hA := (hu 0).1
  have hB := (hu 1).1
  have hAx : coeff [0] (v 0) = 0 := (hu 0).2
  have hBy : coeff [1] (v 1) = 0 := (hu 1).2
  have hA0 : coeff [] (v 0) = 0 := coeff_nil_of_mem_lie hA
  have hB0 : coeff [] (v 1) = 0 := coeff_nil_of_mem_lie hB
  have hAxx : coeff [0, 0] (v 0) = 0 := coeff_replicate_of_mem_lie hA 0 (k := 2) (by norm_num)
  have hBxx : coeff [0, 0] (v 1) = 0 := coeff_replicate_of_mem_lie hB 0 (k := 2) (by norm_num)
  have hAyy : coeff [1, 1] (v 0) = 0 := coeff_replicate_of_mem_lie hA 1 (k := 2) (by norm_num)
  have hByy : coeff [1, 1] (v 1) = 0 := coeff_replicate_of_mem_lie hB 1 (k := 2) (by norm_num)
  -- the first equation on the words `x x y` and `x y y`
  have e2 := congrArg (coeff [0, 0, 1]) h1
  rw [coeff_ch_xxy, coeff_tanExp_add_xxy hA0 hB0 hAx hAxx hBxx] at e2
  have e3 := congrArg (coeff [0, 1, 1]) h1
  rw [coeff_ch_xyy, coeff_tanExp_add_xyy hA0 hB0 hBy hAyy hByy] at e3
  linear_combination (1 / 2 : K) * e4 + (1 / 2 : K) * e2 + (1 / 2 : K) * e3 -
    (1 / 4 : K) * (coeff [1] (v 0) - coeff [0] (v 1) + 1 / 2) * e1

/-- Proposition 6.1 of the source in degree four, for every tangential derivation `u`: the
coefficients of a Duflo function `a` of `exp u` satisfy `10 a_4 = 4 a_2 ^ 2 - a_2 / 6`. The term
`a_2 / 6` comes from the terms of degree two and three of `ch(x, y)` in
`tr (a(x) + a(y) - a(ch(x, y)))`; with `x + y` in place of `ch(x, y)` it would be absent. -/
theorem IsDufloFunction.coeff_four [CharZero K] {u : tder K 2} {a : PowerSeries K}
    (h : IsDufloFunction u a) :
    10 * PowerSeries.coeff 4 a = 4 * PowerSeries.coeff 2 a ^ 2 - PowerSeries.coeff 2 a / 6 := by
  have h1 := IsDufloFunction.coeff_sub_coeff h
  have h2 := sq_coeff_sub_coeff_of_jac_eq u.2 h.2
  rw [h1] at h2
  linear_combination (-1 : K) * h2

/-- The Duflo functions `a` of every solution have the coefficient `a_4 = -1 / 5760`. This is
Proposition 6.2 of the source in degree four: the even part of a Duflo function is
`(1 / 2) log ((e^{s/2} - e^{-s/2}) / s) = s ^ 2 / 48 - s ^ 4 / 5760 + ⋯`. -/
theorem IsSolution.coeff_four [CharZero K] {u : tder K 2} {a : PowerSeries K}
    (h : IsSolution u) (ha : IsDufloFunction u a) : PowerSeries.coeff 4 a = -1 / 5760 := by
  have h2 := IsSolution.coeff_two h ha
  have h4 := IsDufloFunction.coeff_four ha
  rw [h2] at h4
  linear_combination (1 / 10 : K) * h4

/-- A solution of the generalized Kashiwara–Vergne problem with rational coefficients exists,
with a Duflo function whose coefficient of `s ^ 4` is `-1 / 5760`: the Knizhnik–Zamolodchikov
associator gives a solution over the complex numbers, which descends to the rationals. For the
class of `a(x) + a(y) - a(x + y)`, with `x + y` in place of `ch(x, y)`, no tangential derivation
has such a series `a`: the coefficient `a_4` would be a square divided by `10`. With the
divergence of `u` in place of `j(exp u)`, every solution would have `a_4 = -1 / 2880`. -/
theorem exists_isSolution_coeff_four_rat :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ),
      IsSolution u ∧ IsDufloFunction u a ∧ PowerSeries.coeff 4 a = -1 / 5760 := by
  have hμ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hΦ := isDrinfeldAssociator_subst_swap_smul hμ Associator.isDrinfeldAssociator_phi
  obtain ⟨w, -, -, hs, -, ht⟩ := exists_solution_of_isDrinfeldAssociator _ hΦ
  obtain ⟨u, hu, -⟩ := exists_symmetric_solution_of_complex ⟨w, hs, ht⟩ ℚ
  obtain ⟨a, ha⟩ := hu.2
  exact ⟨u, a, hu, ha, IsSolution.coeff_four hu ha⟩

/-- A solution of the generalized Kashiwara–Vergne problem with rational coefficients exists,
and the coefficient of `s ^ 2` of its Duflo function is `1 / 48`. With the sign `+` before
`a(ch(x, y))` no tangential automorphism would have such a Duflo function: the terms `x x` of
the class of `a(x) + a(y) + a(ch(x, y))` are `2 a_2 x x`, and `j(exp u)` has no term `x x`. -/
theorem exists_isSolution_coeff_two_rat :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ),
      IsSolution u ∧ IsDufloFunction u a ∧ PowerSeries.coeff 2 a = 1 / 48 := by
  obtain ⟨u, a, hu, ha, -⟩ := exists_isSolution_coeff_four_rat
  exact ⟨u, a, hu, ha, IsSolution.coeff_two hu ha⟩

/-- Proposition 6.2 of the source in degree three: the odd part of a Duflo function is free.
From a solution with the Duflo function `a` there is, for every scalar `c`, a solution with the
Duflo function `a + c s ^ 3`: the product of the first on the right with the tangential
automorphism `exp (-3 c σ)` of `σ = ([y, [y, x]], [x, [x, y]])`, which fixes `x + y` and whose
Jacobian cocycle is the class of `c (x ^ 3 + y ^ 3 - (x + y) ^ 3)`. -/
theorem IsSolution.exists_isDufloFunction_add_monomial_three [CharZero K] {u : tder K 2}
    (hu : IsSolution u) {a : PowerSeries K} (ha : IsDufloFunction u a) (c : K) :
    ∃ v : tder K 2, IsSolution v ∧ IsDufloFunction v (a + PowerSeries.monomial 3 c) :=
  exists_isSolution_add_monomial_three hu ha c

/-- Every rational number is the coefficient of `s ^ 3` in a Duflo function of some solution of
the generalized Kashiwara–Vergne problem, while the coefficients of `s ^ 2` and of `s ^ 4` are
`1 / 48` and `-1 / 5760` for every solution. -/
theorem exists_isSolution_coeff_three_rat (c : ℚ) :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ),
      IsSolution u ∧ IsDufloFunction u a ∧ PowerSeries.coeff 3 a = c := by
  obtain ⟨u, a, hu, ha, -⟩ := exists_isSolution_coeff_four_rat
  obtain ⟨v, hv, hb⟩ :=
    IsSolution.exists_isDufloFunction_add_monomial_three hu ha (c - PowerSeries.coeff 3 a)
  exact ⟨v, _, hv, hb, by simp⟩

/-- A solution `u = (p y + ⋯, q x + ⋯)` with rational coefficients and `p - q = 1 / 2` exists.
The right side of the first equation is `ch(x, y) = log (e^x e^y)`: with `ch(y, x)` every
solution would have `p - q = -1 / 2`. -/
theorem exists_isSolution_coeff_sub_coeff_rat :
    ∃ u : tder ℚ 2, IsSolution u ∧
      coeff [1] ((u : Fin 2 → Ass ℚ (Fin 2)) 0) - coeff [0] ((u : Fin 2 → Ass ℚ (Fin 2)) 1) =
        1 / 2 := by
  obtain ⟨u, -, hu, -, -⟩ := exists_isSolution_coeff_four_rat
  exact ⟨u, hu, IsSolution.coeff_sub_coeff hu⟩

/-- The series `s ^ 2` is not a Duflo function of the identity: the Jacobian cocycle of the
identity is `0`, and the class of `x ^ 2 + y ^ 2 - ch(x, y) ^ 2` starts with `-2 tr (x y)`. -/
theorem not_isDufloFunction_zero_X_sq :
    ¬ IsDufloFunction (0 : tder ℚ 2) (PowerSeries.X ^ 2) := by
  intro h
  have h1 := IsDufloFunction.coeff_sub_coeff h
  simp [PowerSeries.coeff_X_pow] at h1

/-- The tuple `(0, [x, [x, y]])` is a tangential derivation. -/
theorem zero_lie_xxy_mem_tder :
    (![0, gen 0 * (gen 0 * gen 1 - gen 1 * gen 0) - (gen 0 * gen 1 - gen 1 * gen 0) * gen 0] :
      Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨(lie K (Fin 2)).zero_mem', by simp⟩
  · exact ⟨mul_sub_mul_mem_lie (gen_mem_lie 0) (mul_sub_mul_mem_lie (gen_mem_lie 0)
      (gen_mem_lie 1)), by simp [coeff_gen_mul, coeff_mul_gen]⟩

/-- A tangential derivation with non-zero Jacobian cocycle and no Duflo function:
`u = (0, [x, [x, y]])`. In degree three `j(exp u)` is the divergence of `u`, the class of
`y x x`, while the class of `a(x) + a(y) - a(ch(x, y))` is `-3 a_3` times the sum of the
classes of `x x y` and `x y y`. -/
theorem not_isDufloFunction_zero_lie_xxy [CharZero K] (a : PowerSeries K) :
    ¬ IsDufloFunction (⟨_, zero_lie_xxy_mem_tder⟩ : tder K 2) a := by
  intro h
  replace h := h.2
  rw [jac] at h
  -- the series `x (∂_x A) + y (∂_y B)` is `y x x`
  have hD : (∑ k, gen k * partialDeriv k ((![0, gen 0 * (gen 0 * gen 1 - gen 1 * gen 0) -
      (gen 0 * gen 1 - gen 1 * gen 0) * gen 0] : Fin 2 → Ass K (Fin 2)) k)) =
      gen 1 * (gen 0 * gen 0) := by
    simp [Fin.sum_univ_two, mul_sub, sub_mul, ← mul_assoc, partialDeriv_mul_gen]
  simp only [hD] at h
  clear hD
  generalize (![0, gen 0 * (gen 0 * gen 1 - gen 1 * gen 0) -
      (gen 0 * gen 1 - gen 1 * gen 0) * gen 0] : Fin 2 → Ass K (Fin 2)) = v at h
  have hD3 : (gen 1 * (gen 0 * gen 0) : Ass K (Fin 2)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 3 :=
    Ass.mul_mem_degreeGE (m := 1) (n := 2) (gen_mem_degreeGE_one (1 : Fin 2))
      (Ass.mul_mem_degreeGE (m := 1) (n := 1) (gen_mem_degreeGE_one (0 : Fin 2))
        (gen_mem_degreeGE_one (0 : Fin 2)))
  -- on the words of length three only the first term of `j(exp u)` counts
  have hg : ∀ w : List (Fin 2), w.length = 3 → coeff w (Ass.sum fun m =>
      ((m + 1).factorial : K)⁻¹ • (tupleDer v ^ m) (gen 1 * (gen 0 * gen 0))) =
        coeff w (gen 1 * (gen 0 * gen 0) : Ass K (Fin 2)) := by
    intro w hw
    rw [coeff_sum, hw, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro m _
      rw [map_smul, mem_degreeGE_iff_coeff.mp (tupleDer_pow_mem_degreeGE v (m + 1) hD3) w
        (by omega), smul_zero]
  -- the Campbell–Hausdorff series on the words of length at most two, and two shuffle relations
  have hc : (ch (gen 0) (gen 1) : Ass K (Fin 2)) ∈ lie K (Fin 2) :=
    ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hl : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have c0 := hl [] (by simp)
  have c1 := hl [0] (by simp)
  have c2 := hl [1] (by simp)
  have c3 := hl [0, 0] (by simp)
  have c4 := hl [0, 1] (by simp)
  have c5 := hl [1, 0] (by simp)
  have c6 := hl [1, 1] (by simp)
  simp [coeff_gen, coeff_gen_mul] at c0 c1 c2 c3 c4 c5 c6
  have s1 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0, 0] [1]
  have s2 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [1, 1]
  simp [shuffles, shufflesAux] at s1 s2
  -- compare the classes of `x x y` and of `x y y` on both sides
  rw [← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate] at h
  have h1 := h [0, 0, 1] (by simp)
  have h2 := h [0, 1, 1] (by simp)
  have he : ∀ (f : Ass K (Fin 2)) (w : List (Fin 2)), w.length = 3 →
      coeff w (Ass.evalSeries a f) =
        ∑ k ∈ Finset.range 4, PowerSeries.coeff k a * coeff w (f ^ k) :=
    fun f w hw => by rw [Ass.coeff_evalSeries, hw]
  have r1 : ([0, 0, 1] : List (Fin 2)).rotate 1 = [0, 1, 0] := rfl
  have r2 : ([0, 0, 1] : List (Fin 2)).rotate 2 = [1, 0, 0] := rfl
  have r3 : ([0, 1, 1] : List (Fin 2)).rotate 1 = [1, 1, 0] := rfl
  have r4 : ([0, 1, 1] : List (Fin 2)).rotate 2 = [1, 0, 1] := rfl
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    map_sub, map_add, List.rotate_zero, r1, r2, r3, r4] at h1 h2
  rw [hg _ rfl, hg _ rfl, hg _ rfl] at h1 h2
  generalize (ch (gen 0) (gen 1) : Ass K (Fin 2)) = c at *
  simp [he, Finset.sum_range_succ, coeff_gen_pow, pow_succ, coeff_mul, coeff_gen, coeff_one, c0,
    c1, c2, c3, c4, c5, c6] at h1 h2
  have h3 : (1 : K) = 0 := by
    linear_combination h1 - PowerSeries.coeff 1 a * s1 - h2 + PowerSeries.coeff 1 a * s2
  exact one_ne_zero h3

/-- The second equation of the generalized Kashiwara–Vergne problem does not follow from the
first: over the rational numbers some tangential automorphism `F` has `F (x + y) = ch(x, y)` and
is no solution. It is a solution times the exponential of a tangential derivation of degree five
that kills `x + y` and whose divergence is no class of `a(x) + a(y) - a(x + y)`. -/
theorem exists_apply_add_eq_ch_not_isSolution_rat :
    ∃ u : tder ℚ 2,
      tanExp (u : Fin 2 → Ass ℚ (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧
        ¬ IsSolution u := by
  obtain ⟨u, hu, h1, hne⟩ := exists_first_equation_not_duflo ℚ
  refine ⟨⟨u, hu⟩, h1, fun ⟨_, a, _, ha⟩ => hne (-a) ?_⟩
  have hc : tanExp (-u) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← h1]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  rw [jac_neg_of_mem_tder hu, ha,
    tr_map_tanExp_mk_duflo ((tder ℚ 2).neg_mem hu) a (coeff_nil_ch _ _) hc, KV.evalSeries_neg,
    KV.evalSeries_neg, KV.evalSeries_neg, ← map_neg tr.mk]
  congr 1
  abel

/-! ### Twists of `Φ_F`, its fibres and Theorem 7.1 -/

/-- If two tangential derivations commute, so do their negatives. -/
theorem commute_tupleDer_neg_neg {n : ℕ} {a b : Fin n → Ass K (Fin n)}
    (h : Commute (tupleDer a) (tupleDer b)) : Commute (tupleDer (-a)) (tupleDer (-b)) := by
  rw [← neg_one_smul K a, ← neg_one_smul K b, tupleDer_smul, tupleDer_smul]
  exact (h.smul_left _).smul_right _

/-- For a tangential derivation `g` that kills `x + y` and `G = exp g`, the factors `G^{1,2}` and
`F^{12,3}` commute, and so do `G^{2,3}` and `F^{1,23}`, in every tangential automorphism `F`:
this gives equation (28) of the source, `Φ_{F G} = (G^{12,3})⁻¹ (G^{1,2})⁻¹ Φ_F G^{2,3} G^{1,23}`,
the twist of `Φ_F` by `G`. -/
theorem pentagonSolution_twist [CharZero K] {u g w : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hg : g ∈ tder K 2) (hg0 : tupleDer g (gen 0 + gen 1) = 0) (hw : w ∈ tder K 2)
    (h : tanExp w = tanExp u * tanExp g) :
    pentagonSolution w =
      tanExp (-ins ![some 0, some 0, some 1] g) * tanExp (-ins ![some 0, some 1, none] g) *
        pentagonSolution u *
        tanExp (ins ![none, some 0, some 1] g) * tanExp (ins ![some 0, some 1, some 1] g) := by
  have hle := tder_le_tupleDegGE_one (K := K) 2
  have hle3 := tder_le_tupleDegGE_one (K := K) 3
  have e : w = bch u g := tanExp_injOn_tder hw (bch_mem_tder hu hg)
    (by rw [h, tanExp_bch (hle hu) (hle hg)])
  have hins : ∀ s : Fin 3 → Option (Fin 2),
      tanExp (ins s w) = tanExp (ins s u) * tanExp (ins s g) := fun s => by
    rw [e, ins_bch, tanExp_bch (hle3 (ins_mem_tder s hu)) (hle3 (ins_mem_tder s hg))]
  have hneg : ∀ s : Fin 3 → Option (Fin 2),
      tanExp (-ins s w) = tanExp (-ins s g) * tanExp (-ins s u) := fun s => by
    refine left_inv_eq_right_inv (tanExp_neg_mul_tanExp (ins s w)) ?_
    rw [hins, mul_assoc, ← mul_assoc (tanExp (ins s g)), tanExp_mul_tanExp_neg, one_mul,
      tanExp_mul_tanExp_neg]
  have hg0' : tupleDer g (∑ l, gen l) = 0 := by rwa [Fin.sum_univ_two]
  have h1 : Commute (tanExp (-ins ![some 0, some 0, some 1] u : Fin 3 → Ass K (Fin 3)))
      (tanExp (-ins ![some 0, some 1, none] g)) := by
    refine commute_tanExp_of_commute ?_
    refine commute_tupleDer_neg_neg ?_
    exact (commute_tupleDer_ins_of_special ![some 0, some 0, some 1] ![some 0, some 1, none]
      (0 : Fin 2) (by decide) hg0' u).symm
  have h2 : Commute (tanExp (ins ![none, some 0, some 1] g : Fin 3 → Ass K (Fin 3)))
      (tanExp (ins ![some 0, some 1, some 1] u)) :=
    commute_tanExp_of_commute (commute_tupleDer_ins_of_special ![some 0, some 1, some 1]
      ![none, some 0, some 1] (1 : Fin 2) (by decide) hg0' u)
  unfold pentagonSolution
  rw [hins, hins, hneg, hneg]
  simp only [← mul_assoc]
  rw [mul_assoc (tanExp (-ins ![some 0, some 0, some 1] g)) _
    (tanExp (-ins ![some 0, some 1, none] g)), h1.eq, ← mul_assoc]
  simp only [mul_assoc]
  rw [← mul_assoc (tanExp (ins ![none, some 0, some 1] g)) (tanExp (ins ![some 0, some 1, some 1] u)),
    h2.eq]
  simp only [mul_assoc]

/-- The tuple `c = t^{1,2} + t^{12,3} = t^{2,3} + t^{1,23}` is `t^{1,2} + t^{1,3} + t^{2,3}`. -/
theorem ins_t_add_ins_t (s s' : Fin 3 → Option (Fin 2))
    (hs : s = ![some 0, some 1, none] ∧ s' = ![some 0, some 0, some 1] ∨
      s = ![none, some 0, some 1] ∧ s' = ![some 0, some 1, some 1]) :
    ins s ![gen 1, gen 0] + ins s' ![gen 1, gen 0] =
      (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2 : Fin 3 → Ass K (Fin 3)) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext k <;> fin_cases k <;>
    simp [ins, infBraid, Finset.sum_filter, Fin.sum_univ_three, subst_gen_of_coeff_nil,
      coeff_gen] <;> abel

/-- If `F = exp u` satisfies `F (x + y) = ch(x, y)`, then `Φ_{F exp(λ t)} = Φ_F` for `t = (y, x)`:
`c = t^{1,2} + t^{1,3} + t^{2,3}` commutes with `log Φ_F`. -/
theorem pentagonSolution_eq_of_mul_tanExp_smul_t [CharZero K] {u w : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) (hw : w ∈ tder K 2)
    (l : K) (h : tanExp w = tanExp u * tanExp (l • ![gen 1, gen 0])) :
    pentagonSolution w = pentagonSolution u := by
  have ht : tupleDer (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = 0 := by
    rw [map_add, tupleDer_gen, tupleDer_gen]
    simp
  have ht' : tupleDer (l • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (gen 0 + gen 1) = 0 := by
    rw [tupleDer_smul, LinearMap.smul_apply, ht, smul_zero]
  have hsum : tupleDer (l • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (∑ k, gen k) = 0 := by
    rwa [Fin.sum_univ_two]
  have e : pentagonSolution w = _ :=
    pentagonSolution_twist hu (smul_t_mem_tder l) ht' hw h
  have c1 : Commute
      (tupleDer (-ins ![some 0, some 0, some 1] (l • ![gen 1, gen 0]) : Fin 3 → Ass K (Fin 3)))
      (tupleDer (-ins ![some 0, some 1, none] (l • ![gen 1, gen 0]))) := by
    refine commute_tupleDer_neg_neg ?_
    exact (commute_tupleDer_ins_of_special ![some 0, some 0, some 1] ![some 0, some 1, none]
      (0 : Fin 2) (by decide) hsum _).symm
  have c2 : Commute
      (tupleDer (ins ![none, some 0, some 1] (l • ![gen 1, gen 0]) : Fin 3 → Ass K (Fin 3)))
      (tupleDer (ins ![some 0, some 1, some 1] (l • ![gen 1, gen 0]))) :=
    commute_tupleDer_ins_of_special ![some 0, some 1, some 1] ![none, some 0, some 1]
      (1 : Fin 2) (by decide) hsum _
  rw [e, mul_assoc _ (tanExp (ins ![none, some 0, some 1] _)), ← tanExp_add_of_commute _ _ c1,
    ← tanExp_add_of_commute _ _ c2, ← neg_add, add_comm (ins ![some 0, some 0, some 1] _)]
  simp only [ins_smul, ← smul_add]
  rw [ins_t_add_ins_t _ _ (Or.inl ⟨rfl, rfl⟩), ins_t_add_ins_t _ _ (Or.inr ⟨rfl, rfl⟩)]
  have hφ := tanExp_pentTuple hu
  have hc : Commute (tupleDer (l • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)))
      (tupleDer (pentTuple u)) := by
    rw [tupleDer_smul]
    exact (commute_tupleDer_infBraid_sum
      (tupleDer_sum_eq_zero_of_tanExp_eq_pentagonSolution hF hφ)).smul_left l
  rw [← hφ, mul_assoc, (commute_tanExp_of_commute hc).eq.symm, ← mul_assoc,
    tanExp_neg_mul_tanExp, one_mul]

/-- A tangential derivation in two variables with the coefficients of `y` and `x` in its two
members equal to those of another agrees with it up to degree one. -/
theorem sub_mem_tupleDegGE_two_of_coeff {u v : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hv : v ∈ tder K 2) (h0 : coeff [1] (u 0) = coeff [1] (v 0))
    (h1 : coeff [0] (u 1) = coeff [0] (v 1)) : u - v ∈ tupleDegGE K 2 2 := by
  have hd : ∀ a ∈ tder K 2, ∀ k : Fin 2, coeff [] (a k) = 0 ∧ coeff [k] (a k) = 0 :=
    fun a ha k => ⟨mem_degreeGE_one_iff.mp
      (mem_tupleDegGE_iff.mp (tder_le_tupleDegGE_one 2 ha) k), (mem_tder_iff.mp ha k).2⟩
  refine mem_tupleDegGE_iff.mpr fun k => mem_degreeGE_iff_coeff.mpr fun w hw => ?_
  rw [Pi.sub_apply, map_sub, sub_eq_zero]
  match w, hw with
  | [], _ => rw [(hd u hu k).1, (hd v hv k).1]
  | [i], _ =>
    fin_cases k <;> fin_cases i
    · exact (hd u hu 0).2.trans (hd v hv 0).2.symm
    · exact h0
    · exact h1
    · exact (hd u hu 1).2.trans (hd v hv 1).2.symm
  | _ :: _ :: _, hw => simp at hw

/-- For a tangential derivation `u` and a scalar `l`, a tangential derivation `w` with
`exp w = exp u exp(l t)` has the terms of degree one of `u + l t`. -/
theorem coeff_of_tanExp_eq_mul_smul_t [CharZero K] {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (l : K) :
    ∃ w ∈ tder K 2, tanExp w = tanExp u * tanExp (l • ![gen 1, gen 0]) ∧
      coeff [1] (w 0) = coeff [1] (u 0) + l ∧ coeff [0] (w 1) = coeff [0] (u 1) + l := by
  have hle := tder_le_tupleDegGE_one (K := K) 2
  have ha := hle hu
  have hb := hle (smul_t_mem_tder (K := K) l)
  refine ⟨bch u (l • ![gen 1, gen 0]), bch_mem_tder hu (smul_t_mem_tder l), tanExp_bch ha hb,
    ?_, ?_⟩
  · rw [coeff_singleton_bch ha hb]
    simp [coeff_gen]
  · rw [coeff_singleton_bch ha hb]
    simp [coeff_gen]

/-- Proposition 7.2 of the source: two solutions of the generalized Kashiwara–Vergne problem give
the same solution of the pentagon equation exactly when they differ by a factor `exp(λ t)` on the
right, `t = (y, x)`. -/
theorem pentagonSolution_eq_iff [CharZero K] {u v : tder K 2} (hu : IsSolution u)
    (hv : IsSolution v) :
    pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = pentagonSolution (v : Fin 2 → Ass K (Fin 2)) ↔
      ∃ l : K, tanExp (v : Fin 2 → Ass K (Fin 2)) =
        tanExp (u : Fin 2 → Ass K (Fin 2)) * tanExp (l • ![gen 1, gen 0]) := by
  refine ⟨fun h => ?_, fun ⟨l, hl⟩ =>
    (pentagonSolution_eq_of_mul_tanExp_smul_t u.2 hu.1 v.2 l hl).symm⟩
  obtain ⟨w, hw, hwu, hw0, hw1⟩ := coeff_of_tanExp_eq_mul_smul_t u.2
    (coeff [0] ((v : Fin 2 → Ass K (Fin 2)) 1) - coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1))
  have e : (v : Fin 2 → Ass K (Fin 2)) = w := by
    refine eq_of_pentagonSolution_eq v.2 hw (sub_mem_tupleDegGE_two_of_coeff v.2 hw ?_ ?_)
      (h.symm.trans (pentagonSolution_eq_of_mul_tanExp_smul_t u.2 hu.1 hw _ hwu).symm)
    · rw [hw0]
      linear_combination IsSolution.coeff_sub_coeff hv - IsSolution.coeff_sub_coeff hu
    · rw [hw1]
      ring
  exact ⟨_, by rw [e]; exact hwu⟩

/-- Propositions 7.3 and 7.4 of the source: for every solution `F` of the generalized
Kashiwara–Vergne problem the term of degree two of `log Φ_F` has `π = 1 / 8`, where
`π (α [y, z], β [z, x], γ [x, y]) = α + β + γ`. -/
theorem pi_eq_of_tanExp_eq_pentagonSolution [CharZero K] {u : tder K 2} (hu : IsSolution u)
    {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution (u : Fin 2 → Ass K (Fin 2))) :
    coeff [1, 2] (φ 0) + coeff [2, 0] (φ 1) + coeff [0, 1] (φ 2) = 1 / 8 := by
  obtain ⟨w, hw, hwu, hw0, hw1⟩ := coeff_of_tanExp_eq_mul_smul_t u.2
    (-coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1))
  have h1 : w - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 := by
    refine sub_mem_tupleDegGE_two_of_coeff hw (Submodule.smul_mem _ _ rTuple_mem_tder) ?_ ?_
    · rw [hw0, ← sub_eq_add_neg, IsSolution.coeff_sub_coeff hu]
      simp [rTuple, coeff_gen]
    · rw [hw1, add_neg_cancel]
      simp [rTuple]
  rw [← piTwo_apply, ← piTwo_homTuple_two]
  exact piTwo_of_tanExp_eq_pentagonSolution hw h1 hφ
    (hφu.trans (pentagonSolution_eq_of_mul_tanExp_smul_t u.2 hu.1 hw _ hwu).symm)

/-- Theorem 7.1 of the source for `s = 1`: an element `Ψ = exp ψ` of `KV_3`, without terms of
degree one, that satisfies the pentagon equation and has `π = 1 / 8` is `Φ_F` for exactly one
`F = exp u` with `u = r / 2 + ⋯`, and this `F` solves the generalized Kashiwara–Vergne
problem. -/
theorem existsUnique_pentagonSolution_eq [CharZero K] {ψ : Fin 3 → Ass K (Fin 3)}
    (hψ : ψ ∈ tder K 3) (h2 : ∀ i j, coeff [j] (ψ i) = 0)
    (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0) (hj : jac ψ = 0)
    (hπ : coeff [1, 2] (ψ 0) + coeff [2, 0] (ψ 1) + coeff [0, 1] (ψ 2) = 1 / 8)
    (hpent : tanExp (ins ![some 0, some 0, some 1, some 2] ψ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] ψ) =
        tanExp (ins ![some 0, some 1, some 2, none] ψ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] ψ) *
          tanExp (ins ![none, some 0, some 1, some 2] ψ)) :
    (∃! u : tder K 2, coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) = 1 / 2 ∧
        coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 ∧
        pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = tanExp ψ) ∧
      ∀ u : tder K 2, coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) = 1 / 2 →
        coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 →
        pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = tanExp ψ → IsSolution u := by
  have h2' : ψ ∈ tupleDegGE K 3 2 := by
    refine mem_tupleDegGE_iff.mpr fun k => mem_degreeGE_iff_coeff.mpr fun w hw => ?_
    match w, hw with
    | [], _ =>
      exact mem_degreeGE_one_iff.mp
        (mem_tupleDegGE_iff.mp (tder_le_tupleDegGE_one 3 hψ) k)
    | [i], _ => exact h2 k i
    | _ :: _ :: _, hw => simp at hw
  have hr : (2 : K)⁻¹ • rTuple K ∈ tder K 2 := Submodule.smul_mem _ _ rTuple_mem_tder
  have hdeg : ∀ u ∈ tder K 2, coeff [1] (u 0) = 1 / 2 → coeff [0] (u 1) = 0 →
      u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 := fun u hu a b =>
    sub_mem_tupleDegGE_two_of_coeff hu hr (by simpa [rTuple, coeff_gen] using a)
      (by simpa [rTuple] using b)
  obtain ⟨u, hu, h1, he⟩ := exists_pentagonSolution_eq hψ h2' hsp
    (by rw [piTwo_homTuple_two, piTwo_apply]; exact hπ) hpent
  have hc : ∀ (k i : Fin 2), coeff [i] (u k) = coeff [i] (((2 : K)⁻¹ • rTuple K) k) := fun k i =>
    sub_eq_zero.mp (by
      rw [← map_sub]
      exact mem_degreeGE_iff_coeff.mp (mem_tupleDegGE_iff.mp h1 k) [i] (by simp))
  refine ⟨⟨⟨u, hu⟩, ⟨?_, ?_, he⟩, fun v ⟨a, b, hv⟩ => Subtype.ext ?_⟩, fun v a b hv => ?_⟩
  · simpa [rTuple, coeff_gen] using hc 0 1
  · simpa [rTuple] using hc 1 0
  · refine eq_of_pentagonSolution_eq v.2 hu ?_ (hv.trans he.symm)
    have h := Submodule.sub_mem _ (hdeg _ v.2 a b) h1
    rwa [sub_sub_sub_cancel_right] at h
  · have hF := tanExp_apply_add_eq_ch v.2 (hdeg _ v.2 a b)
      (by rw [hv]; exact tanExp_apply_of_tupleDer_eq_zero _ hsp)
    exact ⟨hF, exists_isDufloFunction hψ hv hj hF⟩

end KV.SolutionSanity
