import Canon.Lemmas.Checks.KZCoefficients.Formula
import Canon.Topology.Knot.Kontsevich.AssociatorFormula

/-!
# The terms of the associator in the notation of multi-indices

The words, the multiple zeta values and the regularisation that appear in the coefficients of the
Knizhnik–Zamolodchikov associator are the notions of the library for pairs of multi-indices.
-/

open MulOpposite NoncommPowerSeries Polynomial

noncomputable section

namespace Checks.KZCoefficients

/-- A product of blocks is the word of the two multi-indices. -/
theorem blockProd_eq_multiIndexWord {l : ℕ} (p q : Fin l → ℕ) :
    blockProd p q = multiIndexWord p q :=
  rfl

/-- The multiple zeta value of two positive multi-indices. -/
theorem multipleZeta_eq_etaRev {l : ℕ} {p q : Fin l → ℕ} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    multipleZeta (List.ofFn fun i => List.replicate (q i - 1) 1 ++ [p i + 1]).reverse.flatten =
      MultipleZeta.etaRev p q := by
  rw [MultipleZeta.etaRev, MultipleZeta.eta, if_neg]
  · refine congrArg (fun L => multipleZeta (List.flatten L))
      (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp [Fin.rev, Nat.sub_sub, Nat.add_comm 1]
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    exacts [hq _ h, hp _ h]

/-- The variable as the letter `A`, behind the coefficients. -/
def atRight : (FreeAlgebra ℂ (Fin 2))[X] →ₗ[ℂ] FreeAlgebra ℂ (Fin 2) :=
  lsum fun q => LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0 ^ q)

/-- The variable as the letter `B`, in front of the coefficients. -/
def atLeft : (FreeAlgebra ℂ (Fin 2))[X] →ₗ[ℂ] FreeAlgebra ℂ (Fin 2) :=
  lsum fun p => LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1 ^ p)

/-- The variable as the letter `A`, in a monomial. -/
@[simp]
theorem atRight_monomial (n : ℕ) (a : FreeAlgebra ℂ (Fin 2)) :
    atRight (monomial n a) = a * FreeAlgebra.ι ℂ 0 ^ n := by
  simp [atRight, sum_monomial_index]

/-- The variable as the letter `B`, in a monomial. -/
@[simp]
theorem atLeft_monomial (n : ℕ) (a : FreeAlgebra ℂ (Fin 2)) :
    atLeft (monomial n a) = FreeAlgebra.ι ℂ 1 ^ n * a := by
  simp [atLeft, sum_monomial_index]

/-- Coefficients on the left go through. -/
theorem atRight_C_mul (a : FreeAlgebra ℂ (Fin 2)) (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    atRight (C a * z) = a * atRight z := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial n b => simp [C_mul_monomial, mul_assoc]

/-- A further variable is a further letter `A` on the right. -/
theorem atRight_X_mul (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    atRight (X * z) = atRight z * FreeAlgebra.ι ℂ 0 := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, add_mul]
  | monomial n b => simp [X_mul_monomial, mul_assoc, pow_succ]

/-- Coefficients on the right go through. -/
theorem atLeft_mul_C (a : FreeAlgebra ℂ (Fin 2)) (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    atLeft (z * C a) = atLeft z * a := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial n b => simp [monomial_mul_C, mul_assoc]

/-- A further variable is a further letter `B` on the left. -/
theorem atLeft_mul_X (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    atLeft (z * X) = FreeAlgebra.ι ℂ 1 * atLeft z := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, mul_add]
  | monomial n b => simp [monomial_mul_X, mul_assoc, pow_succ']

/-- The left action is the substitution of `A` minus a variable, which then stands on the right. -/
theorem leftAction_atRight (x : FreeAlgebra ℂ (Fin 2)) (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    leftAction x (atRight z) =
      atRight (FreeAlgebra.lift ℂ ![C (FreeAlgebra.ι ℂ 0) - X, C (FreeAlgebra.ι ℂ 1)] x * z) := by
  induction x using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def, map_smul]
  | grade1 i =>
    fin_cases i
    · simp [leftAction, sub_mul, atRight_C_mul, atRight_X_mul]
    · simp [leftAction, atRight_C_mul]
  | mul x y hx hy =>
    rw [map_mul leftAction, Module.End.mul_apply, hy, hx, map_mul (FreeAlgebra.lift ℂ _), mul_assoc]
  | add x y hx hy =>
    rw [map_add leftAction, LinearMap.add_apply, hy, hx, map_add (FreeAlgebra.lift ℂ _), add_mul,
      map_add]

/-- The right action is the substitution of `B` minus a variable, which then stands on the left. -/
theorem rightAction_atLeft (x : FreeAlgebra ℂ (Fin 2)) (z : (FreeAlgebra ℂ (Fin 2))[X]) :
    unop (rightAction x) (atLeft z) =
      atLeft (z * FreeAlgebra.lift ℂ ![C (FreeAlgebra.ι ℂ 0), C (FreeAlgebra.ι ℂ 1) - X] x) := by
  induction x using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, unop_op,
      Module.algebraMap_end_apply, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
  | grade1 i =>
    fin_cases i
    · simp [rightAction, atLeft_mul_C]
    · simp [rightAction, mul_sub, atLeft_mul_C, atLeft_mul_X]
  | mul x y hx hy =>
    rw [map_mul rightAction, unop_mul, Module.End.mul_apply, hx, hy, map_mul (FreeAlgebra.lift ℂ _),
      mul_assoc]
  | add x y hx hy =>
    rw [map_add rightAction, unop_add, LinearMap.add_apply, hy, hx, map_add (FreeAlgebra.lift ℂ _),
      mul_add, map_add]

/-- The values at the two letters, one after the other. -/
theorem sandwich_monomial (n : ℕ) (a : (FreeAlgebra ℂ (Fin 2))[X]) :
    sandwich (monomial n a) = atLeft a * FreeAlgebra.ι ℂ 0 ^ n := by
  simp [sandwich, atLeft, sum_monomial_index]

/-- The substitutions of the two letters, one after the other. -/
theorem regularise_eq_sandwich (x : FreeAlgebra ℂ (Fin 2)) :
    regularise x = sandwich (FreeAlgebra.lift ℂ ![C (C (FreeAlgebra.ι ℂ 0)) - X,
      C (C (FreeAlgebra.ι ℂ 1) - X)] x) := by
  let G := FreeAlgebra.lift ℂ ![C (FreeAlgebra.ι ℂ (0 : Fin 2)) - X, C (FreeAlgebra.ι ℂ 1)]
  let H := FreeAlgebra.lift ℂ ![C (FreeAlgebra.ι ℂ (0 : Fin 2)), C (FreeAlgebra.ι ℂ 1) - X]
  have h₁ (w : (FreeAlgebra ℂ (Fin 2))[X]) : sandwich (mapAlgHom H w) = atLeft (H (atRight w)) := by
    induction w using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add (mapAlgHom H), map_add sandwich, hp, hq, map_add atRight, map_add H,
        map_add atLeft]
    | monomial n b =>
      have h : H (FreeAlgebra.ι ℂ 0) = C (FreeAlgebra.ι ℂ 0) := by simp [H]
      rw [atRight_monomial, map_mul H, map_pow H, h, ← map_pow C, atLeft_mul_C, ← sandwich_monomial]
      exact congrArg sandwich (map_monomial _)
  have h₂ : FreeAlgebra.lift ℂ ![C (C (FreeAlgebra.ι ℂ (0 : Fin 2))) - X,
      C (C (FreeAlgebra.ι ℂ 1) - X)] = (mapAlgHom H).comp G := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [G, H]
  have h₃ : leftAction x 1 = atRight (G x) := by
    have h := leftAction_atRight x (monomial 0 1)
    rwa [atRight_monomial, pow_zero, mul_one, monomial_zero_one, mul_one] at h
  have h₄ (y : FreeAlgebra ℂ (Fin 2)) : unop (rightAction y) 1 = atLeft (H y) := by
    have h := rightAction_atLeft y (monomial 0 1)
    rwa [atLeft_monomial, pow_zero, mul_one, monomial_zero_one, one_mul] at h
  rw [h₂, AlgHom.comp_apply, h₁, ← h₃, ← h₄]
  rfl

/-- **The composition of the two actions is the regularisation**, in each degree. -/
theorem coeff_regularization (Γ : PowerSeries (FreeAlgebra ℂ (Fin 2))) (n : ℕ) :
    PowerSeries.coeff n (regularization Γ) = regularise (PowerSeries.coeff n Γ) := by
  rw [regularise_eq_sandwich]
  simp only [regularization, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

end Checks.KZCoefficients
