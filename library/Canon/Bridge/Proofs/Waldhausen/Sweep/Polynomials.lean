import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polynomials of degree at most five on space

These form a finite dimensional family of smooth functions which contains the cubic polynomials
of any two linear coordinates and has all values and differentials at three distinct points.

## Main results

* `WaldhausenSphere.Sweep.exists_polyMap_eq_cubic`
* `WaldhausenSphere.Sweep.exists_polyMap_jets`
-/

open Set Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The coordinate functions and the constant one. -/
def factor : Option (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ
  | none => fun _ => 1
  | some i => fun x => x i

/-- The coefficients of the polynomials of degree at most five. -/
abbrev Coeff := (Fin 5 → Option (Fin 3)) → ℝ

/-- The polynomial with given coefficients. -/
def polyMap : Coeff →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) → ℝ :=
  Fintype.linearCombination ℝ fun α x => ∏ j, factor (α j) x

/-- The value of a polynomial. -/
theorem polyMap_apply (p : Coeff) (x : EuclideanSpace ℝ (Fin 3)) :
    polyMap p x = ∑ α, p α * ∏ j, factor (α j) x := by
  simp [polyMap, Fintype.linearCombination_apply, Finset.sum_apply]

/-- Polynomials are smooth jointly in the coefficients and the point. -/
theorem contDiff_polyMap :
    ContDiff ℝ ∞ fun z : Coeff × EuclideanSpace ℝ (Fin 3) => polyMap z.1 z.2 := by
  simp only [polyMap_apply]
  refine ContDiff.sum fun α _ => ((contDiff_apply ℝ ℝ α).comp contDiff_fst).mul
    (contDiff_prod fun j _ => ?_)
  cases α j with
  | none => exact contDiff_const
  | some i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

/-- A product of five affine functions is such a polynomial. -/
theorem exists_polyMap_eq_prod (c : Fin 5 → ℝ) (ℓ : Fin 5 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ∃ p, polyMap p = fun x => ∏ j, (c j + ℓ j x) := by
  let coef : Fin 5 → Option (Fin 3) → ℝ := fun j o =>
    o.elim (c j) fun i => ℓ j (EuclideanSpace.basisFun (Fin 3) ℝ i)
  refine ⟨fun α => ∏ j, coef j (α j), funext fun x => ?_⟩
  have h : ∀ j, c j + ℓ j x = ∑ o, coef j o * factor o x := fun j => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp [coef, factor, Fintype.sum_option, mul_comm]
  simp only [h, polyMap_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← Finset.prod_mul_distrib]

/-- A product of three affine functions is such a polynomial. -/
theorem exists_polyMap_eq_three (c : Fin 3 → ℝ) (ℓ : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ∃ p, polyMap p = fun x => (c 0 + ℓ 0 x) * (c 1 + ℓ 1 x) * (c 2 + ℓ 2 x) := by
  obtain ⟨p, hp⟩ := exists_polyMap_eq_prod ![c 0, c 1, c 2, 1, 1] ![ℓ 0, ℓ 1, ℓ 2, 0, 0]
  refine ⟨p, hp.trans (funext fun x => ?_)⟩
  simp [Fin.prod_univ_five]

/-- A cubic polynomial in two linear coordinates is such a polynomial. -/
theorem exists_polyMap_eq_cubic (ψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ)
    (q : Canon.BirthJet.Cubic (ℝ × ℝ)) : ∃ p, polyMap p = fun x => q.eval (ψ x) := by
  set R := LinearMap.range polyMap
  have h3 : ∀ a b d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (fun x => a x * b x * d x) ∈ R :=
    fun a b d => by
      obtain ⟨p, hp⟩ := exists_polyMap_eq_three 0 ![a, b, d]
      exact ⟨p, hp.trans (by simp)⟩
  have h2 : ∀ a b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (fun x => a x * b x) ∈ R := fun a b => by
    obtain ⟨p, hp⟩ := exists_polyMap_eq_three ![0, 0, 1] ![a, b, 0]
    exact ⟨p, hp.trans (by simp)⟩
  have h1 : ∀ a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (fun x => a x) ∈ R := fun a => by
    obtain ⟨p, hp⟩ := exists_polyMap_eq_three ![0, 1, 1] ![a, 0, 0]
    exact ⟨p, hp.trans (by simp)⟩
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ψ
  let v := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ψ
  have hbil : ∀ (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (y : ℝ × ℝ), B y y =
      B (1, 0) (1, 0) * (y.1 * y.1) + (B (1, 0) (0, 1) + B (0, 1) (1, 0)) * (y.1 * y.2) +
        B (0, 1) (0, 1) * (y.2 * y.2) := fun B y => by
    conv_lhs => rw [show y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have e : (fun x => q.eval (ψ x)) = (fun x => q.1.comp ψ x) +
      (q.2.1 (1, 0) (1, 0) • (fun x => u x * u x) +
        (q.2.1 (1, 0) (0, 1) + q.2.1 (0, 1) (1, 0)) • (fun x => u x * v x) +
          q.2.1 (0, 1) (0, 1) • (fun x => v x * v x)) +
      ∑ i, (q.2.2 i (1, 0) (1, 0) •
          (fun x => ((finBasis ℝ (ℝ × ℝ)).coord i).toContinuousLinearMap.comp ψ x * u x * u x) +
        (q.2.2 i (1, 0) (0, 1) + q.2.2 i (0, 1) (1, 0)) •
          (fun x => ((finBasis ℝ (ℝ × ℝ)).coord i).toContinuousLinearMap.comp ψ x * u x * v x) +
        q.2.2 i (0, 1) (0, 1) •
          (fun x => ((finBasis ℝ (ℝ × ℝ)).coord i).toContinuousLinearMap.comp
            ψ x * v x * v x)) := by
    funext x
    have hu : ∀ x, u x = (ψ x).1 := fun _ => rfl
    have hv : ∀ x, v x = (ψ x).2 := fun _ => rfl
    rw [Canon.BirthJet.Cubic.eval, hbil q.2.1]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hu, hv,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hbil]; ring
  show (fun x => q.eval (ψ x)) ∈ R
  rw [e]
  exact add_mem (add_mem (h1 _) (add_mem (add_mem (R.smul_mem _ (h2 _ _)) (R.smul_mem _ (h2 _ _)))
    (R.smul_mem _ (h2 _ _)))) (sum_mem fun i _ => add_mem (add_mem (R.smul_mem _ (h3 _ _ _))
      (R.smul_mem _ (h3 _ _ _))) (R.smul_mem _ (h3 _ _ _)))

/-- The squares of two separating affine functions times an affine one: a given value and
differential at one point, none at two others. -/
theorem exists_polyMap_single {a b c : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ b) (hac : a ≠ c)
    (k : ℝ) (ξ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ∃ p, (polyMap p a = k ∧ HasFDerivAt (polyMap p) ξ a) ∧
      (polyMap p b = 0 ∧ HasFDerivAt (polyMap p) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) b) ∧
      (polyMap p c = 0 ∧ HasFDerivAt (polyMap p) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) c) := by
  -- an affine function with values one at `a` and zero at `b`
  have hsep : ∀ {b}, a ≠ b → ∃ (r : ℝ) (s : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      r + s a = 1 ∧ r + s b = 0 := fun {b} h => by
    have hne : (inner ℝ (a - b) (a - b) : ℝ) ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h)
    refine ⟨-(inner ℝ (a - b) b) / inner ℝ (a - b) (a - b),
      (inner ℝ (a - b) (a - b) : ℝ)⁻¹ • innerSL ℝ (a - b), ?_, ?_⟩
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp
      rw [inner_sub_right]
      ring
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp
      ring
  obtain ⟨r, s, hsa, hsb⟩ := hsep hab
  obtain ⟨r', s', hsa', hsc⟩ := hsep hac
  set μ := ξ - (2 * k) • (s + s')
  obtain ⟨p, hp⟩ := exists_polyMap_eq_prod ![r, r, r', r', k - μ a] ![s, s, s', s', μ]
  have hp' : polyMap p =
      fun x => (r + s x) ^ 2 * ((r' + s' x) ^ 2 * ((k - μ a) + μ x)) :=
    hp.trans (funext fun x => by simp [Fin.prod_univ_five]; ring)
  have hd : ∀ x, HasFDerivAt (polyMap p)
      ((r + s x) ^ 2 • ((r' + s' x) ^ 2 • μ +
        ((k - μ a) + μ x) • ((2 * (r' + s' x)) • s')) +
      ((r' + s' x) ^ 2 * ((k - μ a) + μ x)) • ((2 * (r + s x)) • s)) x := fun x => by
    rw [hp']
    have h1 := (s.hasFDerivAt (x := x)).const_add r
    have h2 := (s'.hasFDerivAt (x := x)).const_add r'
    have h3 := (μ.hasFDerivAt (x := x)).const_add (k - μ a)
    refine ((h1.pow 2).mul ((h2.pow 2).mul h3)).congr_fderiv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Pi.mul_apply]
  refine ⟨p, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [hp', hsa, hsa']
  · convert hd a using 1
    simp [hsa, hsa', μ]
    module
  · simp [hp', hsb]
  · convert hd b using 1
    simp [hsb]
  · simp [hp', hsc]
  · convert hd c using 1
    simp [hsc]

/-- At three distinct points such polynomials have all values and differentials. -/
theorem exists_polyMap_jets {a : Fin 3 → EuclideanSpace ℝ (Fin 3)} (ha : Function.Injective a)
    (k : Fin 3 → ℝ) (ξ : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ∃ p, ∀ i, polyMap p (a i) = k i ∧ HasFDerivAt (polyMap p) (ξ i) (a i) := by
  obtain ⟨p, ⟨p0, p0'⟩, ⟨p1, p1'⟩, p2, p2'⟩ := exists_polyMap_single
    (ha.ne (show (0 : Fin 3) ≠ 1 by decide)) (ha.ne (show (0 : Fin 3) ≠ 2 by decide)) (k 0) (ξ 0)
  obtain ⟨q, ⟨q1, q1'⟩, ⟨q0, q0'⟩, q2, q2'⟩ := exists_polyMap_single
    (ha.ne (show (1 : Fin 3) ≠ 0 by decide)) (ha.ne (show (1 : Fin 3) ≠ 2 by decide)) (k 1) (ξ 1)
  obtain ⟨r, ⟨r2, r2'⟩, ⟨r0, r0'⟩, r1, r1'⟩ := exists_polyMap_single
    (ha.ne (show (2 : Fin 3) ≠ 0 by decide)) (ha.ne (show (2 : Fin 3) ≠ 1 by decide)) (k 2) (ξ 2)
  refine ⟨p + q + r, fun i => ?_⟩
  rw [map_add, map_add]
  fin_cases i
  · exact ⟨by simp [p0, q0, r0], by simpa using (p0'.add q0').add r0'⟩
  · exact ⟨by simp [p1, q1, r1], by simpa using (p1'.add q1').add r1'⟩
  · exact ⟨by simp [p2, q2, r2], by simpa using (p2'.add q2').add r2'⟩

end WaldhausenSphere.Sweep
