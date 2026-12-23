import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quasipolynomials

A quasipolynomial is a finite sum of terms `exp (μ u) * p u` with `μ` complex and `p` a polynomial.
They form the monoid algebra of `ℂ` with polynomial coefficients, which embeds in the functions,
with derivations that multiply the exponents by an additive function and the polynomial parts by a
multiple of the derivative.

## Main results

* `Complex.QuasiPolynomial.eval_injective`: the embedding into functions.
* `Complex.QuasiPolynomial.exists_eval_eq`: a differentiable function with a finite-dimensional
  span of translates is a quasipolynomial.
* `Complex.QuasiPolynomial.exists_addMonoidHom_sub_eq`: additive functions killing one number.
-/

noncomputable section

open Polynomial

namespace Complex

/-- The algebra of quasipolynomials: polynomial coefficients indexed by complex exponents. -/
abbrev QuasiPolynomial : Type :=
  AddMonoidAlgebra (Polynomial ℂ) ℂ

namespace QuasiPolynomial

open AddMonoidAlgebra

/-- The characters `μ ↦ exp (μ u)`, as a function of `u`. -/
def expHom : Multiplicative ℂ →* (ℂ → ℂ) where
  toFun μ u := exp (μ.toAdd * u)
  map_one' := by funext u; simp
  map_mul' μ ν := by funext u; simp [add_mul, exp_add]

/-- The function of a quasipolynomial. -/
def eval : QuasiPolynomial →ₐ[ℂ] (ℂ → ℂ) :=
  liftNCAlgHom (Polynomial.aeval (id : ℂ → ℂ)) expHom fun _ _ ↦ Commute.all _ _

@[simp]
theorem eval_single (μ : ℂ) (p : Polynomial ℂ) (u : ℂ) :
    eval (single μ p) u = p.eval u * exp (μ * u) := by
  have h : Polynomial.aeval (id : ℂ → ℂ) p u = p.eval u := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add]
    | monomial n a => simp
  simp [eval, liftNCAlgHom, liftNCRingHom, expHom, h]

/-- The linear map multiplying each exponential term by the value of an additive function and
adding a multiple of the derivative of its polynomial part. -/
def derivationLinearMap (l : ℂ →+ ℂ) (ε : ℂ) : QuasiPolynomial →ₗ[ℂ] QuasiPolynomial :=
  (coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    (Finsupp.lsum ℂ fun μ ↦ Finsupp.lsingle μ ∘ₗ
      (l μ • LinearMap.id + ε • (derivative (R := ℂ)))) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap

theorem derivationLinearMap_single (l : ℂ →+ ℂ) (ε μ : ℂ) (p : Polynomial ℂ) :
    derivationLinearMap l ε (single μ p) = single μ (l μ • p + ε • derivative p) := by
  simp [derivationLinearMap]

/-- The derivation of quasipolynomials given by an additive function and a scalar. -/
def derivationOf (l : ℂ →+ ℂ) (ε : ℂ) : Derivation ℂ QuasiPolynomial QuasiPolynomial :=
  Derivation.mk' (derivationLinearMap l ε) fun a b ↦ by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' =>
      simp only [add_mul, map_add, smul_eq_mul, mul_add] at ha ha' ⊢
      rw [ha, ha']
      ring
    | single μ p =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' =>
        simp only [mul_add, map_add, smul_eq_mul, add_mul] at hb hb' ⊢
        rw [hb, hb']
        ring
      | single ν q =>
        simp only [single_mul_single, derivationLinearMap_single, smul_eq_mul, map_add,
          derivative_mul, add_comm ν μ, ← single_add]
        congr 1
        simp only [Polynomial.smul_eq_C_mul, map_add]
        ring

@[simp]
theorem derivationOf_single (l : ℂ →+ ℂ) (ε μ : ℂ) (p : Polynomial ℂ) :
    derivationOf l ε (single μ p) = single μ (l μ • p + ε • derivative p) :=
  derivationLinearMap_single l ε μ p

theorem coeff_derivationOf (l : ℂ →+ ℂ) (ε μ : ℂ) (a : QuasiPolynomial) :
    (derivationOf l ε a).coeff μ = l μ • a.coeff μ + ε • derivative (a.coeff μ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb, smul_add]; abel
  | single ν p =>
    rw [derivationOf_single, coeff_single, coeff_single]
    by_cases h : ν = μ
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The derivative of the function of a quasipolynomial. -/
theorem hasDerivAt_eval (a : QuasiPolynomial) (u : ℂ) :
    HasDerivAt (eval a) (eval (derivationOf (AddMonoidHom.id ℂ) 1 a) u) u := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa [map_add] using ha.add hb
  | single μ p =>
    have h1 := (p.hasDerivAt u).mul (((hasDerivAt_id u).const_mul μ).cexp)
    have h2 : eval (single μ p) = fun v ↦ p.eval v * exp (μ * id v) := by
      funext v; simp
    rw [h2]
    refine h1.congr_deriv ?_
    simp [Polynomial.eval_smul]
    ring

theorem deriv_eval (a : QuasiPolynomial) :
    deriv (eval a) = eval (derivationOf (AddMonoidHom.id ℂ) 1 a) :=
  funext fun u ↦ (hasDerivAt_eval a u).deriv

theorem differentiable_eval (a : QuasiPolynomial) : Differentiable ℂ (eval a) :=
  fun u ↦ (hasDerivAt_eval a u).differentiableAt

/-- A polynomial with `c p + p' = 0` for a nonzero scalar `c` is zero. -/
theorem eq_zero_of_smul_add_derivative_eq_zero {c : ℂ} (hc : c ≠ 0) {p : Polynomial ℂ}
    (h : c • p + derivative p = 0) : p = 0 := by
  by_contra hp
  have h1 := congrArg (fun q ↦ q.coeff p.natDegree) h
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h1
  simp [hc, hp] at h1

/-- The function of a quasipolynomial determines it. -/
theorem eval_injective : Function.Injective eval := by
  classical
  let w : Polynomial ℂ → ℕ := fun p ↦ if p = 0 then 0 else p.natDegree + 1
  let size : QuasiPolynomial → ℕ := fun a ↦ ∑ μ ∈ a.coeff.support, w (a.coeff μ)
  suffices h : ∀ n, ∀ a : QuasiPolynomial, size a ≤ n → eval a = 0 → a = 0 from
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ h _ a le_rfl ha
  intro n
  induction n with
  | zero =>
    intro a hn _
    refine coeff_inj.mp (Finsupp.ext fun μ ↦ by_contra fun hμ ↦ ?_)
    have h1 := Finset.single_le_sum (f := fun μ ↦ w (a.coeff μ)) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hμ)
    have h2 : w (a.coeff μ) = (a.coeff μ).natDegree + 1 := if_neg hμ
    simp only [size] at hn
    omega
  | succ n ih =>
    intro a hn ha
    by_contra h0
    obtain ⟨ν, hν⟩ : a.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h ↦ h0 (coeff_inj.mp h)
    have hν0 : a.coeff ν ≠ 0 := Finsupp.mem_support_iff.mp hν
    set b := derivationOf (AddMonoidHom.id ℂ) 1 a - ν • a with hb
    have hcoeff : ∀ μ, b.coeff μ = (μ - ν) • a.coeff μ + derivative (a.coeff μ) := fun μ ↦ by
      simp only [hb, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul,
        Pi.smul_apply, coeff_derivationOf, AddMonoidHom.id_apply, one_smul, sub_smul]
      abel
    have hwle : ∀ (c : ℂ) (p : Polynomial ℂ), w (c • p + derivative p) ≤ w p := fun c p ↦ by
      by_cases hp : p = 0
      · simp [w, hp]
      · have : (c • p + derivative p).natDegree ≤ p.natDegree :=
          (natDegree_add_le _ _).trans (max_le (natDegree_smul_le _ _)
            ((natDegree_derivative_le p).trans (Nat.sub_le _ _)))
        simp only [w, if_neg hp]
        split_ifs <;> omega
    have hwlt : w (derivative (a.coeff ν)) < w (a.coeff ν) := by
      simp only [w, if_neg hν0]
      split_ifs with h
      · omega
      · have := natDegree_derivative_lt (fun h' ↦ h (derivative_of_natDegree_zero h'))
        omega
    have hsub : b.coeff.support ⊆ a.coeff.support := fun μ hμ ↦ by
      rw [Finsupp.mem_support_iff] at hμ ⊢
      intro h
      exact hμ (by rw [hcoeff, h]; simp)
    have hsize : size b < size a := by
      calc size b ≤ ∑ μ ∈ a.coeff.support, w (b.coeff μ) :=
            Finset.sum_le_sum_of_subset hsub
        _ < size a := Finset.sum_lt_sum (fun μ _ ↦ by rw [hcoeff]; exact hwle _ _)
            ⟨ν, hν, by rw [hcoeff, sub_self, zero_smul, zero_add]; exact hwlt⟩
    have hb0 : b = 0 := ih b (by omega) (by
      rw [hb, map_sub, map_smul, ← deriv_eval, ha, smul_zero, sub_zero]
      funext u; simp)
    have hzero : ∀ μ, (μ - ν) • a.coeff μ + derivative (a.coeff μ) = 0 := fun μ ↦ by
      rw [← hcoeff, hb0]; rfl
    have hsingle : a = single ν (a.coeff ν) := coeff_inj.mp (Finsupp.ext fun μ ↦ by
      by_cases hμ : μ = ν
      · simp [hμ, coeff_single]
      · rw [coeff_single, Finsupp.single_eq_of_ne hμ]
        exact eq_zero_of_smul_add_derivative_eq_zero (sub_ne_zero.mpr hμ) (hzero μ))
    have hν' := hzero ν
    rw [sub_self, zero_smul, zero_add] at hν'
    rw [eq_C_of_derivative_eq_zero hν'] at hsingle hν0
    have h1 := congrFun ha 0
    rw [hsingle] at h1
    simp at h1
    exact hν0 (by rw [h1, map_zero])

/-- The translate of a quasipolynomial. -/
def shift (y : ℂ) : QuasiPolynomial →ₐ[ℂ] QuasiPolynomial :=
  liftNCAlgHom (singleZeroAlgHom.comp (Polynomial.aeval (X + Polynomial.C y : Polynomial ℂ)))
    { toFun := fun μ ↦ single μ.toAdd (Polynomial.C (exp (μ.toAdd * y)))
      map_one' := by simp [one_def]
      map_mul' := fun μ ν ↦ by simp [single_mul_single, add_mul, exp_add] }
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem shift_single (y μ : ℂ) (p : Polynomial ℂ) :
    shift y (single μ p) = single μ (exp (μ * y) • p.comp (X + Polynomial.C y)) := by
  simp [shift, liftNCAlgHom, liftNCRingHom, single_mul_single, Polynomial.smul_eq_C_mul, comp,
    aeval_def, mul_comm]

theorem eval_shift (y : ℂ) (a : QuasiPolynomial) (u : ℂ) :
    eval (shift y a) u = eval a (u + y) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single μ p => simp [Polynomial.eval_smul, mul_add, exp_add]; ring

theorem derivationOf_shift (l : ℂ →+ ℂ) (ε y : ℂ) (a : QuasiPolynomial) :
    derivationOf l ε (shift y a) = shift y (derivationOf l ε a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single μ p =>
    simp only [shift_single, derivationOf_single, map_smul, derivative_comp, add_comp,
      derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    congr 1
    simp only [Polynomial.smul_eq_C_mul, mul_comp, C_comp]
    ring

/-- The reflection of a quasipolynomial. -/
def reflect : QuasiPolynomial →ₐ[ℂ] QuasiPolynomial :=
  liftNCAlgHom (singleZeroAlgHom.comp (Polynomial.aeval (-X : Polynomial ℂ)))
    { toFun := fun μ ↦ single (-μ.toAdd) 1
      map_one' := by simp [one_def]
      map_mul' := fun μ ν ↦ by simp [single_mul_single, add_comm] }
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem reflect_single (μ : ℂ) (p : Polynomial ℂ) :
    reflect (single μ p) = single (-μ) (p.comp (-X)) := by
  simp [reflect, liftNCAlgHom, liftNCRingHom, single_mul_single, comp, aeval_def]

theorem eval_reflect (a : QuasiPolynomial) (u : ℂ) : eval (reflect a) u = eval a (-u) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single μ p => simp [Polynomial.eval_comp]

theorem derivationOf_reflect (l : ℂ →+ ℂ) (ε : ℂ) (a : QuasiPolynomial) :
    derivationOf l ε (reflect a) = -reflect (derivationOf l ε a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]; abel
  | single μ p =>
    simp only [reflect_single, derivationOf_single, map_neg, derivative_comp, derivative_X,
      add_comp, ← single_neg]
    congr 1
    simp only [Polynomial.smul_eq_C_mul, mul_comp, C_comp, map_neg]
    ring

/-- Every polynomial is `c q + q'` for some polynomial `q`. -/
theorem exists_smul_add_derivative_eq (c : ℂ) (p : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, c • q + derivative q = p := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, zero_add]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨p' + q', derivative_add⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
      rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add_one,
        div_mul_cancel₀ a (Nat.cast_add_one_ne_zero n)]
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h : derivative p = 0
    · exact ⟨c⁻¹ • p, by rw [smul_inv_smul₀ hc, derivative_smul, h, smul_zero, add_zero]⟩
    obtain ⟨q, hq⟩ := ih _ (by
      rw [← hn]
      exact ((natDegree_smul_le (-c⁻¹) (derivative p)).trans_lt
        (natDegree_derivative_lt fun h' ↦ h (derivative_of_natDegree_zero h')))) _ rfl
    refine ⟨c⁻¹ • p + q, ?_⟩
    rw [smul_add, smul_inv_smul₀ hc, derivative_add, derivative_smul, add_add_add_comm, hq,
      neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- A solution of `h' - μ h = eval a` is a quasipolynomial. -/
theorem exists_eval_eq_of_deriv {h : ℂ → ℂ} (hd : Differentiable ℂ h) {μ : ℂ}
    (a : QuasiPolynomial) (ha : ∀ u, deriv h u - μ * h u = eval a u) :
    ∃ b : QuasiPolynomial, eval b = h := by
  obtain ⟨b, hb⟩ : ∃ b, derivationOf (AddMonoidHom.id ℂ) 1 b - μ • b = a := by
    clear ha
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' =>
      obtain ⟨b, rfl⟩ := ha
      obtain ⟨b', rfl⟩ := ha'
      exact ⟨b + b', by simp [smul_add]; abel⟩
    | single ν p =>
      obtain ⟨q, rfl⟩ := exists_smul_add_derivative_eq (ν - μ) p
      refine ⟨single ν q, ?_⟩
      rw [derivationOf_single, smul_single, sub_eq_add_neg, ← single_neg, ← single_add]
      simp [sub_smul]
      abel_nf
  have hconst : ∀ u, exp (-(μ * u)) * (h u - eval b u) = h 0 - eval b 0 := fun u ↦ by
    have hderiv : ∀ v, HasDerivAt (fun v ↦ exp (-(μ * v)) * (h v - eval b v)) 0 v := fun v ↦ by
      have h1 := ((hasDerivAt_id v).const_mul μ).neg.cexp
      have h2 := (hd v).hasDerivAt.sub (hasDerivAt_eval b v)
      refine (h1.mul h2).congr_deriv ?_
      have h3 := ha v
      rw [← hb, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
      simp only [id_eq, Pi.sub_apply]
      linear_combination exp (-(μ * v)) * h3
    simpa using is_const_of_deriv_eq_zero (fun v ↦ (hderiv v).differentiableAt)
      (fun v ↦ (hderiv v).deriv) u 0
  refine ⟨b + single μ (Polynomial.C (h 0 - eval b 0)), funext fun u ↦ ?_⟩
  rw [map_add, Pi.add_apply, eval_single, eval_C, ← hconst u]
  have : exp (-(μ * u)) * exp (μ * u) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination (h u - eval b u) * this

/-- A differentiable function whose translates span a finite-dimensional space is a
quasipolynomial. -/
theorem exists_eval_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun b u ↦ f (u + b)))] :
    ∃ a : QuasiPolynomial, eval a = f := by
  set W := Submodule.span ℂ (Set.range fun b u ↦ f (u + b)) with hW
  have hWd : ∀ h ∈ W, Differentiable ℂ h ∧ deriv h ∈ W := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have hdiff : Differentiable ℂ fun u ↦ f (u + b) := hf.comp (differentiable_id.add_const b)
      refine ⟨hdiff, ?_⟩
      refine W.closed_of_finiteDimensional.mem_of_tendsto
        (f := fun t : ℂ ↦ t⁻¹ • ((fun u ↦ f (u + (b + t))) - fun u ↦ f (u + b)))
        (b := nhdsWithin 0 {0}ᶜ) ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · refine tendsto_pi_nhds.mpr fun u ↦ ?_
        have := (hdiff u).hasDerivAt.tendsto_slope_zero
        simpa [add_assoc, add_comm b] using this
      · exact W.smul_mem _ (W.sub_mem (Submodule.subset_span ⟨b + t, rfl⟩)
          (Submodule.subset_span ⟨b, rfl⟩))
    | zero =>
      refine ⟨differentiable_const 0, ?_⟩
      rw [show deriv (0 : ℂ → ℂ) = 0 from funext fun u ↦ deriv_const u 0]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      rw [show deriv (x + y) = deriv x + deriv y from
        funext fun u ↦ deriv_add (hx.1 u) (hy.1 u)]
      exact W.add_mem hx.2 hy.2
    | smul c x _ hx =>
      refine ⟨hx.1.const_smul c, ?_⟩
      rw [show deriv (c • x) = c • deriv x from funext fun u ↦ by
        simp [deriv_const_smul c (hx.1 u)]]
      exact W.smul_mem c hx.2
  let D : Module.End ℂ W :=
    { toFun := fun h ↦ ⟨deriv h.1, (hWd h.1 h.2).2⟩
      map_add' := fun h k ↦ Subtype.ext (funext fun u ↦
        deriv_add ((hWd h.1 h.2).1 u) ((hWd k.1 k.2).1 u))
      map_smul' := fun c h ↦ Subtype.ext (funext fun u ↦
        deriv_const_smul c ((hWd h.1 h.2).1 u)) }
  obtain ⟨P, hP0, hP⟩ : ∃ P : Polynomial ℂ, P ≠ 0 ∧ aeval D P = 0 :=
    ⟨minpoly ℂ D, minpoly.ne_zero (Algebra.IsIntegral.isIntegral D), minpoly.aeval ℂ D⟩
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C] at hP
  have key : ∀ (s : Multiset ℂ) (h : W),
      aeval D (s.map fun μ ↦ X - Polynomial.C μ).prod h = 0 → ∃ a, eval a = h.1 := by
    intro s
    induction s using Multiset.induction with
    | empty => exact fun h hh ↦ ⟨0, by simpa using (congrArg Subtype.val hh).symm⟩
    | cons μ s ih =>
      intro h hh
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply] at hh
      obtain ⟨a, ha⟩ := ih _ hh
      refine exists_eval_eq_of_deriv (hWd h.1 h.2).1 (μ := μ) a fun u ↦ ?_
      rw [ha]
      simp [D]
  have hfW : f ∈ W := Submodule.subset_span ⟨0, by simp⟩
  refine key P.roots ⟨f, hfW⟩ ?_
  have hPf := LinearMap.congr_fun hP ⟨f, hfW⟩
  rw [Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.zero_apply, smul_eq_zero] at hPf
  exact hPf.resolve_left (leadingCoeff_ne_zero.mpr hP0)

/-- An additive function killing a number and congruent to the identity modulo its rational
multiples. -/
theorem exists_addMonoidHom_sub_eq (κ : ℂ) :
    ∃ l : ℂ →+ ℂ, l κ = 0 ∧ ∀ μ, ∃ q : ℚ, μ - l μ = q * κ := by
  obtain ⟨S, hS⟩ := exists_isCompl (Submodule.span ℚ {κ})
  refine ⟨(S.subtype ∘ₗ Submodule.projectionOnto S _ hS.symm).toAddMonoidHom, ?_, fun μ ↦ ?_⟩
  · simp [Submodule.projectionOnto_apply_right hS.symm ⟨κ, Submodule.mem_span_singleton_self κ⟩]
  · have h := Submodule.projection_add_projection_eq_self hS μ
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (Submodule.projection_apply_mem hS μ)
    exact ⟨q, by
      rw [← Rat.smul_def, hq, sub_eq_iff_eq_add]
      exact h.symm⟩

end QuasiPolynomial

end Complex
