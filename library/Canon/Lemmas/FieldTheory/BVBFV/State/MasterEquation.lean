/-
The modified quantum master equation for the perturbative state of abelian BF theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.State.DerivativeIdentity

/-!
# The perturbative state solves the modified quantum master equation

The exponential of `i / ħ` times the quadratic effective action is sent by `ħ²Δ + Ω` to its
product with a quadratic functional.  Both summands of this functional are multiples of the
contraction of two effective actions over the residual fields, and they cancel.

## Main results

* `BVBFV.quantumOperator_actionExponential`
* `BVBFV.solvesMasterEquation_perturbativeState`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The product of two functionals without constant term at two entries. -/
theorem mul_pair_of_nil {W : GradedSpace} {R : Type*} [CommRing R] {f g : List W.Point → R}
    (hf : f [] = 0) (hg : g [] = 0) (x y : W.Point) :
    mul f g [x, y] =
      f [x] * g [y] + koszulSign R (W.degree x.1) (W.degree y.1) * (f [y] * g [x]) := by
  simp [mul_cons, insertion, twist, hf, hg, GradedSpace.listDegree, mul_assoc]

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- The contraction needs degrees which add up to one. -/
theorem residualContraction_eq_zero_of_add_ne (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 1) :
    residualContraction G b (-(stateFields P).degree y.1) x y = 0 :=
  effectiveAction_pair_eq_zero G _ _ (by
    show -1 - -(stateFields P).degree y.1 + (stateFields P).degree x.1 ≠ 0
    omega)

/-- The contraction in the opposite degree of the second field is symmetric for all degrees. -/
theorem residualContraction_comm (hb : IsOddSymplectic b) (x y : (stateFields P).Point) :
    residualContraction G b (-(stateFields P).degree y.1) x y =
      residualContraction G b (-(stateFields P).degree x.1) y x := by
  by_cases h : (stateFields P).degree x.1 + (stateFields P).degree y.1 = 1
  · exact residualContraction_symm G hb (by omega) x y
  · rw [residualContraction_eq_zero_of_add_ne G x y h,
      residualContraction_eq_zero_of_add_ne G y x (by omega)]

/-- The boundary derivative of the effective action at two entries of any degrees. -/
theorem derivation_effectiveAction_two (hb : IsResidualPairing P b)
    (x y : (stateFields P).Point) :
    derivation (boundaryDerivative P) (effectiveAction G) [x, y] =
      (-1) ^ n * residualContraction G b (-(stateFields P).degree y.1) x y := by
  by_cases h : (stateFields P).degree x.1 + (stateFields P).degree y.1 = 1
  · exact derivation_effectiveAction_pair G hb x y h
  · rw [residualContraction_eq_zero_of_add_ne G x y h, mul_zero, derivation_pair,
      List.sum_eq_zero, zero_add, List.sum_eq_zero, mul_zero]
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      refine effectiveAction_pair_eq_zero G _ _ ?_
      have e := (boundaryDerivative P).degree_of_mem_apply hz
      change (stateFields P).degree z.1 = (stateFields P).degree _ + -1 at e
      omega
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      refine effectiveAction_pair_eq_zero G _ _ ?_
      have e := (boundaryDerivative P).degree_of_mem_apply hz
      change (stateFields P).degree z.1 = (stateFields P).degree _ + -1 at e
      omega

/-- The boundary derivative of the complex action at two entries. -/
theorem derivation_complexAction_two (hb : IsResidualPairing P b)
    (x y : (stateFields P).Point) :
    derivation (boundaryDerivative P) (complexAction G) [x, y] =
      (((-1) ^ n * residualContraction G b (-(stateFields P).degree y.1) x y : ℝ) : ℂ) := by
  rw [← derivation_effectiveAction_two G hb x y, derivation_pair, derivation_pair,
    Complex.ofReal_add, Complex.ofReal_mul]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · exact (map_list_sum Complex.ofRealHom _).trans (congrArg List.sum (List.map_map ..)) |>.symm
  · simp [koszulSign]
  · exact (map_list_sum Complex.ofRealHom _).trans (congrArg List.sum (List.map_map ..)) |>.symm

/-- The coordinates and their conjugate vectors give the contraction. -/
theorem sum_effectiveAction_mul (hb : IsOddSymplectic b) {g : ℤ} {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (ResidualFields P g)) (x y : (stateFields P).Point) :
    ∑ i, effectiveAction G [leftPoint (boundaryFields P) (dualVector b g (e.coord i)), x] *
        effectiveAction G [leftPoint (boundaryFields P) (e i), y] =
      residualContraction G b g x y := by
  refine Eq.trans ?_ (congrArg (actionForm G (-1 - g) x)
    (hb.sum_coord_smul_dualVector e (actionForm G g y)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Only one degree of residual fields is contracted with a given field. -/
theorem sum_residualContraction (hb : IsOddSymplectic b) (x y : (stateFields P).Point) :
    ∑ g ∈ hb.2.1.toFinset, residualContraction G b g x y =
      residualContraction G b (-(stateFields P).degree y.1) x y := by
  refine Finset.sum_eq_single _ (fun g _ hg => residualContraction_eq_zero_of_degree G hb x y
    (by omega)) fun hs => residualContraction_eq_zero_of_form G hb _ x y fun v => ?_
  have : Subsingleton (ResidualFields P (-(stateFields P).degree y.1)) :=
    not_nontrivial_iff_subsingleton.1 fun h => hs (hb.2.1.mem_toFinset.2 h)
  rw [Subsingleton.elim v 0, map_zero]

/-- The two derivatives of an exponential, along conjugate residual fields, at two entries. -/
theorem mul_twist_insertion_pair (c : ℂ) {g : ℤ} (v : ResidualFields P g)
    (w : ResidualFields P (-1 - g)) (x y : (stateFields P).Point) :
    mul (twist g (insertion (leftPoint (boundaryFields P) w) (c • complexAction G)))
        (insertion (leftPoint (boundaryFields P) v) (c • complexAction G)) [x, y] =
      c * c * (((effectiveAction G [leftPoint (boundaryFields P) w, x] *
          effectiveAction G [leftPoint (boundaryFields P) v, y] +
        effectiveAction G [leftPoint (boundaryFields P) w, y] *
          effectiveAction G [leftPoint (boundaryFields P) v, x] : ℝ)) : ℂ) := by
  have key : ∀ x y : (stateFields P).Point,
      effectiveAction G [leftPoint (boundaryFields P) w, x] *
          effectiveAction G [leftPoint (boundaryFields P) v, y] = 0 ∨
        ((stateFields P).degree x.1 = 1 + g ∧ (stateFields P).degree y.1 = -g) := by
    intro x y
    by_cases hx : -1 - g + (stateFields P).degree x.1 = 0
    · by_cases hy : g + (stateFields P).degree y.1 = 0
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (mul_eq_zero_of_right _ (effectiveAction_pair_eq_zero G (leftPoint (boundaryFields P) v) y hy))
    · exact Or.inl (mul_eq_zero_of_left (effectiveAction_pair_eq_zero G (leftPoint (boundaryFields P) w) x hx) _)
  have h₁ : koszulSign ℂ g ((stateFields P).degree x.1) *
      ((effectiveAction G [leftPoint (boundaryFields P) w, x] *
        effectiveAction G [leftPoint (boundaryFields P) v, y] : ℝ) : ℂ) =
      ((effectiveAction G [leftPoint (boundaryFields P) w, x] *
        effectiveAction G [leftPoint (boundaryFields P) v, y] : ℝ) : ℂ) := by
    rcases key x y with h | ⟨hx, _⟩
    · rw [h, Complex.ofReal_zero, mul_zero]
    · rw [hx, koszulSign_of_even_mul (by rw [add_comm]; exact Int.even_mul_succ_self g), one_mul]
  have h₂ : koszulSign ℂ ((stateFields P).degree x.1) ((stateFields P).degree y.1) *
      (koszulSign ℂ g ((stateFields P).degree y.1) *
        ((effectiveAction G [leftPoint (boundaryFields P) w, y] *
          effectiveAction G [leftPoint (boundaryFields P) v, x] : ℝ) : ℂ)) =
      ((effectiveAction G [leftPoint (boundaryFields P) w, y] *
        effectiveAction G [leftPoint (boundaryFields P) v, x] : ℝ) : ℂ) := by
    rcases key y x with h | ⟨hy, hx⟩
    · rw [h, Complex.ofReal_zero, mul_zero, mul_zero]
    · rw [hx, hy, koszulSign_of_even_mul (a := -g) (by
          rw [neg_mul, add_comm]; exact (Int.even_mul_succ_self g).neg),
        koszulSign_of_even_mul (by rw [add_comm]; exact Int.even_mul_succ_self g),
        one_mul, one_mul]
  have h0 : ∀ {h : ℤ} (u : ResidualFields P h),
      insertion (leftPoint (boundaryFields P) u) (c • complexAction G) [] = 0 := fun u =>
    mul_eq_zero_of_right c ((congrArg _ (effectiveAction_of_length G (l := [leftPoint
      (boundaryFields P) u]) (by simp))).trans Complex.ofReal_zero)
  rw [mul_pair_of_nil (show twist g (insertion (leftPoint (boundaryFields P) w)
      (c • complexAction G)) [] = 0 from mul_eq_zero_of_right _ (h0 w)) (h0 v), Complex.ofReal_add, mul_add]
  simp only [twist, insertion, complexAction, Pi.smul_apply, smul_eq_mul, GradedSpace.listDegree,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Complex.ofReal_mul] at h₁ h₂
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination c * c * h₁ + c * c * h₂

/-- **`(ħ²Δ + Ω) exp (i S / ħ) = 0`** for the effective action. -/
theorem quantumOperator_actionExponential (hb : IsResidualPairing P b) {ħ : ℝ} (hħ : ħ ≠ 0) :
    quantumOperator b ħ (actionExponential G ħ) = 0 := by
  classical
  have ho := hb.isOddSymplectic P
  have := finiteDimensional_residualFields P
  set c : ℂ := Complex.I / (ħ : ℂ) with hc
  set f : List (stateFields P).Point → ℂ := c • complexAction G with hf_def
  rw [actionExponential_eq, ← hc, ← hf_def]
  have hf : ∀ a, twist a f = f := fun a => by
    funext l
    have h := congrFun (twist_complexAction G a) l
    simp only [twist] at h
    simp only [twist, hf_def, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, h]
  have hlen : ∀ {h : ℤ} (u : ResidualFields P h) l, l.length ≠ 1 →
      insertion (leftPoint (boundaryFields P) u) f l = 0 := fun u l hl => by
    simp [insertion, hf_def, complexAction,
      effectiveAction_of_length G (l := leftPoint (boundaryFields P) u :: l) (by simpa using hl)]
  have h11 : ∀ {g h : ℤ} (v : ResidualFields P g) (w : ResidualFields P h),
      insertion (leftPoint (boundaryFields P) v)
        (insertion (leftPoint (boundaryFields P) w) f) = 0 := fun v w => by
    funext l
    rcases l with _ | ⟨z, l⟩
    · simp [insertion, hf_def, complexAction, effectiveAction_residual_residual]
    · exact hlen w _ (by simp)
  have hE : ∀ x, insertion x (exp f) = mul (insertion x f) (exp f) := fun x =>
    funext (exp_cons hf x)
  have hterm : ∀ g (v : ResidualFields P g) (w : ResidualFields P (-1 - g)),
      insertion (leftPoint (boundaryFields P) v)
          (insertion (leftPoint (boundaryFields P) w) (exp f)) =
        mul (mul (twist g (insertion (leftPoint (boundaryFields P) w) f))
          (insertion (leftPoint (boundaryFields P) v) f)) (exp f) := by
    intro g v w
    rw [hE, show insertion (leftPoint (boundaryFields P) v)
        (mul (insertion (leftPoint (boundaryFields P) w) f) (exp f)) = _ from
      funext fun l => mul_cons _ _ _ l]
    funext l
    rw [h11, zero_mul', Pi.zero_apply, zero_add, hE, mul_assoc']
    rfl
  let R : (List (stateFields P).Point → ℂ) →ₗ[ℂ] (List (stateFields P).Point → ℂ) :=
    { toFun := fun X => mul X (exp f)
      map_add' := fun X Y => add_mul' X Y _
      map_smul' := fun a X => smul_mul' a X _ }
  set U : List (stateFields P).Point → ℂ := algebraMap ℝ ℂ 2⁻¹ • ∑ g ∈ ho.2.1.toFinset,
    ∑ i : Basis.ofVectorSpaceIndex ℝ (ResidualFields P g),
      mul (twist g (insertion (leftPoint (boundaryFields P)
          (dualVector b g ((Basis.ofVectorSpace ℝ (ResidualFields P g)).coord i))) f))
        (insertion (leftPoint (boundaryFields P)
          (Basis.ofVectorSpace ℝ (ResidualFields P g) i)) f) with hU
  have hlap : laplacian b (exp f) = R U := by
    rw [laplacian_eq_sum ho subset_rfl, hU, map_smul, map_sum]
    simp only [finsum_eq_sum_of_fintype, map_sum, hterm]
    rfl
  rw [quantumOperator, abelianBoundaryOperator_eq P ħ (exp_mem (Submodule.smul_mem _ c
      (complexAction_mem G))), hlap, derivation_exp _ hf,
    show mul (derivation (boundaryDerivative P) f) (exp f) =
      R (derivation (boundaryDerivative P) f) from rfl,
    ← algebraMap_smul ℂ (ħ ^ 2) (R U), ← map_smul, ← map_smul, ← map_add]
  suffices h : algebraMap ℝ ℂ (ħ ^ 2) • U +
      (Complex.I * ħ * (-1) ^ (n + 1)) • derivation (boundaryDerivative P) f = 0 by
    rw [h, map_zero]
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU, Finset.sum_apply, Pi.zero_apply]
  by_cases hl : l.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    rw [hf_def, derivation_smul, Pi.smul_apply, smul_eq_mul, derivation_complexAction_two G hb]
    simp only [mul_twist_insertion_pair, ← Finset.mul_sum, ← Complex.ofReal_sum,
      Finset.sum_add_distrib, sum_effectiveAction_mul G ho]
    rw [sum_residualContraction G ho, sum_residualContraction G ho,
      residualContraction_comm G ho y x]
    have hcħ : c * ħ = Complex.I := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hħ)
    have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
    simp only [Complex.coe_algebraMap]
    push_cast
    linear_combination
      (residualContraction G b (-(stateFields P).degree y.1) x y : ℂ) * (c * ħ * hcħ) -
      (residualContraction G b (-(stateFields P).degree y.1) x y : ℂ) * Complex.I * ħ * c * hs
  · rw [Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun i _ =>
        mul_eq_zero_of_length (i := 1) (j := 1) (f := twist g (insertion (leftPoint (boundaryFields P)
          (dualVector b g ((Basis.ofVectorSpace ℝ (ResidualFields P g)).coord i))) f))
          (fun k hk => mul_eq_zero_of_right _ (hlen _ k hk)) (hlen _) l hl,
      derivation_eq_zero_of_length _ (k := 2) (fun k hk => ?_) l hl, mul_zero, mul_zero, mul_zero,
      add_zero]
    simp [hf_def, complexAction, effectiveAction_of_length G (l := k) hk]

/-- **The perturbative state solves the modified quantum master equation.** -/
theorem solvesMasterEquation_perturbativeState (hb : IsResidualPairing P b) {ħ : ℝ} (hħ : ħ ≠ 0)
    (T : GradedBasis (ResidualFields P) → ℂ) :
    SolvesMasterEquation b ħ (perturbativeState G ħ T) := by
  intro e
  show quantumOperator b ħ (T e • actionExponential G ħ) = 0
  have h := quantumOperator_actionExponential G hb hħ
  rw [quantumOperator_smul (hb.isOddSymplectic P), h, smul_zero]

end BVBFV
