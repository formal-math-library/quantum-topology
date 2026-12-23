/-
The master equation for the exponential of a quadratic functional.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ActionQuadratic
import Canon.Lemmas.FieldTheory.BVBFV.State.MasterEquation

/-!
# Quadratic functionals and the master equation

For an even quadratic functional `f` the exponential is killed by `ħ²Δ + Ω` as soon as, on every
two entries, the bracket of `f` with itself over the residual fields cancels its derivative along
the boundary operator.

## Main definitions and results

* `BVBFV.pairBracket`: the bracket in one degree, in any basis (`BVBFV.pairBracket_eq_sum`).
* `BVBFV.quantumOperator_exp_eq_zero_of_pair`: the criterion.
* `BVBFV.master_pair_complexAction`: it holds for the effective action.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- An even functional joins only entries of one parity. -/
theorem eq_zero_or_koszulSign_eq {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : ∀ a, twist a f = f) (x y : W.Point) :
    f [x, y] = 0 ∨ ∀ c, koszulSign ℂ c (W.degree x.1) = koszulSign ℂ c (W.degree y.1) := by
  refine or_iff_not_imp_left.2 fun h c => ?_
  have e := congrFun (hf c) [x, y]
  simp only [twist, GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, koszulSign_add_right] at e
  have h1 := mul_right_cancel₀ h (e.trans (one_mul _).symm)
  linear_combination koszulSign ℂ c (W.degree y.1) * h1 -
    koszulSign ℂ c (W.degree x.1) * koszulSign_mul_self (R := ℂ) c (W.degree y.1)

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {B : GradedSpace.{0}} {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- The bracket of `f` with itself through the residual fields of degree `g`, at two entries. -/
def pairBracket (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) (g : ℤ)
    (x y : ((GradedSpace.ofDegrees V).prod B).Point) : ℂ :=
  ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
    (f [leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)), x] *
        f [leftPoint B (Basis.ofVectorSpace ℝ (V g) i), y] +
      f [leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)), y] *
        f [leftPoint B (Basis.ofVectorSpace ℝ (V g) i), x])

/-- A sum of a bilinear function over a basis and its dual vectors does not depend on the
basis. -/
theorem IsOddSymplectic.sum_bilinear_eq (hb : IsOddSymplectic b) {g : ℤ} {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : Basis ι ℝ (V g)) (e' : Basis κ ℝ (V g))
    (F : V (-1 - g) →ₗ[ℝ] V g →ₗ[ℝ] ℂ) :
    ∑ i, F (dualVector b g (e.coord i)) (e i) = ∑ j, F (dualVector b g (e'.coord j)) (e' j) := by
  have h : ∀ i, F (dualVector b g (e.coord i)) (e i) =
      ∑ j, F ((e'.coord j (e i)) • dualVector b g (e.coord i)) (e' j) := fun i => by
    conv_lhs => rw [← e'.sum_repr (e i), map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearMap.sum_apply, ← map_sum, hb.sum_coord_smul_dualVector e (e'.coord j)]

/-- The values of a functional against residual vectors, as a linear map. -/
def leftValue {f : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) ℂ) (g : ℤ)
    (x : ((GradedSpace.ofDegrees V).prod B).Point) : V g →ₗ[ℝ] ℂ where
  toFun v := f [leftPoint B v, x]
  map_add' v v' := hf.1 [] [x] (Sum.inl ⟨g⟩) v v'
  map_smul' c v := hf.2.1 [] [x] (Sum.inl ⟨g⟩) c v

/-- **The bracket in any basis.** -/
theorem pairBracket_eq_sum (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) ℂ) {g : ℤ} {ι : Type*}
    [Fintype ι] (e : Basis ι ℝ (V g)) (x y : ((GradedSpace.ofDegrees V).prod B).Point) :
    pairBracket b f g x y =
      ∑ i, (f [leftPoint B (dualVector b g (e.coord i)), x] * f [leftPoint B (e i), y] +
        f [leftPoint B (dualVector b g (e.coord i)), y] * f [leftPoint B (e i), x]) := by
  have := hb.1 g
  rw [pairBracket, finsum_eq_sum_of_fintype]
  exact hb.sum_bilinear_eq (Basis.ofVectorSpace ℝ (V g)) e
    ((LinearMap.mul ℝ ℂ).compl₁₂ (leftValue hf (-1 - g) x) (leftValue hf g y) +
      (LinearMap.mul ℝ ℂ).compl₁₂ (leftValue hf (-1 - g) y) (leftValue hf g x))

/-- Degrees without residual fields contribute nothing. -/
theorem pairBracket_eq_zero (f : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) {g : ℤ}
    (hg : ¬ Nontrivial (V g)) (x y : ((GradedSpace.ofDegrees V).prod B).Point) :
    pairBracket b f g x y = 0 := by
  have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 hg
  have : IsEmpty (Basis.ofVectorSpaceIndex ℝ (V g)) :=
    ⟨fun i => (Basis.ofVectorSpace ℝ (V g)).ne_zero i (Subsingleton.elim _ _)⟩
  exact finsum_of_isEmpty _

/-- The two derivatives of the exponential of a quadratic functional along two entries of
opposite parities, at two entries. -/
theorem mul_twist_insertion_eq {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : IsQuadratic W ℂ f) {g : ℤ} {p r : W.Point} (hp : W.degree p.1 = -1 - g)
    (hr : W.degree r.1 = g) (x y : W.Point) :
    mul (twist g (insertion p f)) (insertion r f) [x, y] =
      f [p, x] * f [r, y] + f [p, y] * f [r, x] := by
  have hg0 : koszulSign ℂ g (-1 - g) = 1 :=
    koszulSign_of_even_mul (by
      rw [show g * (-1 - g) = -(g * (g + 1)) by ring]; exact (Int.even_mul_succ_self g).neg)
  have h₁ : ∀ x y : W.Point, koszulSign ℂ g (W.degree x.1) * (f [p, x] * f [r, y]) =
      f [p, x] * f [r, y] := fun x y => by
    rcases eq_zero_or_koszulSign_eq hf.2.1 p x with h | h
    · simp [h]
    · rw [← h g, hp, hg0, one_mul]
  have h₂ : koszulSign ℂ (W.degree x.1) (W.degree y.1) * (f [p, y] * f [r, x]) =
      f [p, y] * f [r, x] := by
    rcases eq_zero_or_koszulSign_eq hf.2.1 r x with hv | hv
    · simp [hv]
    rcases eq_zero_or_koszulSign_eq hf.2.1 p y with hw | hw
    · simp [hw]
    rw [← hw (W.degree x.1), koszulSign_comm, ← hv (W.degree p.1), hp, hr, koszulSign_comm, hg0,
      one_mul]
  rw [mul_pair_of_nil (show twist g (insertion p f) [] = 0 from
    mul_eq_zero_of_right _ (hf.2.2 [_] (by simp))) (hf.2.2 [_] (by simp))]
  simp only [twist, insertion, GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  linear_combination h₁ x y + koszulSign ℂ (W.degree x.1) (W.degree y.1) * h₁ y x + h₂

/-- **The master equation for an exponential**: the exponential of an even quadratic functional
is killed by `ħ²Δ + Ω` when on two entries the bracket cancels the derivative. -/
theorem quantumOperator_exp_eq_zero_of_pair (hb : IsOddSymplectic b) {ħ : ℝ}
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsQuadratic ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ f)
    (h : ∀ x y, (ħ : ℂ) ^ 2 / 2 * ∑ g ∈ hb.2.1.toFinset, pairBracket b f g x y +
      Complex.I * ħ * (-1) ^ (n + 1) * derivation (boundaryDerivative P) f [x, y] = 0) :
    quantumOperator b ħ (exp f) = 0 := by
  classical
  have := hb.1
  have hlen : ∀ {g : ℤ} (u : V g) l, l.length ≠ 1 →
      insertion (leftPoint (boundaryFields P) u) f l = 0 :=
    fun u l hl => hf.2.2 _ (by simpa using hl)
  have h11 : ∀ {g : ℤ} (v : V g) (w : V (-1 - g)),
      insertion (leftPoint (boundaryFields P) v)
        (insertion (leftPoint (boundaryFields P) w) f) = 0 := fun {g} v w => by
    funext l
    rcases l with _ | ⟨z, l⟩
    · rcases eq_zero_or_koszulSign_eq hf.2.1 (leftPoint (boundaryFields P) w)
        (leftPoint (boundaryFields P) v) with h | h
      · exact h
      · exfalso
        have h1 : koszulSign ℂ 1 (-1 - g) = koszulSign ℂ 1 g := h 1
        rw [sub_eq_add_neg, koszulSign_add_right] at h1
        have h2 : koszulSign ℂ 1 (-g) = koszulSign ℂ 1 g := by simp [koszulSign]
        rw [h2, show koszulSign ℂ 1 (-1) = (-1 : ℂ) by simp [koszulSign]] at h1
        exact one_ne_zero (α := ℂ) (by
          linear_combination (-(koszulSign ℂ 1 g) / 2) * h1 -
            koszulSign_mul_self (R := ℂ) 1 g)
    · exact hf.2.2 _ (by simp)
  have hE : ∀ x, insertion x (exp f) = mul (insertion x f) (exp f) := fun x =>
    funext (exp_cons hf.2.1 x)
  have hterm : ∀ g (v : V g) (w : V (-1 - g)),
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
  let R : (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) →ₗ[ℂ]
      (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :=
    { toFun := fun X => mul X (exp f)
      map_add' := fun X Y => add_mul' X Y _
      map_smul' := fun a X => smul_mul' a X _ }
  set U : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
    algebraMap ℝ ℂ 2⁻¹ • ∑ g ∈ hb.2.1.toFinset,
      ∑ i : Basis.ofVectorSpaceIndex ℝ (V g),
        mul (twist g (insertion (leftPoint (boundaryFields P)
            (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) f))
          (insertion (leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i)) f) with hU
  have hlap : laplacian b (exp f) = R U := by
    rw [laplacian_eq_sum hb subset_rfl, hU, map_smul, map_sum]
    simp only [finsum_eq_sum_of_fintype, map_sum, hterm]
    rfl
  rw [quantumOperator, abelianBoundaryOperator_eq P ħ (exp_mem hf.1), hlap,
    derivation_exp _ hf.2.1,
    show mul (derivation (boundaryDerivative P) f) (exp f) =
      R (derivation (boundaryDerivative P) f) from rfl,
    ← algebraMap_smul ℂ (ħ ^ 2) (R U), ← map_smul, ← map_smul, ← map_add]
  suffices e : algebraMap ℝ ℂ (ħ ^ 2) • U +
      (Complex.I * ħ * (-1) ^ (n + 1)) • derivation (boundaryDerivative P) f = 0 by
    rw [e, map_zero]
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU, Finset.sum_apply, Pi.zero_apply]
  by_cases hl : l.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    have hxy := h x y
    simp only [pairBracket, finsum_eq_sum_of_fintype] at hxy
    have hm : ∀ g (v : V g) (w : V (-1 - g)),
        mul (twist g (insertion (leftPoint (boundaryFields P) w) f))
            (insertion (leftPoint (boundaryFields P) v) f) [x, y] = _ := fun g v w =>
      mul_twist_insertion_eq hf (p := leftPoint (boundaryFields P) w)
        (r := leftPoint (boundaryFields P) v) rfl rfl x y
    simp only [hm, Complex.coe_algebraMap]
    push_cast
    linear_combination hxy
  · rw [Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun i _ =>
        mul_eq_zero_of_length (f := twist g (insertion (leftPoint (boundaryFields P)
          (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) f))
          (fun k hk => mul_eq_zero_of_right _ (hlen _ k hk)) (hlen _) l hl,
      derivation_eq_zero_of_length _ (k := 2) (fun k hk => hf.2.2 k hk) l hl, mul_zero, mul_zero,
      mul_zero, add_zero]

variable (G : GaugeFixing P)
  {bP : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- The bracket of a multiple of the effective action is its contraction. -/
theorem pairBracket_smul_complexAction (hb : IsOddSymplectic bP) (c : ℂ) (g : ℤ)
    (x y : (stateFields P).Point) :
    pairBracket bP (c • complexAction G) g x y =
      c * c * ((residualContraction G bP g x y + residualContraction G bP g y x : ℝ) : ℂ) := by
  have := hb.1 g
  rw [pairBracket_eq_sum hb (isQuadratic_complexAction G c).1 (finBasis ℝ (ResidualFields P g)),
    ← sum_effectiveAction_mul G hb (finBasis ℝ (ResidualFields P g)) x y,
    ← sum_effectiveAction_mul G hb (finBasis ℝ (ResidualFields P g)) y x]
  push_cast
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, complexAction]
  ring

/-- **The effective action satisfies the criterion.** -/
theorem master_pair_complexAction (hb : IsResidualPairing P bP) {ħ : ℝ} (hħ : ħ ≠ 0)
    {s : Finset ℤ} (hs : (hb.isOddSymplectic P).2.1.toFinset ⊆ s)
    (x y : (stateFields P).Point) :
    (ħ : ℂ) ^ 2 / 2 *
        ∑ g ∈ s, pairBracket bP ((Complex.I / (ħ : ℂ)) • complexAction G) g x y +
      Complex.I * ħ * (-1) ^ (n + 1) *
        derivation (boundaryDerivative P) ((Complex.I / (ħ : ℂ)) • complexAction G) [x, y] = 0 := by
  have ho := hb.isOddSymplectic P
  rw [← Finset.sum_subset hs fun g _ hg => pairBracket_eq_zero _
    (fun h => hg (ho.2.1.mem_toFinset.2 h)) x y]
  simp only [pairBracket_smul_complexAction G ho, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Finset.sum_add_distrib]
  rw [sum_residualContraction G ho, sum_residualContraction G ho, residualContraction_comm G ho y x,
    derivation_smul, Pi.smul_apply, smul_eq_mul, derivation_complexAction_two G hb]
  have hcħ : Complex.I / (ħ : ℂ) * ħ = Complex.I :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hħ)
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n, rfl⟩
  push_cast
  linear_combination
    (residualContraction G bP (-(stateFields P).degree y.1) x y : ℂ) *
        (Complex.I / (ħ : ℂ) * ħ * hcħ) -
      (residualContraction G bP (-(stateFields P).degree y.1) x y : ℂ) * Complex.I * ħ *
        (Complex.I / (ħ : ℂ)) * hs

end BVBFV
