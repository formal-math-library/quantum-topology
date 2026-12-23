/-
The top symbol of a product of derivations of a polynomial ring.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic

/-!
# Symbols of products of derivations

An operator on a polynomial ring is commuted with the multiplications by a list of polynomials.
A product of fewer derivations than there are polynomials is killed by this, and a product of as
many derivations gives a multiplication, whose value at a point is a derivative of the product of
the linear forms that the derivations define at that point.

## Main definitions

* `FiniteTypeBound.iteratedCommutator`: the iterated commutator with multiplications.
* `FiniteTypeBound.iteratedPDeriv`: an iterated partial derivative.
-/

noncomputable section

namespace FiniteTypeBound

open MvPolynomial

variable {σ ι : Type*}

/-- The commutator of an operator with the multiplications by the polynomials of a list, taken
one after the other from the head of the list. -/
def iteratedCommutator : List (MvPolynomial σ ℚ) →
    Module.End ℚ (MvPolynomial σ ℚ) →ₗ[ℚ] Module.End ℚ (MvPolynomial σ ℚ)
  | [] => LinearMap.id
  | f :: fs => iteratedCommutator fs ∘ₗ
      (LinearMap.mulRight ℚ (LinearMap.mulLeft ℚ f) - LinearMap.mulLeft ℚ (LinearMap.mulLeft ℚ f))

/-- One step of the iterated commutator. -/
theorem iteratedCommutator_cons (f : MvPolynomial σ ℚ) (fs : List (MvPolynomial σ ℚ))
    (T : Module.End ℚ (MvPolynomial σ ℚ)) :
    iteratedCommutator (f :: fs) T
      = iteratedCommutator fs (T * LinearMap.mulLeft ℚ f - LinearMap.mulLeft ℚ f * T) := rfl

/-- Multiplications commute with multiplications. -/
theorem mulLeft_mul_comm (f g : MvPolynomial σ ℚ) :
    (LinearMap.mulLeft ℚ f * LinearMap.mulLeft ℚ g : Module.End ℚ (MvPolynomial σ ℚ))
      = LinearMap.mulLeft ℚ g * LinearMap.mulLeft ℚ f :=
  LinearMap.ext fun x => mul_left_comm f g x

/-- A multiplication on the left comes out of the iterated commutator. -/
theorem iteratedCommutator_mulLeft_mul (fs : List (MvPolynomial σ ℚ)) (g : MvPolynomial σ ℚ)
    (T : Module.End ℚ (MvPolynomial σ ℚ)) :
    iteratedCommutator fs (LinearMap.mulLeft ℚ g * T)
      = LinearMap.mulLeft ℚ g * iteratedCommutator fs T := by
  induction fs generalizing T with
  | nil => rfl
  | cons f fs ih =>
    rw [iteratedCommutator_cons, iteratedCommutator_cons, ← ih, mul_sub, mul_assoc,
      ← mul_assoc (LinearMap.mulLeft ℚ f), mulLeft_mul_comm f g, mul_assoc]

/-- A derivation commuted with a multiplication is the multiplication by the derivative. -/
theorem derivation_mul_mulLeft (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (f : MvPolynomial σ ℚ) :
    ((D : Module.End ℚ (MvPolynomial σ ℚ)) * LinearMap.mulLeft ℚ f)
      = LinearMap.mulLeft ℚ f * (D : Module.End ℚ (MvPolynomial σ ℚ))
        + LinearMap.mulLeft ℚ (D f) :=
  LinearMap.ext fun x => by
    show D (f * x) = f * D x + D f * x
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]

/-- The Leibniz rule for the iterated commutator: one derivation on the left either stays or
meets one of the multiplications. -/
theorem iteratedCommutator_derivation_mul
    (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)) (fs : List (MvPolynomial σ ℚ))
    (T : Module.End ℚ (MvPolynomial σ ℚ)) :
    iteratedCommutator fs ((D : Module.End ℚ (MvPolynomial σ ℚ)) * T)
      = (D : Module.End ℚ (MvPolynomial σ ℚ)) * iteratedCommutator fs T
        + ∑ i : Fin fs.length,
            LinearMap.mulLeft ℚ (D (fs.get i)) * iteratedCommutator (fs.eraseIdx i) T := by
  induction fs generalizing T with
  | nil => simp [iteratedCommutator]
  | cons f fs ih =>
    have h : (D : Module.End ℚ (MvPolynomial σ ℚ)) * T * LinearMap.mulLeft ℚ f
          - LinearMap.mulLeft ℚ f * ((D : Module.End ℚ (MvPolynomial σ ℚ)) * T)
        = (D : Module.End ℚ (MvPolynomial σ ℚ))
            * (T * LinearMap.mulLeft ℚ f - LinearMap.mulLeft ℚ f * T)
          + LinearMap.mulLeft ℚ (D f) * T := by
      rw [mul_sub, mul_assoc, ← mul_assoc (D : Module.End ℚ (MvPolynomial σ ℚ))
        (LinearMap.mulLeft ℚ f) T, derivation_mul_mulLeft, add_mul, mul_assoc]
      abel
    rw [iteratedCommutator_cons, h, map_add, ih, iteratedCommutator_mulLeft_mul]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      iteratedCommutator_cons]
    abel

/-- A derivation as an operator on the polynomial ring. -/
def endOfDerivation (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)) :
    Module.End ℚ (MvPolynomial σ ℚ) := D.toLinearMap

/-- A product of fewer derivations than multiplications has zero iterated commutator. -/
theorem iteratedCommutator_prod_eq_zero
    (Ds : List (Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)))
    (fs : List (MvPolynomial σ ℚ)) (h : Ds.length < fs.length) :
    iteratedCommutator fs
      (Ds.map (endOfDerivation (σ := σ))).prod = 0 := by
  induction Ds generalizing fs with
  | nil =>
    rcases fs with - | ⟨f, fs⟩
    · exact absurd h (Nat.lt_irrefl 0)
    · rw [iteratedCommutator_cons, List.map_nil, List.prod_nil, one_mul, mul_one, sub_self,
        map_zero]
  | cons D Ds ih =>
    rw [List.length_cons] at h
    rw [List.map_cons, List.prod_cons, endOfDerivation, iteratedCommutator_derivation_mul, ih fs (by omega),
      mul_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ih _ (by rw [List.length_eraseIdx_of_lt i.2]; omega), mul_zero]

/-- The iterated partial derivative by the variables of a list. -/
def iteratedPDeriv : List ι → MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ
  | [] => LinearMap.id
  | c :: cs => iteratedPDeriv cs ∘ₗ (pderiv c).toLinearMap

/-- One step of the iterated partial derivative. -/
theorem iteratedPDeriv_cons (c : ι) (cs : List ι) (F : MvPolynomial ι ℚ) :
    iteratedPDeriv (c :: cs) F = iteratedPDeriv cs (pderiv c F) := rfl

/-- The Leibniz rule for an iterated partial derivative and a linear form. -/
theorem iteratedPDeriv_linear_mul [Fintype ι] [DecidableEq ι] (l : ι → ℚ) (cs : List ι)
    (F : MvPolynomial ι ℚ) :
    iteratedPDeriv cs ((∑ b, C (l b) * X b) * F)
      = (∑ b, C (l b) * X b) * iteratedPDeriv cs F
        + ∑ i : Fin cs.length, C (l (cs.get i)) * iteratedPDeriv (cs.eraseIdx i) F := by
  induction cs generalizing F with
  | nil => simp [iteratedPDeriv]
  | cons c cs ih =>
    have h : pderiv c (∑ b, C (l b) * X b) = C (l c) := by
      simp [map_sum, Pi.single_apply]
    rw [iteratedPDeriv_cons, pderiv_mul, h, map_add, ih, ← smul_eq_C_mul, map_smul,
      smul_eq_C_mul]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      iteratedPDeriv_cons]
    abel

/-- The symbol of a product of `m` derivations: commuted with `m` coordinates and evaluated at a
point, it is the derivative by the matching variables of the product of the linear forms that
the derivations define at this point. -/
theorem eval_iteratedCommutator_prod [Fintype ι] [DecidableEq ι] (p : σ → ℚ) (x : ι → σ)
    (Ds : List (Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)))
    (cs : List ι) (h : Ds.length = cs.length) :
    ∃ g : MvPolynomial σ ℚ,
      iteratedCommutator (cs.map fun c => X (x c))
        (Ds.map (endOfDerivation (σ := σ))).prod = LinearMap.mulLeft ℚ g ∧
      eval p g = constantCoeff (iteratedPDeriv cs
        (Ds.map fun D => ∑ b, C (eval p (D (X (x b)))) * X b).prod) := by
  induction Ds generalizing cs with
  | nil =>
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨1, LinearMap.ext fun F => by simp [iteratedCommutator],
      by simp [iteratedPDeriv]⟩
  | cons D Ds ih =>
    rw [List.length_cons] at h
    choose g hg hg' using fun i : Fin cs.length =>
      ih (cs.eraseIdx i) (by rw [List.length_eraseIdx_of_lt i.2]; omega)
    refine ⟨∑ i : Fin cs.length, D (X (x (cs.get i))) * g i, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, endOfDerivation, iteratedCommutator_derivation_mul,
        iteratedCommutator_prod_eq_zero Ds _ (by rw [List.length_map]; omega), mul_zero, zero_add]
      rw [← Equiv.sum_comp (finCongr (List.length_map (as := cs) fun c => X (x c)).symm)]
      apply LinearMap.ext
      intro F
      rw [LinearMap.sum_apply, LinearMap.mulLeft_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
      rw [List.eraseIdx_map, hg i]
      simp [mul_assoc]
    · rw [List.map_cons, List.prod_cons, iteratedPDeriv_linear_mul, map_add, map_mul, map_sum,
        map_sum]
      simp [map_sum, hg']

/-- The derivative by the variables of a list, evaluated at the origin, is a nonzero multiple of
the coefficient of the monomial of the list. -/
theorem exists_constantCoeff_iteratedPDeriv [DecidableEq ι] (cs : List ι) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ F : MvPolynomial ι ℚ,
      constantCoeff (iteratedPDeriv cs F)
        = a * coeff (cs.map fun c => (Finsupp.single c 1 : ι →₀ ℕ)).sum F := by
  induction cs with
  | nil => exact ⟨1, one_ne_zero, fun F => by simp [iteratedPDeriv, constantCoeff_eq]⟩
  | cons c cs ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a * ((cs.map fun c => (Finsupp.single c 1 : ι →₀ ℕ)).sum c + 1),
      mul_ne_zero ha (by positivity), fun F => ?_⟩
    rw [iteratedPDeriv_cons, h, coeff_pderiv, List.map_cons, List.sum_cons, add_comm]
    ring

end FiniteTypeBound

end
