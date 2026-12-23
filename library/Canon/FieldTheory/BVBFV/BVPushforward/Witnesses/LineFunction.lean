/-
Functions of one even coordinate on a graded space, given by power series.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Functions of one coordinate

A linear coordinate of degree zero on a graded space makes every power series a formal function.
Products of series become products of functions, and exponentials become exponentials.
-/

noncomputable section

namespace BVBFV

open PowerSeries

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A linear map that sends every homogeneous vector to a homogeneous one acts on a formal function
by its values there. -/
theorem comap_eq_of_sumImage {W' : GradedSpace.{0}} {A : GradedLinearMap W' W 0}
    {p : W'.Point → W.Point}
    (hA : ∀ x (g : W.Point → R), (∀ i, g ⟨i, 0⟩ = 0) → A.sumImage x g = g (p x))
    {F : List W.Point → R} (hF : F ∈ formalFunctions W R) (l : List W'.Point) :
    A.comap F l = F (l.map p) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have h0 : ∀ i k, F (⟨i, 0⟩ :: k) = 0 := fun i k => by simpa using hF.2.1 [] k i 0 0
    exact (hA x _ fun i => (ih (insertion_mem hF ⟨i, 0⟩)).trans (h0 _ _)).trans
      (ih (insertion_mem hF _))

/-- The function `φ (h x)` of the coordinate `h`, for a power series `φ`. -/
def ofCoordinate (h : W.Point → ℝ) (φ : PowerSeries R) (l : List W.Point) : R :=
  (l.map h).prod • (l.length.factorial * coeff l.length φ)

/-- The derivative of a function of the coordinate. -/
theorem insertion_ofCoordinate (h : W.Point → ℝ) (φ : PowerSeries R) (x : W.Point) :
    insertion x (ofCoordinate h φ) = algebraMap ℝ R (h x) • ofCoordinate h (derivative R φ) := by
  funext l
  simp only [insertion, ofCoordinate, List.map_cons, List.prod_cons, List.length_cons,
    Pi.smul_apply, smul_eq_mul, coeff_derivative, Nat.factorial_succ, Algebra.smul_def, map_mul]
  push_cast
  ring

variable {h : W.Point → ℝ} (hdeg : ∀ x, h x ≠ 0 → W.degree x.1 = 0)

include hdeg

/-- A function of an even coordinate is even. -/
theorem twist_ofCoordinate (φ : PowerSeries R) (a : ℤ) :
    twist a (ofCoordinate h φ) = ofCoordinate h φ := by
  funext l
  by_cases hl : ∀ x ∈ l, h x ≠ 0
  · have : W.listDegree l = 0 := List.sum_eq_zero fun d hd => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      exact hdeg x (hl x hx)
    rw [twist, this, koszulSign_zero_right, one_mul]
  · push Not at hl
    obtain ⟨x, hx, hx0⟩ := hl
    have : (l.map h).prod = 0 := List.prod_eq_zero (List.mem_map.2 ⟨x, hx, hx0⟩)
    simp [twist, ofCoordinate, this]

/-- The product of functions of one coordinate. -/
theorem mul_ofCoordinate (φ ψ : PowerSeries R) :
    mul (ofCoordinate h φ) (ofCoordinate h ψ) = ofCoordinate h (φ * ψ) := by
  funext l
  induction l generalizing φ ψ with
  | nil => simp [ofCoordinate]
  | cons x l ih =>
    rw [mul_cons, twist_ofCoordinate hdeg, insertion_ofCoordinate, insertion_ofCoordinate,
      smul_mul', mul_smul', Pi.smul_apply, Pi.smul_apply, ih, ih]
    have e := congrFun (insertion_ofCoordinate h (φ * ψ) x) l
    rw [insertion] at e
    rw [e, show derivative R (φ * ψ) = φ * derivative R ψ + derivative R φ * ψ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm ψ]]
    simp only [ofCoordinate, Pi.smul_apply, smul_eq_mul, map_add, Algebra.smul_def]
    ring

/-- The exponential of a function of one coordinate. -/
theorem exp_ofCoordinate {φ E : PowerSeries R} (h0 : constantCoeff E = 1)
    (hE : derivative R E = derivative R φ * E) : exp (ofCoordinate h φ) = ofCoordinate h E := by
  refine (eq_exp (twist_ofCoordinate hdeg φ) (by simp [ofCoordinate, h0]) fun x l => ?_).symm
  have e := congrFun (insertion_ofCoordinate h E x) l
  rw [insertion] at e
  rw [e, insertion_ofCoordinate, smul_mul', mul_ofCoordinate hdeg, hE]

/-- A function of a linear coordinate is a formal function. -/
theorem ofCoordinate_mem (hadd : ∀ i v w, h ⟨i, v + w⟩ = h ⟨i, v⟩ + h ⟨i, w⟩)
    (hsmul : ∀ i (c : ℝ) v, h ⟨i, c • v⟩ = c * h ⟨i, v⟩) (φ : PowerSeries R) :
    ofCoordinate h φ ∈ formalFunctions W R := by
  refine ⟨fun pre post i v w => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp [ofCoordinate, hadd, add_mul, mul_add, add_smul]
  · simp [ofCoordinate, hsmul, smul_smul, mul_left_comm, mul_assoc]
  · by_cases hx : h x = 0
    · simp [ofCoordinate, hx]
    · simp [ofCoordinate, hdeg x hx, mul_left_comm]

end BVBFV
