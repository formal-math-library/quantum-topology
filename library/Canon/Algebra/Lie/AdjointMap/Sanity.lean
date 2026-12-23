/-
Tests for the adjoint map of an element of a Lie algebra.
-/
import Canon.Algebra.Lie.AdjointMap
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for `LieAlgebra.adjointMap`

The adjoint map is compared with Mathlib's adjoint representation `LieAlgebra.ad`; it is a
derivation of the bracket, it depends linearly on the element, the adjoint map of a bracket is
the commutator of the adjoint maps, and it vanishes exactly for central elements.  The Killing
form is the trace of the composite of two adjoint maps.  In the Lie algebra of two by two
matrices the adjoint map of the diagonal matrix `H` multiplies the matrix units `E` and `F` by
`2` and `-2`.
-/

namespace LieAlgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint map of `x` is the value at `x` of Mathlib's adjoint representation. -/
theorem adjointMap_eq_ad (x : L) : adjointMap R x = LieAlgebra.ad R L x :=
  LinearMap.ext fun _ => rfl

/-- The adjoint map of an element kills the element. -/
theorem adjointMap_self (x : L) : adjointMap R x x = 0 :=
  lie_self x

/-- The adjoint map is antisymmetric: `ad_x y = - ad_y x`. -/
theorem adjointMap_skew (x y : L) : adjointMap R x y = -adjointMap R y x :=
  (lie_skew x y).symm

/-- The adjoint map is a derivation of the bracket: this is the Jacobi identity. -/
theorem adjointMap_lie_apply (x y z : L) :
    adjointMap R x ⁅y, z⁆ = ⁅adjointMap R x y, z⁆ + ⁅y, adjointMap R x z⁆ :=
  leibniz_lie x y z

/-- The adjoint map of a sum is the sum of the adjoint maps. -/
theorem adjointMap_add (x y : L) : adjointMap R (x + y) = adjointMap R x + adjointMap R y :=
  LinearMap.ext fun z => add_lie x y z

/-- The adjoint map of a scalar multiple is the scalar multiple of the adjoint map. -/
theorem adjointMap_smul (c : R) (x : L) : adjointMap R (c • x) = c • adjointMap R x :=
  LinearMap.ext fun z => smul_lie c x z

/-- The adjoint map of a bracket is the commutator of the adjoint maps. -/
theorem adjointMap_lie (x y : L) :
    adjointMap R ⁅x, y⁆ = adjointMap R x ∘ₗ adjointMap R y - adjointMap R y ∘ₗ adjointMap R x := by
  ext z
  simp only [adjointMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply]
  rw [lie_lie x y z]

/-- The adjoint map of an element is zero exactly when the element is central. -/
theorem adjointMap_eq_zero_iff (x : L) : adjointMap R x = 0 ↔ x ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h y
    rw [← lie_skew, show ⁅x, y⁆ = adjointMap R x y from rfl, h, LinearMap.zero_apply, neg_zero]
  · intro h
    ext y
    change ⁅x, y⁆ = 0
    rw [← lie_skew, h y, neg_zero]

/-- In an abelian Lie algebra every adjoint map is zero. -/
theorem adjointMap_eq_zero_of_isLieAbelian [IsLieAbelian L] (x : L) : adjointMap R x = 0 :=
  LinearMap.ext fun y => trivial_lie_zero L L x y

/-- The Killing form of two elements is the trace of the composite of their adjoint maps. -/
theorem killingForm_eq_trace_adjointMap (x y : L) :
    killingForm R L x y = LinearMap.trace R L (adjointMap R x ∘ₗ adjointMap R y) := by
  rw [killingForm_apply_apply, adjointMap_eq_ad, adjointMap_eq_ad]

section Associative

attribute [local instance] LieRing.ofAssociativeRing

/-- In the Lie algebra of an associative algebra, with the commutator as bracket, the adjoint
map of `a` sends `b` to `a * b - b * a`. -/
theorem adjointMap_of_associative {A : Type*} [Ring A] [Algebra R A] (a b : A) :
    adjointMap R a b = a * b - b * a :=
  rfl

/-! ### Two by two matrices -/

/-- The diagonal matrix with entries `1` and `-1`. -/
def matH : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 0; 0, -1]

/-- The matrix unit with entry `1` in the first row and second column. -/
def matE : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 0, 0]

/-- The matrix unit with entry `1` in the second row and first column. -/
def matF : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 0; 1, 0]

/-- The adjoint map of `H` multiplies `E` by `2`. -/
theorem adjointMap_matH_matE : adjointMap ℚ matH matE = 2 • matE := by
  rw [adjointMap_of_associative, matH, matE]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The adjoint map of `H` multiplies `F` by `-2`. -/
theorem adjointMap_matH_matF : adjointMap ℚ matH matF = (-2 : ℚ) • matF := by
  rw [adjointMap_of_associative, matH, matF]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The adjoint map of `E` sends `F` to `H`. -/
theorem adjointMap_matE_matF : adjointMap ℚ matE matF = matH := by
  rw [adjointMap_of_associative, matH, matE, matF]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The adjoint map of `H` is not zero, and it is not injective, since it kills `H`. -/
theorem adjointMap_matH_ne_zero :
    adjointMap ℚ matH ≠ 0 ∧ ¬ Function.Injective (adjointMap ℚ matH) := by
  constructor
  · intro h
    have h1 := adjointMap_matH_matE
    rw [h, LinearMap.zero_apply] at h1
    have h2 := congrFun (congrFun h1 0) 1
    simp [matE] at h2
  · intro h
    have h1 : matH = 0 := h ((adjointMap_self ℚ matH).trans (map_zero _).symm)
    have h2 := congrFun (congrFun h1 0) 0
    simp [matH] at h2

end Associative

end LieAlgebra
