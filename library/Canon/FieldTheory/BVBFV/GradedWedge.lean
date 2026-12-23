/-
Signs and wedge products for products of several graded factors.
-/
import Canon.Manifold.Dolbeault
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Products of several graded factors

In the Feynman rules of a field theory the fields are forms with values in a graded commutative
algebra of parameters, and the integrand of a graph is a product of many of them.  Two pieces of
algebra enter: the Koszul sign of sorting a list of homogeneous factors, and the wedge product of
a list of alternating forms on one vector space.

## Main definitions

* `BVBFV.sortingSign l`: the Koszul sign of sorting the factors `l`, given by degree and key.
* `BVBFV.wedgeList l`: the wedge product of the forms `l` in the order of the list.
-/

noncomputable section

namespace BVBFV

/-- The exponent of the Koszul sign of sorting a list of factors, each given by its degree and
its key: the sum of the products of degrees over the pairs that stand against the order of the
keys. -/
def sortingParity {α : Type*} [LinearOrder α] : List (ℤ × α) → ℤ
  | [] => 0
  | (p, a) :: l => p * ((l.filter fun x => x.2 < a).map Prod.fst).sum + sortingParity l

/-- The Koszul sign `s` with `x₁ ⋯ xₙ = s · x_{π 1} ⋯ x_{π n}` in a graded commutative algebra,
for homogeneous factors given in the list by degree and key, where `π` puts the keys in increasing
order. -/
def sortingSign {α : Type*} [LinearOrder α] (l : List (ℤ × α)) : ℤˣ :=
  (sortingParity l).negOnePow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An alternating real form on `V` of some degree. -/
abbrev HomForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  Σ q : ℕ, V [⋀^Fin q]→L[ℝ] ℝ

/-- The degree of a list of forms: the sum of their degrees. -/
def degreeSum : List (HomForm V) → ℕ
  | [] => 0
  | a :: l => a.1 + degreeSum l

/-- The wedge product of a list of forms on `V`, in the order of the list, by the product of
`Manifold.wedgeAt`; the empty product is the constant `1`. -/
def wedgeList : (l : List (HomForm V)) → V [⋀^Fin (degreeSum l)]→L[ℝ] ℝ
  | [] => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
  | a :: l => Manifold.wedgeAt a.2 (wedgeList l)

/-- The value of the wedge product of a list of forms on `N` vectors, zero unless the degrees
add up to `N`. -/
def wedgeValue (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) : ℝ :=
  if h : degreeSum l = N then wedgeList l (w ∘ Fin.cast h) else 0

end BVBFV
