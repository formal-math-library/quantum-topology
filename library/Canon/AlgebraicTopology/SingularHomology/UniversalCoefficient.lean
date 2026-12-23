import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

noncomputable section

namespace AddCommGroup

/-- The numbers in `s` are the torsion coefficients of `A`: the orders of the finite summands of a
decomposition of `A` into finitely many cyclic groups, in which each of these orders divides the
next. The source names no decomposition and does not ask for this divisibility; without it both
`{6}` and `{2, 3}` would belong to `ℤ/6`. -/
def IsTorsionCoefficients (A : Type*) [AddCommGroup A] (s : Multiset ℕ) : Prop :=
  ∃ (r k : ℕ) (m : Fin k → ℕ), (∀ i, 2 ≤ m i) ∧ (∀ i j, i ≤ j → m i ∣ m j) ∧
    Finset.univ.val.map m = s ∧ Nonempty (A ≃+ (Fin r → ℤ) × ((i : Fin k) → ZMod (m i)))

end AddCommGroup

namespace TopCat

def IsTorsionCoefficients (X : TopCat.{u}) (n : ℕ) (s : Multiset ℕ) : Prop :=
  AddCommGroup.IsTorsionCoefficients ((singularHomology (ULift.{u} ℤ) n).obj X) s

end TopCat

abbrev RationalHomotopyGroup (n : ℕ) [NeZero n] (X : Type u) [TopologicalSpace X] (x : X) :
    Type u :=
  TensorProduct ℤ ℚ (Additive (Abelianization (HomotopyGroup.Pi n X x)))
