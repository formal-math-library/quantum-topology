import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects

/-!
# Modules over algebras, as dg modules in degree zero

## Main definitions

* `DerivedGeometry.DGModule.ofModule`: a module over an algebra, in degree zero.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.DGModule

/-- A module over an algebra, as a dg module over the algebra in degree zero. -/
def ofModule {k : Type u} [CommRing k] {A : CommAlgCat.{u} k} (V : ModuleCat.{u} A) :
    DGModule (CommDGAlgCat.ofAlgebra k A).obj where
  carrier := V
  module := inferInstanceAs (Module A V)
  deg := zeroDeg V
  isInternal := isInternal_zeroDeg V
  smul_mem {m n a x} ha hx := by
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne m 0 with rfl | hm
      · exact mem_zeroDeg_zero V _
      · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha
        rw [zero_smul]
        exact zero_mem _
    · obtain rfl : x = 0 := eq_zero_of_mem_zeroDeg V hn hx
      rw [smul_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul {m a} x _ := by
    show (0 : V) = (0 : A) • (x : V) + (m.negOnePow : ℤ) • ((a : A) • (0 : V))
    rw [zero_smul, smul_zero, smul_zero, add_zero]

end DerivedGeometry.DGModule

end
