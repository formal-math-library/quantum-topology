/-
The coefficients of the loop functions in a real basis are real.
-/
import Canon.Lemmas.Bordism.LoopFunctionReal

/-!
# The coefficients of the loop functions are real

Let `T` be a unitary topological quantum field theory in two dimensions and `x` an orthonormal
basis of its Hilbert space of the circle with `x_i* = x_i`.  The loop functions are real
(`inner_pureTensor_loopFunction_im`), so the coefficients `d_i`, `q_{ij}` and `C_{ijk}` of the
loop functions of genus zero in the basis are real numbers.
-/

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The inner product of `x` with a loop function of one boundary circle is real if
`x* = x`. -/
theorem inner_pureTensor_one_im (g : ℕ) (x : T.H circle) (hx : T.circleStar x = x) :
    (inner ℂ (T.pureTensor ![x]) (T.loopFunction g 1)).im = 0 :=
  T.inner_pureTensor_loopFunction_im g ![x] fun k => by
    fin_cases k
    exact hx

/-- The inner product of `x ⊗ y` with a loop function of two boundary circles is real if
`x* = x` and `y* = y`. -/
theorem inner_pureTensor_two_im (g : ℕ) (x y : T.H circle) (hx : T.circleStar x = x)
    (hy : T.circleStar y = y) :
    (inner ℂ (T.pureTensor ![x, y]) (T.loopFunction g 2)).im = 0 :=
  T.inner_pureTensor_loopFunction_im g ![x, y] fun k => by
    fin_cases k
    · exact hx
    · exact hy

/-- The inner product of `x ⊗ y ⊗ z` with a loop function of three boundary circles is real if
`x* = x`, `y* = y` and `z* = z`. -/
theorem inner_pureTensor_three_im (g : ℕ) (x y z : T.H circle) (hx : T.circleStar x = x)
    (hy : T.circleStar y = y) (hz : T.circleStar z = z) :
    (inner ℂ (T.pureTensor ![x, y, z]) (T.loopFunction g 3)).im = 0 :=
  T.inner_pureTensor_loopFunction_im g ![x, y, z] fun k => by
    fin_cases k
    · exact hx
    · exact hy
    · exact hz

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (T.H circle))

/-- **The coefficients `d_i` are real** for a basis of vectors with `x_i* = x_i`. -/
theorem discCoeff_im (hb : ∀ i, T.circleStar (b i) = b i) (i : ι) : (T.discCoeff b i).im = 0 :=
  T.inner_pureTensor_one_im 0 (b i) (hb i)

/-- **The coefficients `q_{ij}` are real** for a basis of vectors with `x_i* = x_i`. -/
theorem cylinderCoeff_im (hb : ∀ i, T.circleStar (b i) = b i) (i j : ι) :
    (T.cylinderCoeff b i j).im = 0 :=
  T.inner_pureTensor_two_im 0 (b i) (b j) (hb i) (hb j)

/-- **The coefficients `C_{ijk}` are real** for a basis of vectors with `x_i* = x_i`. -/
theorem pantsCoeff_im (hb : ∀ i, T.circleStar (b i) = b i) (i j k : ι) :
    (T.pantsCoeff b i j k).im = 0 :=
  T.inner_pureTensor_three_im 0 (b i) (b j) (b k) (hb i) (hb j) (hb k)

end UnitarySurfaceTheory

end BordismB
