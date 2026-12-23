/-
Loop functions of the rank-one theory of the Euler characteristic.
-/
import Canon.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.EulerLoopSurface

/-!
# Loop functions of the rank-one theory

In the rank-one theory with parameter `κ` the loop function of genus `g` with `n` boundary
circles is the number `exp (κ * (2 - 2 * g - n))`.  In the orthonormal basis of the line given
by a number `u` of modulus one the coefficients are `d = exp κ ū`, `q = ū²` and
`C = exp (-κ) ū³`.  The bases `eulerBasis` and `eulerBasisNeg`, with the vectors `1` and `-1`,
consist of a vector fixed by the involution.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

/-- The loop function of the rank-one theory is `exp (κ * (2 - 2 * g - n))`: the Euler
characteristic of a connected surface of genus `g` with `n` boundary circles is
`2 - 2 * g - n`. -/
theorem euler_loopFunction (κ : ℝ) (g n : ℕ) :
    (euler κ).loopFunction g n = Complex.exp (κ * (2 - 2 * g - n)) :=
  euler_Z_loopSurface κ g n

/-- In the rank-one theory the inner product of a pure tensor with a loop function is the
loop function times the conjugate of the product of the factors. -/
theorem euler_inner_pureTensor (κ : ℝ) (g : ℕ) {n : ℕ} (x : Fin n → ℂ) :
    inner ℂ ((euler κ).pureTensor (show Fin n → (euler κ).H circle from x))
        ((euler κ).loopFunction g n) =
      Complex.exp (κ * (2 - 2 * g - n)) * conj (∏ i, x i) :=
  euler_inner_pureTensor_Z κ g x

variable {ι : Type*} [Fintype ι]

/-- The coefficients `d_i` of the rank-one theory. -/
theorem euler_discCoeff (κ : ℝ) (b : OrthonormalBasis ι ℂ ((euler κ).H circle)) (i : ι) :
    (euler κ).discCoeff b i = Complex.exp κ * starRingEnd ℂ (b i) :=
  (euler_inner_pureTensor κ 0 ![(b i : ℂ)]).trans (by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    norm_num
    rfl)

/-- The coefficients `q_{ij}` of the rank-one theory. -/
theorem euler_cylinderCoeff (κ : ℝ) (b : OrthonormalBasis ι ℂ ((euler κ).H circle)) (i j : ι) :
    (euler κ).cylinderCoeff b i j = starRingEnd ℂ (b i) * starRingEnd ℂ (b j) :=
  (euler_inner_pureTensor κ 0 ![(b i : ℂ), (b j : ℂ)]).trans (by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    norm_num
    rfl)

/-- The coefficients `C_{ijk}` of the rank-one theory. -/
theorem euler_pantsCoeff (κ : ℝ) (b : OrthonormalBasis ι ℂ ((euler κ).H circle)) (i j k : ι) :
    (euler κ).pantsCoeff b i j k =
      Complex.exp (-κ) * (starRingEnd ℂ (b i) * (starRingEnd ℂ (b j) * starRingEnd ℂ (b k))) :=
  (euler_inner_pureTensor κ 0 ![(b i : ℂ), (b j : ℂ), (b k : ℂ)]).trans (by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    norm_num
    rfl)

/-- The orthonormal basis of the line of the rank-one theory whose vector is `1`; the vector is
fixed by the involution of the line, the complex conjugation. -/
def eulerBasis (κ : ℝ) :
    {b : OrthonormalBasis Unit ℂ ((euler κ).H circle) //
      ∀ i, (euler κ).circleSpace.1.2.2 (b i) = b i} :=
  ⟨OrthonormalBasis.singleton Unit ℂ, fun i =>
    show starRingEnd ℂ ((OrthonormalBasis.singleton Unit ℂ : OrthonormalBasis Unit ℂ ℂ) i) =
      (OrthonormalBasis.singleton Unit ℂ : OrthonormalBasis Unit ℂ ℂ) i by
    rw [OrthonormalBasis.singleton_apply, map_one]⟩

/-- The vector of the basis `eulerBasis` is `1`. -/
theorem eulerBasis_apply (κ : ℝ) (i : Unit) : (eulerBasis κ).1 i = (1 : ℂ) :=
  OrthonormalBasis.singleton_apply (𝕜 := ℂ) i

/-- The orthonormal basis of the complex line whose vector is `-1`. -/
def negBasis : OrthonormalBasis Unit ℂ ℂ :=
  (OrthonormalBasis.singleton Unit ℂ).map (LinearIsometryEquiv.neg ℂ)

/-- The vector of the basis `negBasis` is `-1`. -/
theorem negBasis_apply (i : Unit) : negBasis i = -1 := by
  rw [negBasis, OrthonormalBasis.map_apply, OrthonormalBasis.singleton_apply]
  rfl

/-- The orthonormal basis of the line of the rank-one theory whose vector is `-1`; the vector is
fixed by the involution of the line, the complex conjugation. -/
def eulerBasisNeg (κ : ℝ) :
    {b : OrthonormalBasis Unit ℂ ((euler κ).H circle) //
      ∀ i, (euler κ).circleSpace.1.2.2 (b i) = b i} :=
  ⟨negBasis, fun i => show starRingEnd ℂ (negBasis i) = negBasis i by
    rw [negBasis_apply, map_neg, map_one]⟩

/-- The vector of the basis `eulerBasisNeg` is `-1`. -/
theorem eulerBasisNeg_apply (κ : ℝ) (i : Unit) : (eulerBasisNeg κ).1 i = (-1 : ℂ) :=
  negBasis_apply i

end UnitarySurfaceTheory

end BordismB
