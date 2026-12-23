/-
The connected surfaces of genus `g` with `n` boundary circles, and pure tensors on `n` circles.
-/
import Canon.Bordism.UnitarySurfaceTheory
import Canon.BraidRep.Basic
import Canon.Lemmas.Bordism.Handle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Connected surfaces with `n` boundary circles and pure tensors

Auxiliary definitions for the loop functions of a unitary topological quantum field theory in
two dimensions.

* `BordismB.loopSurface g n`: the class of the connected surfaces of genus `g` with boundary
  `n` standard circles.
* `BordismB.UnitarySurfaceTheory.pureTensor`: the vector `x₁ ⊗ ⋯ ⊗ xₙ` of the space of `n`
  circles.
* `BordismB.UnitarySurfaceTheory.loopFunction`: the partition function of `loopSurface g n`.
* `BordismB.UnitarySurfaceTheory.discCoeff`, `BordismB.UnitarySurfaceTheory.cylinderCoeff`,
  `BordismB.UnitarySurfaceTheory.pantsCoeff`: the coefficients of the partition functions of
  the disc, the cylinder and the sphere with three holes in an orthonormal basis.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The class of the connected surfaces of genus `g` whose boundary is the disjoint union
`(S¹)^{⊗n}` of `n` standard circles: the closed surface of genus `g` for `n = 0`, and otherwise
the disc followed by `g` handles and by the reversed pairs of pants that split its boundary
circle into `n` circles. -/
def loopSurface (g : ℕ) : (n : ℕ) → Hom (empty 1) (BraidRep.tensorPow circle n)
  | 0 => closedSurface g
  | n + 1 => hspider g n

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The vector `x₁ ⊗ ⋯ ⊗ xₙ` of the space of `n` circles: the space of `(S¹)^{⊗n}`, bracketed
as `S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))`, is identified with `H ⊗ (H ⊗ (⋯ ⊗ ℂ))` by the isomorphisms `tensor`
and `unit` of the theory, and the vector is `x₁ ⊗ (x₂ ⊗ (⋯ ⊗ 1))`. -/
def pureTensor : {n : ℕ} → (Fin n → T.H circle) → T.H (BraidRep.tensorPow circle n)
  | 0, _ => T.unit.symm 1
  | n + 1, x => T.tensor circle (BraidRep.tensorPow circle n) (x 0 ⊗ₜ[ℂ] pureTensor (Fin.tail x))

/-- The partition function of the connected surfaces of genus `g` with boundary `n` standard
circles, a vector of the space of `n` circles. -/
def loopFunction (g n : ℕ) : T.H (BraidRep.tensorPow circle n) :=
  T.Z (loopSurface g n)

variable {ι : Type*} [Fintype ι]

/-- The coefficient of `x_i` in the partition function of the disc, for an orthonormal basis `x`
of the space of the circle: the inner product of `x_i ⊗ 1` with `Z_{0,1}`. -/
def discCoeff (b : OrthonormalBasis ι ℂ (T.H circle)) (i : ι) : ℂ :=
  inner ℂ (T.pureTensor ![b i]) (T.loopFunction 0 1)

/-- The coefficient of `x_i ⊗ x_j` in the partition function of the cylinder, for an orthonormal
basis `x` of the space of the circle: the inner product of `x_i ⊗ (x_j ⊗ 1)` with `Z_{0,2}`. -/
def cylinderCoeff (b : OrthonormalBasis ι ℂ (T.H circle)) (i j : ι) : ℂ :=
  inner ℂ (T.pureTensor ![b i, b j]) (T.loopFunction 0 2)

/-- The coefficient of `x_i ⊗ x_j ⊗ x_k` in the partition function of the sphere with three
holes, for an orthonormal basis `x` of the space of the circle: the inner product of
`x_i ⊗ (x_j ⊗ (x_k ⊗ 1))` with `Z_{0,3}`. -/
def pantsCoeff (b : OrthonormalBasis ι ℂ (T.H circle)) (i j k : ι) : ℂ :=
  inner ℂ (T.pureTensor ![b i, b j, b k]) (T.loopFunction 0 3)

end UnitarySurfaceTheory

end BordismB
