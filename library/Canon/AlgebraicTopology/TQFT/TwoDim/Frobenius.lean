import Canon.AlgebraicTopology.TQFT.LinearRepresentation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis


open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Matrix
open scoped TensorProduct

noncomputable section

universe u v u₁ v₁





























def Module.Basis.fusionCoeff {R ι M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (p : M →ₗ[R] M →ₗ[R] M) (i j k : ι) : R :=
  b.repr (p (b i) (b j)) k

section StructureConstants

variable {K : Type v} [Field K] {ι : Type*} [Fintype ι]

def IsFusionCharacter (c : ι → ι → ι → K) (χ : ι → K) : Prop :=
  χ ≠ 0 ∧ ∀ i j, χ i * χ j = ∑ k, c i j k * χ k

variable [DecidableEq ι]

/-- The metric of three-point coefficients `c` at the unit state with coordinates `e`:
`g_{ij} = ∑ n, e n * c n i j`, the three-point function with one insertion of the unit. -/
def pantsMetric (c : ι → ι → ι → K) (e : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => ∑ n, e n * c n i j

/-- **Duality of the pair of pants** for three-point coefficients `c` of a two-dimensional theory
whose unit state has the coordinates `e`.  The metric `g_{ij} = ∑ n, e n * c n i j` of the theory
is nondegenerate, and the two ways of cutting a sphere with four insertions into two pairs of
pants give the same value: with `g^{mn}` the inverse of that metric,
`∑ c_{ijm} g^{mn} c_{nkl} = ∑ c_{jkm} g^{mn} c_{inl}`.

See more: standard notion (duality, that is associativity, of the three-point coefficients of a two-dimensional topological field theory)
Convention: the last factor is written `c_{inl}`, which keeps the cyclic order of the four insertions, so the definition needs no symmetry of `c`; for symmetric `c` every order of its indices says the same. -/
def SatisfiesPantsDuality (c : ι → ι → ι → K) (e : ι → K) : Prop :=
  IsUnit (pantsMetric c e).det ∧
    ∀ i j k l, ∑ m, ∑ n, c i j m * (pantsMetric c e)⁻¹ m n * c n k l =
      ∑ m, ∑ n, c j k m * (pantsMetric c e)⁻¹ m n * c i n l

def verlindeBasis {M : Type*} [AddCommGroup M] [Module K M] (φ : ι → M) (S : Matrix ι ι K)
    (n : ι) : M :=
  ∑ j, S⁻¹ n j • φ j

end StructureConstants
