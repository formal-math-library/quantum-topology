import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop


noncomputable section

open MvPolynomial CategoryTheory
open scoped TensorProduct

namespace TensorProduct

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- The antisymmetric part `½ (r - r²¹)` of a tensor `r` of `M ⊗ M`, where `r²¹` is the image of
`r` under the flip of the two factors. It makes sense over any commutative ring in which `2` is
invertible; for a classical `r`-matrix, `M` is the Lie algebra.

See more: standard textbooks -/
def antisymmPart (r : M ⊗[R] M) : M ⊗[R] M := (⅟2 : R) • (r - TensorProduct.comm R M M r)

/-- The symmetric part `½ (r + r²¹)` of a tensor `r` of `M ⊗ M`, where `r²¹` is the image of `r`
under the flip of the two factors. It makes sense over any commutative ring in which `2` is
invertible; for a classical `r`-matrix, `M` is the Lie algebra.

See more: standard textbooks -/
def symmPart (r : M ⊗[R] M) : M ⊗[R] M := (⅟2 : R) • (r + TensorProduct.comm R M M r)

end TensorProduct
namespace Matrix

variable {ι n R : Type*} [DecidableEq ι] [Fintype n] [CommRing R]

local notation "𝒪" => MvPolynomial (ι × n × n) R

def leftTranslationField (a : ι) : Matrix n n R →ₗ[R] Derivation R 𝒪 𝒪 where
  toFun x := mkDerivation R fun b => if b.1 = a then ∑ l, C (x b.2.1 l) * X (a, l, b.2.2) else 0
  map_add' x y := derivation_ext fun b => by
    by_cases h : b.1 = a <;> simp only [add_apply, C_add, add_mul, Finset.sum_add_distrib,
      mkDerivation_X, h, ↓reduceIte, Derivation.coe_add, Pi.add_apply, add_zero]
  map_smul' c x := derivation_ext fun b => by
    by_cases h : b.1 = a <;> simp only [smul_apply, smul_eq_mul, C_mul, mul_assoc, mkDerivation_X,
      h, ↓reduceIte, RingHom.id_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_C_mul,
      Finset.mul_sum, smul_zero]

def rightTranslationField (a : ι) : Matrix n n R →ₗ[R] Derivation R 𝒪 𝒪 where
  toFun x := mkDerivation R fun b => if b.1 = a then ∑ l, X (a, b.2.1, l) * C (x l b.2.2) else 0
  map_add' x y := derivation_ext fun b => by
    by_cases h : b.1 = a <;> simp only [add_apply, C_add, mul_add, Finset.sum_add_distrib,
      mkDerivation_X, h, ↓reduceIte, Derivation.coe_add, Pi.add_apply, add_zero]
  map_smul' c x := derivation_ext fun b => by
    by_cases h : b.1 = a <;> simp only [smul_apply, smul_eq_mul, C_mul, mkDerivation_X, h,
      ↓reduceIte, RingHom.id_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_C_mul,
      Finset.mul_sum, mul_left_comm, smul_zero]

variable [Invertible (2 : R)]

def reflectionEquationClassicalAction (a : ι) :
    Matrix n n R × Matrix n n R →ₗ[R] Derivation R 𝒪 𝒪 :=
  rightTranslationField a ∘ₗ LinearMap.fst R _ _ - leftTranslationField a ∘ₗ LinearMap.snd R _ _

end Matrix
variable {S : Type*} [TopologicalSpace S] {p : S} {G : Type*} [Group G]

variable (G) in
def Path.monodromy (γ : Path p p) : (FundamentalGroup.Concat S p →* G) →[ConjAct G] G where
  toFun ρ := ρ (FundamentalGroup.Concat.mk γ)
  map_smul' _ _ := rfl

def MulActionHom.momentLevel {X : Type*} [MulAction (ConjAct G) X] (μ : X →[ConjAct G] G)
    (C : Set (ConjClasses G)) : SubMulAction (ConjAct G) X where
  carrier := {x | ConjClasses.mk (μ x) ∈ C}
  smul_mem' c x hx := by
    change ConjClasses.mk (μ (c • x)) ∈ C
    rw [map_smul, ConjAct.smul_def, ← ConjClasses.mk_eq_mk_iff_isConj.2
      (isConj_iff.2 ⟨ConjAct.ofConjAct c, rfl⟩ : IsConj (μ x) _)]
    exact hx

abbrev MultiplicativeReduction {X : Type*} [MulAction (ConjAct G) X] (μ : X →[ConjAct G] G)
    (C : Set (ConjClasses G)) : Type _ :=
  ActionCategory (ConjAct G) (μ.momentLevel C)

variable (G) in
abbrev BoundaryCharacterStack (γ : Path p p) (C : Set (ConjClasses G)) : Type _ :=
  MultiplicativeReduction (γ.monodromy G) C

/-- The Ruijsenaars–Schneider conjugacy classes of `GL n k` for the coupling constant `t`: those of
the invertible `g` for which `g - t` has rank at most one. A point of the phase space of the
trigonometric Ruijsenaars–Schneider system is a pair of invertible matrices on the torus whose
commutator, the monodromy around the marked point, lies in such a class. At `t = 1` the scalar
matrix `t` is the identity. The determinant is left free, so this is a set of conjugacy classes and
not a single one.
See more: bzbj-quantum-character-varieties, p. 4 for `t = 1` and §1.5, p. 9 for any `t`. -/
def Matrix.GeneralLinearGroup.ruijsenaarsSchneiderClass (n k : Type*) [Fintype n] [DecidableEq n]
    [Field k] (t : kˣ) : Set (ConjClasses (GL n k)) :=
  ConjClasses.mk '' {g | ((g : Matrix n n k) - (t : k) • 1).rank ≤ 1}
