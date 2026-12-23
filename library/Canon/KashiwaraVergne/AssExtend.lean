import Mathlib.Algebra.TrivSqZeroExt.Basic
import Canon.KashiwaraVergne.Ass
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Building noncommutative formal series degree by degree

Helpers for defining elements of `KV.Ass K X` and linear maps between such algebras:

* `FreeAlgebra.homogeneousComponent K X e`: the part of degree `e` of a noncommutative
  polynomial;
* `KV.Ass.mkLinear`: the series with prescribed terms, depending linearly on a parameter;
* `KV.Ass.sum`: the sum of a sequence of series whose `d`-th member starts in degree `d`;
* `KV.Ass.extend`: the extension to series of a linear map defined on polynomials that does
  not lower degrees;
* `KV.Ass.subst`: substitution of series for the variables;
* `KV.Ass.evalSeries`: the value of a power series in one variable at a series;
* `KV.Ass.polyDer`, `KV.Ass.der`: the derivation with prescribed values on the generators.
-/

namespace FreeAlgebra

/-- The homogeneous component of degree `e` of a noncommutative polynomial: the sum of its
terms on the words of length `e`. -/
noncomputable def homogeneousComponent (K : Type*) [CommSemiring K] (X : Type*) (e : ℕ) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  (basisFreeMonoid K X).constr K fun w => if w.length = e then basisFreeMonoid K X w else 0

/-- The homogeneous component of degree `e` is homogeneous of degree `e`. -/
theorem homogeneousComponent_mem {K : Type*} [CommSemiring K] {X : Type*} (e : ℕ)
    (a : FreeAlgebra K X) : homogeneousComponent K X e a ∈ gradedPart K X e := by
  rw [homogeneousComponent, Module.Basis.constr_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w _ => Submodule.smul_mem _ _ ?_
  split_ifs with h
  · exact h ▸ basisFreeMonoid_mem_gradedPart w
  · exact Submodule.zero_mem _

end FreeAlgebra

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-- The series whose term of degree `e` is the degree `e` component of `L e m`, as a linear
function of the parameter `m`. When `L e m` is already homogeneous of degree `e`, the term of
degree `e` is `L e m` itself. -/
noncomputable def mkLinear {M : Type*} [AddCommMonoid M] [Module K M]
    (L : ℕ → M →ₗ[K] FreeAlgebra K X) : M →ₗ[K] Ass K X where
  toFun m := ⟨PowerSeries.mk fun e => FreeAlgebra.homogeneousComponent K X e (L e m), fun e => by
    rw [PowerSeries.coeff_mk]
    exact FreeAlgebra.homogeneousComponent_mem e _⟩
  map_add' m m' := Subtype.ext (PowerSeries.ext fun e => by simp)
  map_smul' r m := Subtype.ext (PowerSeries.ext fun e => by simp)

/-- The sum `s 0 + s 1 + s 2 + ⋯` of a sequence of series in which `s d` has no terms of
degree below `d`: its term of degree `e` is the sum of the terms of degree `e` of
`s 0, …, s e`. For other sequences the same finite formula is used, so that the map is defined
and linear on all sequences. -/
noncomputable def sum : (ℕ → Ass K X) →ₗ[K] Ass K X :=
  mkLinear fun e => ∑ d ∈ Finset.range (e + 1),
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e ∘ₗ LinearMap.proj d

/-- The extension to series of a linear map `φ` from noncommutative polynomials to series:
the series `a₀ + a₁ + a₂ + ⋯` is sent to `φ a₀ + φ a₁ + φ a₂ + ⋯`, summed by `KV.Ass.sum`.
This is the expected infinite sum when `φ` sends polynomials homogeneous of degree `d` to
series without terms of degree below `d`. -/
noncomputable def extend (φ : FreeAlgebra K X →ₗ[K] Ass K Y) : Ass K X →ₗ[K] Ass K Y :=
  sum ∘ₗ LinearMap.pi fun d => φ ∘ₗ GradedCompletion.component (FreeAlgebra.gradedPart K X) d

/-- Substitution of series for the variables: `subst b f` is obtained from the series `f` in
the letters `X` by replacing every letter `x` with the series `b x` (in letters `Y`), that is,
each word `x₁ x₂ ⋯ x_k` of `f` by the product `b x₁ * b x₂ * ⋯ * b x_k`, and summing.

Convention: the constant term of each `b x` is discarded, as the infinite sum only makes sense for series `b x` without constant term. -/
noncomputable def subst (b : X → Ass K Y) : Ass K X →ₗ[K] Ass K Y :=
  extend (FreeAlgebra.lift K fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x))).toLinearMap

/-- The value `p(f) = ∑ k, p_k f ^ k` of a power series `p` in one variable with coefficients
in `K` at a noncommutative formal series `f` without constant term.

Convention: for `f` with a constant term the value is given by the finite sums of `KV.Ass.sum` and has no meaning. -/
noncomputable def evalSeries (p : PowerSeries K) (f : Ass K X) : Ass K X :=
  sum fun k => PowerSeries.coeff k p • f ^ k

/-- The derivation from noncommutative polynomials to series that sends the letter `x` to
`d x`: a word `x₁ ⋯ x_k` goes to the sum over `j` of `x₁ ⋯ d x_j ⋯ x_k`. It is read off from
the algebra map into the square-zero extension of the series by themselves that sends `x` to
`x + ε (d x)`. -/
noncomputable def polyDer (d : X → Ass K X) : FreeAlgebra K X →ₗ[K] Ass K X :=
  (TrivSqZeroExt.sndHom (Ass K X) (Ass K X)).restrictScalars K ∘ₗ
    (FreeAlgebra.lift K fun x => (TrivSqZeroExt.inl (gen x) + TrivSqZeroExt.inr (d x) :
      TrivSqZeroExt (Ass K X) (Ass K X))).toLinearMap

/-- The derivation of the algebra of noncommutative formal series that sends each generator
`x` to the series `d x`, for series `d x` without constant term: a series `f` goes to the sum
over the words `x₁ ⋯ x_k` of `f`, with their coefficients, of the sums
`∑ j, x₁ ⋯ d x_j ⋯ x_k`. -/
noncomputable def der (d : X → Ass K X) : Ass K X →ₗ[K] Ass K X :=
  extend (polyDer d)

end Ass

end KV
