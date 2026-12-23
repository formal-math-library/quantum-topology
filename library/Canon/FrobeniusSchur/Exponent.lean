/-
The Frobenius–Schur exponent of a pivotal category.
-/
import Canon.FrobeniusSchur.Indicator

/-!
# The Frobenius–Schur exponent `FSexp(C)`

For a spherical fusion category `C` with simple objects `X_k` of dimensions `d_k`, and the
Frobenius–Schur indicators `ν_n` of Ng and Schauenburg, the Frobenius–Schur exponent `FSexp(C)`
is the smallest positive integer `N` with `ν_N(X_k) = d_k` for every `k`.

## Main definition

* `FrobeniusSchur.fsExp k C`: the Frobenius–Schur exponent of the `k`-linear pivotal category
  `C`, in terms of the indicators `FrobeniusSchur.indicator`.
-/

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The Frobenius–Schur exponent `FSexp(C)` of a `k`-linear pivotal category `C`: the smallest
positive integer `N` such that the `N`-th Frobenius–Schur indicator `ν_N(V)` of every simple
object `V` is the dimension of `V`.  In a spherical fusion category over the complex numbers the
simple objects are the `X_k` of dimensions `d_k`, up to isomorphism, and this is the smallest
positive `N` with `ν_N(X_k) = d_k` for all `k`.

See more: rowell-wang-math-tqc p.39
Convention: defined for every `k`-linear pivotal category, with the equation `ν_N(V) = dim V` read among the endomorphisms of the unit object, as `ν_N(V) • 𝟙 = dim V`, and asked of all simple objects `V`; the exponent is `0` when no positive integer has this property. -/
noncomputable def fsExp : ℕ :=
  sInf {N : ℕ | 0 < N ∧
    ∀ V : C, Simple V → indicator k N V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V}

end FrobeniusSchur
