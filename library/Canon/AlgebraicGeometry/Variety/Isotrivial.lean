import Canon.AlgebraicGeometry.Variety.WeilRestriction
import Canon.AlgebraicGeometry.Frobenius.Absolute
import Canon.AlgebraicGeometry.Variety.Zariski
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.EssentialFiniteness

universe u

open CategoryTheory Limits

/-- A function field with field of constants `k`: a field extension `K / k` of the form
`K = k(V)` for an integral `k`-variety `V` with `k` algebraically closed in `K`; equivalently `K`
is finitely generated over `k` as a field and every element of `K` algebraic over `k` lies in
`k`. Transcendence degree `0` is allowed (`K = k`, `V = Spec k`).

Original citation: Poonen, Rational Points on Varieties, §9.5.
See more: Poonen and Pop, First-order definitions in function fields over anti-Mordellic fields,
arXiv:math/0602541, Definitions 1.2–1.3; Wikipedia, Algebraic function field.
Catalogue: nt-def-function-field. -/
class Algebra.IsFunctionFieldWithConstants (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop
    extends Algebra.EssFiniteType k K where
  /-- `k` is algebraically closed in `K`: the field of constants of `K / k` is `k`. -/
  algebraicClosure_eq_bot : algebraicClosure k K = ⊥

namespace AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- A `K`-scheme `f : X ⟶ Spec K`, for a function field `K` with field of constants `k`, is
constant (split) if `X ≅ Y_K = Y ×_k K` over `K` for some `k`-variety `Y`, i.e. `X` has a model
over the constant field `k` that is a `k`-variety.

Original citation: Poonen, Rational Points on Varieties, §9.5.
See more: Bhatnagar, Projective varieties covered by isotrivial families, arXiv:1110.5661, Definition
1.1 with S = Spec K.
Catalogue: nt-def-constant-variety. -/
def IsConstantVariety (k : Type u) [Field k] [Algebra k K] (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ m : Scheme.Model k f, IsVariety m.f₀

/-- A `K`-scheme `f : X ⟶ Spec K`, for a function field `K` with field of constants `k`, is
isotrivial if for some finite extension `K' / K` the base change `X_{K'} = X ×_K K'` is constant
over the field of constants of `K'` (the algebraic closure of `k` in `K'`). The extension `K'`
ranges over the finite subextensions of `AlgebraicClosure K`; `K' = K` is allowed.

Original citation: Poonen, Rational Points on Varieties, §9.5.
See more: Gasbarri, On some differences between number fields and function fields, arXiv:1606.06517,
§2; Bhatnagar, Projective varieties covered by isotrivial families, arXiv:1110.5661, Definition 1.1.
Catalogue: nt-def-isotrivial-variety. -/
def IsIsotrivialVariety (k : Type u) [Field k] [Algebra k K] (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ K' : IntermediateField K (AlgebraicClosure K), FiniteDimensional K K' ∧
    IsConstantVariety (algebraicClosure k K')
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

end AlgebraicGeometry
