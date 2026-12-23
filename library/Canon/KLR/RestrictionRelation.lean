/-
The relation `[Res]` on the Grothendieck group of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.KLR.GrothendieckRing
import Canon.KLR.ParabolicInduction
import Canon.Lemmas.GradedModule.OuterProduct

/-!
# Restriction `[Res]` on `K₀(R)` as a relation

Let `K₀(R) = ⨁_ν K₀(R(ν))` be the Grothendieck group of the Khovanov–Lauda–Rouquier algebras
over a field, a module over `ℤ[q, q⁻¹]` in which `q` shifts the grading. Restriction of modules
from `R(ν + ν')` to `R(ν) ⊗ R(ν')` relates a class of `K₀(R)` to elements of
`K₀(R) ⊗ K₀(R)`: a finitely generated graded projective module `P` over `R(μ)` is related, for
each splitting `ν + ν' = μ`, to `∑ⱼ q^{sⱼ} [Pⱼ] ⊗ [Qⱼ]` whenever its restriction is isomorphic
to the direct sum of the shifted outer tensor products `(Pⱼ ⊠ Qⱼ){sⱼ}`; the sum over all
splittings is extended to linear combinations of classes.

## Main definitions

* `KLRAlgebra.K0.IsRes c Q y z`: the element `y` of `K₀(R)` and the element `z` of
  `K₀(R) ⊗ K₀(R)` are in the relation `[Res]`.

No map is chosen: that every `y` is related to exactly one `z` is Proposition 2.19 of Khovanov
and Lauda together with the Krull–Schmidt property, and is not part of the definition.
-/

universe u v

open CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped TensorProduct DirectSum

namespace KLRAlgebra

open GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

namespace K0

/-- The relation `[Res]_{ν,ν'}` between a graded module `P` over `R(ν + ν')` and an element `x`
of `K₀(R(ν)) ⊗ K₀(R(ν'))`: there are finitely many finitely generated graded projective modules
`M j` over `R(ν)` and `N j` over `R(ν')` and integers `s j` such that the restriction of `P` to
`R(ν) ⊗ R(ν')` is isomorphic, as a graded module, to the direct sum of the outer tensor products
`M j ⊠ N j` with the grading shifted up by `s j`, and `x = ∑ⱼ q^{s j} [M j] ⊗ [N j]`. -/
def IsResOf (ν ν' : Multiset I) (P : GradedModuleCatB (grading c Q (ν + ν')))
    (x : K₀ c Q ν ⊗[ℤ[T;T⁻¹]] K₀ c Q ν') : Prop :=
  ∃ (m : ℕ) (M : Fin m → GradedModuleCatB (grading c Q ν))
    (N : Fin m → GradedModuleCatB (grading c Q ν')) (s : Fin m → ℤ)
    (hM : ∀ j, isFGProjective (grading c Q ν) (M j))
    (hN : ∀ j, isFGProjective (grading c Q ν') (N j)),
    Nonempty ((parabolicRes c Q ν ν').obj P ≅ ⨁ fun j => (outer (M j) (N j))⟦s j⟧) ∧
    x = ∑ j, (T (s j) : ℤ[T;T⁻¹]) •
      ((GradedK0.of (M j) (hM j) : K₀ c Q ν) ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N j) (hN j) : K₀ c Q ν'))

variable [DecidableEq I]

/-- A graded module `P` over `R(μ)` is totally `[Res]`-related to the element `w` of
`K₀(R) ⊗ K₀(R)`: for every pair `(ν, ν')` with `ν + ν' = μ` there is an element `x (ν, ν')` of
`K₀(R(ν)) ⊗ K₀(R(ν'))` in the relation `[Res]_{ν,ν'}` with `P`, read as a module over
`R(ν + ν')`, and `w` is the sum over these pairs of the images of the `x (ν, ν')` in
`K₀(R) ⊗ K₀(R)` under the inclusions of the summands. -/
def IsTotalRes (μ : Multiset I) (P : GradedModuleCatB (grading c Q μ))
    (w : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) : Prop :=
  ∃ x : ∀ p : Multiset I × Multiset I, K₀ c Q p.1 ⊗[ℤ[T;T⁻¹]] K₀ c Q p.2,
    (∀ (p : Multiset I × Multiset I) (hp : p.1 + p.2 = μ),
      IsResOf c Q p.1 p.2 (hp ▸ P) (x p)) ∧
    w = ∑ p ∈ (Multiset.antidiagonal μ).toFinset,
      TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2) (x p)

/-- The relation `[Res]` between an element `y` of `K₀(R) = ⨁_ν K₀(R(ν))` and an element `z`
of `K₀(R) ⊗ K₀(R)`, for the Khovanov–Lauda–Rouquier algebras `R(ν)` over a field: there are
finitely many finitely generated graded projective modules `P t` over algebras `R(μ t)`,
elements `w t` of `K₀(R) ⊗ K₀(R)` and coefficients `a t` in `ℤ[q, q⁻¹]` such that each `P t`
is totally `[Res]`-related to `w t`, `y = ∑ₜ a t [P t]` with `[P t]` in the summand
`K₀(R(μ t))`, and `z = ∑ₜ a t w t`. Here `P` over `R(μ)` is totally `[Res]`-related to `w` when
for every pair `(ν, ν')` with `ν + ν' = μ` the restriction of `P` to `R(ν) ⊗ R(ν')` is
isomorphic to a finite direct sum of shifted outer tensor products `(Pⱼ ⊠ Qⱼ){sⱼ}` of finitely
generated graded projective modules, and `w` is the sum over these pairs of the elements
`∑ⱼ q^{sⱼ} [Pⱼ] ⊗ [Qⱼ]` of `K₀(R(ν)) ⊗ K₀(R(ν'))`, carried into `K₀(R) ⊗ K₀(R)` by the
inclusions of the summands. It is a relation and no map: nothing says that every `y` is
related to some `z`, or to only one.

See more: khovanov-lauda-i p.35
See more: khovanov-lauda-i p.35
Convention: `ν` runs over the multisets of vertices, `q` is the variable `T` of `ℤ[T;T⁻¹]` and `q^s [M] = [M{s}]`, the grading of `M{s}` being that of `M` shifted up by `s`; the form `c` and the homogeneous matrix `Q` are any, which is wider than the source, whose algebras are those of a graph. -/
def IsRes (y : ⨁ ν, K₀ c Q ν)
    (z : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) : Prop :=
  ∃ (n : ℕ) (μ : Fin n → Multiset I) (P : ∀ t, GradedModuleCatB (grading c Q (μ t)))
    (hP : ∀ t, isFGProjective (grading c Q (μ t)) (P t))
    (w : Fin n → (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) (a : Fin n → ℤ[T;T⁻¹]),
    (∀ t, IsTotalRes c Q (μ t) (P t) (w t)) ∧
    y = ∑ t, a t • DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (μ t)
      (GradedK0.of (P t) (hP t)) ∧
    z = ∑ t, a t • w t

end K0

end KLRAlgebra
