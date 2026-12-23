/-
A Morse function cuts a surface into elementary cobordisms; the operator of this decomposition
does not depend on the Morse function, and defines a two-dimensional field theory.
-/
import Canon.Bordism.Elementary
import Canon.Bordism.Morse
import Canon.Bordism.TQFT
import Canon.Frobenius.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Commutative Frobenius algebras give two-dimensional field theories

The statement of Moore and Segal (Appendix A.1) that a Morse function `f` on an oriented
cobordism `Σ` cuts it into elementary cobordisms, that the operator `U_{Σ,f}` which a commutative
Frobenius algebra `C` attaches to this decomposition does not depend on `f`, and that `Σ ↦ U_Σ`,
with `C` attached to the circle, is a two-dimensional topological field theory.
-/

open scoped TensorProduct Manifold
open CategoryTheory MonoidalCategory

universe u

namespace BordismB

/-- **Moore–Segal, Appendix A.1.**  Let `C` be a commutative Frobenius algebra over a field `k`.

* Every oriented cobordism `Σ` between closed oriented `1`-manifolds `S₀` and `S₁`, whose
  components are ordered, has an adapted Morse function, and every adapted Morse function `f` on
  `Σ` has a slicing by regular levels `0 = t₀ < t₁ < ⋯ < tₙ = 1`.
* For every slicing, the components of each level `f⁻¹ (tᵢ)` are circles.  If `f` has no critical
  point, `Σ` is a union of cylinders.  If it has one, the numbers of circles of consecutive
  levels differ by one, and each slab `f⁻¹ [tᵢ, tᵢ₊₁]` is an elementary cobordism: it contains
  a single critical point `x`, strictly between its two levels, and it is a union of cylinders
  except for the component of `x`, which is a disc with outgoing boundary if `x` has index `0`,
  a disc with incoming boundary if `x` has index `2`, and a pair of pants with two incoming
  circles or with two outgoing circles if `x` has index `1`.
* The operator `U_{Σ,f} : C^{⊗p} → C^{⊗q}` is the same for any two adapted Morse functions `f₀`,
  `f₁` and any slicings of them (any regular levels and any orderings of the circles of these
  levels).
* The assignment `Σ ↦ U_Σ`, with `C` attached to the circle, is a two-dimensional topological
  field theory: there are a field theory `Z` with values in `k`-vector spaces and, for every
  closed oriented `1`-manifold `S` with an ordering of its `p` components, an isomorphism `τ` of
  `Z S` with `C^{⊗p}`, such that
  - `τ` is compatible with the monoidal structures: at the empty manifold it carries the unit
    `k → Z ∅` of `Z` to the identification of `k` with `C^{⊗0}`, and at a disjoint union
    `S ⊔ S'`, ordered by the components of `S` followed by those of `S'`, it is the tensor
    product of the isomorphisms of `S` and of `S'`, through the identification of `Z S ⊗ Z S'`
    with `Z (S ⊔ S')` which belongs to `Z` and the concatenation
    `C^{⊗p} ⊗ C^{⊗p'} ≅ C^{⊗(p + p')}`;
  - the map `Z Σ` of every cobordism `Σ` corresponds to `U_Σ`.

Catalogue: qt-prop-a-two-dimensional-topological-field-theory-is-equivalent-to
First proved or stated (we believe): Dijkgraaf (1989), A geometrical approach to two-dimensional conformal field theory [original statement]; Sawin (1995), Direct sum decompositions and indecomposable TQFT's [Morse-theoretic proof]; Moore, Segal (2006), D-branes and K-theory in 2D topological field theory [Morse-theoretic proof]. -/
theorem morseOperator_eq_and_exists_tqft (k : Type u) (C : Type u) [Field k] [CommRing C]
    [Algebra k C] [Coalgebra k C] [FrobeniusAlgebra k C] :
    (∀ {S₀ S₁ : ClosedOrientedManifold 1} (W : BordismB S₀ S₁) {p q : ℕ}
        (oin : Fin p ≃ ConnectedComponents S₀.carrier)
        (oout : Fin q ≃ ConnectedComponents S₁.carrier),
        (Nonempty (AdaptedMorseFunction W) ∧
            ∀ f : AdaptedMorseFunction W, Nonempty (f.Slicing oin oout)) ∧
          (∀ (f : AdaptedMorseFunction W) (s : f.Slicing oin oout),
            (∀ i a, Nonempty (s.circle i a ≃ₜ Circle)) ∧
              ((∀ x, ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) →
                IsTrivialBetween W f.toFun 0 1) ∧
              ((∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) →
                ∀ i : Fin s.slabs,
                  (s.count i.succ = s.count i.castSucc + 1 ∨
                    s.count i.succ + 1 = s.count i.castSucc) ∧
                  ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x ∧
                    IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x
                      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x))) ∧
          ∀ (f₀ f₁ : AdaptedMorseFunction W) (s₀ : f₀.Slicing oin oout)
            (s₁ : f₁.Slicing oin oout), morseOperator s₀ k C = morseOperator s₁ k C) ∧
      ∃ (Z : TQFT 1 (ModuleCat.{u} k))
        (τ : ∀ (S : ClosedOrientedManifold 1) (p : ℕ),
          Fin p ≃ ConnectedComponents S.carrier → (Z.obj S ≃ₗ[k] ⨂[k]^p C)),
        (∀ o : Fin 0 ≃ ConnectedComponents (𝟙_ (ClosedOrientedManifold 1)).carrier,
          (τ (𝟙_ (ClosedOrientedManifold 1)) 0 o).toLinearMap ∘ₗ
              (Functor.LaxMonoidal.ε Z.toFunctor).hom =
            (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap) ∧
        (∀ (S S' : ClosedOrientedManifold 1) {p p' : ℕ}
          (o : Fin p ≃ ConnectedComponents S.carrier)
          (o' : Fin p' ≃ ConnectedComponents S'.carrier)
          (o'' : Fin (p + p') ≃ ConnectedComponents (S ⊗ S').carrier),
          (∀ i, o'' (Fin.castAdd p' i) = continuous_inl.connectedComponentsMap (o i)) →
          (∀ j, o'' (Fin.natAdd p j) = continuous_inr.connectedComponentsMap (o' j)) →
          (τ (S ⊗ S') (p + p') o'').toLinearMap ∘ₗ
              (Functor.LaxMonoidal.μ Z.toFunctor S S').hom =
            TensorPower.mulEquiv.toLinearMap ∘ₗ
              TensorProduct.map (τ S p o).toLinearMap (τ S' p' o').toLinearMap) ∧
        ∀ {S₀ S₁ : ClosedOrientedManifold 1} (W : BordismB S₀ S₁) {p q : ℕ}
          (oin : Fin p ≃ ConnectedComponents S₀.carrier)
          (oout : Fin q ≃ ConnectedComponents S₁.carrier) (f : AdaptedMorseFunction W)
          (s : f.Slicing oin oout),
          (τ S₁ q oout).toLinearMap ∘ₗ (Z.map (Hom.mk W)).hom =
            morseOperator s k C ∘ₗ (τ S₀ p oin).toLinearMap := sorry

end BordismB
