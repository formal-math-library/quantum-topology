import Canon.AlgebraicGeometry.FlagVariety.RelativePosition
import Canon.AlgebraicGeometry.DModule.Twisted
import Canon.AlgebraicGeometry.DModule.Filtration
import Canon.AlgebraicGeometry.DModule.TwistedLineBundle
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.TwoSidedIdeal.Operations


noncomputable section

open scoped TensorProduct

universe u

namespace LieAlgebra

section Flag

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

def actionAnchor : A ⊗[k] L →ₗ[A] Derivation k A A :=
  (α : L →ₗ[k] Derivation k A A).liftBaseChange A

def actionBracket (s t : A ⊗[k] L) : A ⊗[k] L :=
  ⁅s, t⁆ + LinearMap.rTensor L (actionAnchor α s : A →ₗ[k] A) t -
    LinearMap.rTensor L (actionAnchor α t : A →ₗ[k] A) s

def actionIsotropy : Submodule A (A ⊗[k] L) := LinearMap.ker (actionAnchor α)

def actionIsotropyDerived : Submodule A (A ⊗[k] L) :=
  Submodule.span A {u | ∃ s ∈ actionIsotropy α, ∃ t ∈ actionIsotropy α, ⁅s, t⁆ = u}

namespace ActionEnveloping

open TensorAlgebra in
inductive Rel : TensorAlgebra k (A × L) → TensorAlgebra k (A × L) → Prop
  | mul (a b : A) : Rel (ι k (a, 0) * ι k (b, 0)) (ι k (a * b, 0))
  | one : Rel (ι k (1, 0)) 1
  | lie (x y : L) : Rel (ι k (0, x) * ι k (0, y)) (ι k (0, y) * ι k (0, x) + ι k (0, ⁅x, y⁆))
  | anchor (x : L) (a : A) :
    Rel (ι k (0, x) * ι k (a, 0)) (ι k (a, 0) * ι k (0, x) + ι k (α x a, 0))

end ActionEnveloping

abbrev ActionEnveloping : Type _ := RingQuot (ActionEnveloping.Rel α)

namespace ActionEnveloping

def ofFun : A →ₐ[k] ActionEnveloping α :=
  AlgHom.ofLinearMap
    ((RingQuot.mkAlgHom k (Rel α)).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inl k A L)
    ((RingQuot.mkAlgHom_rel k (Rel.one (α := α))).trans (map_one _))
    fun a b => (RingQuot.mkAlgHom_rel k (Rel.mul (α := α) a b)).symm.trans (map_mul _ _ _)

def ofLie : L →ₗ[k] ActionEnveloping α :=
  (RingQuot.mkAlgHom k (Rel α)).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inr k A L

def ofSection : A ⊗[k] L →ₗ[k] ActionEnveloping α :=
  TensorProduct.lift
    ((LinearMap.mul k (ActionEnveloping α)).compl₁₂ (ofFun α).toLinearMap (ofLie α))

def isotropyIdeal : TwoSidedIdeal (ActionEnveloping α) :=
  TwoSidedIdeal.span (ofSection α '' (actionIsotropy α : Set (A ⊗[k] L)))

def derivedIsotropyIdeal : TwoSidedIdeal (ActionEnveloping α) :=
  TwoSidedIdeal.span (ofSection α '' (actionIsotropyDerived α : Set (A ⊗[k] L)))

end ActionEnveloping

abbrev CartanDiffOp : Type _ :=
  RingQuot fun x y : ActionEnveloping α => x - y ∈ ActionEnveloping.derivedIsotropyIdeal α

end Flag

variable {k A L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

abbrev TwistedDiffOpAt (α : L →ₗ⁅k⁆ Derivation k A A) (η : abstractCartan k L →ₗ[k] A ⊗[k] L)
    (l : Module.Dual k (abstractCartan k L)) : Type _ :=
  RingQuot fun x y : CartanDiffOp α => ∃ h, x = RingQuot.mkAlgHom k _
    (ActionEnveloping.ofSection α (η h)) ∧ y = algebraMap k _ ((l + abstractRho k L) h)

end LieAlgebra

namespace Algebra

def AlmostPolynomial.IsPolynomial {R A Λ M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module A M] [Module.Projective A M]
    [Module.Finite A M] (P : AlmostPolynomial R A Λ M) : Prop :=
  ∃ e : Λ ≃+* SymmetricAlgebra A M, (∀ a, e (P.ι a) = algebraMap A _ a) ∧
    ∀ n x, x ∈ P.F n ↔ e x ∈ ⨆ i ≤ n, LinearMap.range (SymmetricAlgebra.ι A M) ^ i

attribute [local instance 100] LieRing.ofAssociativeRing

open HopfAlgebra in
/-- A homogeneous twisted ring of differential operators `(D, γ, α)` on the affine variety
`X = Spec A` on which the affine algebraic group `G = Spec H` over a field `k` acts: `D` is a ring
`Λ` of twisted differential operators on `X`, `γ` is an algebraic action of `G` on `D` and
`α : U(𝔤) → D` is a map of algebras, such that

* the product of `D` and the inclusion of the functions into `D` are equivariant;
* the derivative of `γ` along `ξ ∈ 𝔤` is the commutator with `α ξ`;
* `α` is equivariant for the adjoint action of `G` on `𝔤`.

An algebraic action of `G` is a right comodule over `H`; the action on `X` is the comodule `ρ` of
functions. The source takes `X` homogeneous, `G` connected and `k` algebraically closed of
characteristic zero, which the definition does not need, and sheaves on `X` of any kind.

See more: Miličić, *Localization and representation theory of reductive Lie groups*, §2,
unnumbered (p. 10). -/
structure HomogeneousTwistedDiffOp {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [FiniteType k H] {A : Type*} (Λ : Type*) [CommRing A] [Algebra k A] [Ring Λ] [Algebra k Λ]
    [Module.Projective A (Derivation k A A)] [Module.Finite A (Derivation k A A)]
    (ρ : RightComodule k H A) extends TwistedDiffOp k A Λ where
  /-- The action of `G` on `D`. -/
  γ : RightComodule k H Λ
  /-- The product of `D` is equivariant. -/
  isAlgebraCoaction_γ : γ.IsAlgebraCoaction
  /-- The inclusion of the functions is equivariant. -/
  isEquivariant_ι : ρ.IsEquivariant γ ι.toLinearMap
  /-- The map `U(𝔤) → D`. -/
  α : UniversalEnvelopingAlgebra k (PointDerivation k H) →ₐ[k] Λ
  /-- The derivative of the action of `G` on `D` is the commutator with `α`. -/
  lieAction_γ (ξ : PointDerivation k H) (T : Λ) :
    γ.lieAction ξ T = ⁅α (UniversalEnvelopingAlgebra.ι k ξ), T⁆
  /-- The map `α` is equivariant on `𝔤`, and so on `U(𝔤)`. -/
  coact_α (ξ : PointDerivation k H) : γ.coact (α (UniversalEnvelopingAlgebra.ι k ξ)) =
    (α.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι k).toLinearMap).rTensor H
      ((adjointComodule k H).coact ξ)

end Algebra
