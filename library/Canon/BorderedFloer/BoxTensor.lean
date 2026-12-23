/-
The box tensor product of an A-infinity module and a type D structure.
-/
import Canon.BorderedFloer.AInfinityModule
import Canon.BorderedFloer.TypeDStructure
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The box tensor product

The box tensor product of a right A∞ module `M` and a type D structure `N` is spanned by the
pairs of generators in the same idempotent; its differential feeds the iterates `δ_k` of `N` to
the operations of `M`.  It is defined when `M` or `N` is bounded.

## Main definitions

* `BorderedFloer.boxDifferential`: the box tensor product.
* `BorderedFloer.IsChainHomotopyEquivalent`: homotopy equivalence of differential vector spaces.
-/

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- The part of the differential of `M ⊠ N` through `δ_k`, from `(x, y)` to `(x', y')`: the sum
over the paths of length `k` from `y` to `y'` of the coefficient of `x'` in the operation of `M`
on `x` and the coefficients along the path. -/
def boxTerm (M : AInfinityModule D) (N : TypeDStructure D) (k : ℕ)
    (p q : M.Gen × N.Gen) : ZMod 2 :=
  ∑ w : Fin (k + 1) → N.Gen, if w 0 = p.2 ∧ w (Fin.last k) = q.2 then
    M.op (List.ofFn fun j => N.δ (w (Fin.castSucc j)) (w j.succ)) p.1 q.1 else 0

/-- The differential of the box tensor product `M ⊠ N`, as a linear map on the vector space
spanned by the pairs of generators in the same idempotent.

See more: lot-bordered-heegaard-floer p.19
Convention: an infinite sum is read as zero; used where `M` or `N` is bounded, when the sums are finite. -/
noncomputable def boxDifferential (M : AInfinityModule D) (N : TypeDStructure D) :
    ({p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2} →₀ ZMod 2) →ₗ[ZMod 2]
      ({p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2} →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    ∑ᶠ q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2},
      Finsupp.single q (∑ᶠ k : ℕ, boxTerm M N k p.1 q.1)

/-- Two vector spaces over the field with two elements with endomorphisms, read as ungraded
chain complexes, are homotopy equivalent: chain maps in both directions have composites that
differ from the identities by the boundaries of homotopies.

See more: standard textbooks -/
def IsChainHomotopyEquivalent {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] (dV : V →ₗ[ZMod 2] V) (dW : W →ₗ[ZMod 2] W) : Prop :=
  ∃ (f : V →ₗ[ZMod 2] W) (g : W →ₗ[ZMod 2] V) (h : V →ₗ[ZMod 2] V) (k : W →ₗ[ZMod 2] W),
    dW ∘ₗ f = f ∘ₗ dV ∧ dV ∘ₗ g = g ∘ₗ dW ∧
      g ∘ₗ f = LinearMap.id + dV ∘ₗ h + h ∘ₗ dV ∧ f ∘ₗ g = LinearMap.id + dW ∘ₗ k + k ∘ₗ dW

end BorderedFloer
