/-
Multiplicative moment maps for Poisson varieties over a factorizable Poisson-Lie group, in the
language of coordinate rings.
-/
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Algebra.Lie.Bialgebra.RMatrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Multiplicative moment maps

Let `G` be an affine group scheme over a commutative ring `R`, given by its commutative Hopf
algebra of functions `O(G)`, with Lie algebra `𝔤` (`HopfAlgebra.TangentLieAlgebra R G`, the
tangent vectors at the unit).  A tangent vector `x` gives a right-invariant and a left-invariant
vector field on `G`, the derivations `x^R = (x ⊗ id) ∘ Δ` and `x^L = (id ⊗ x) ∘ Δ` of `O(G)`.

A *factorizable* Poisson-Lie structure on `G` (Ganev, Jordan, Safronov, Section 2.1) comes from
a nondegenerate `Ad`-invariant symmetric element `c` of `𝔤 ⊗ 𝔤` and a classical twist `t` of `c`:
its Poisson bivector is `t^L - t^R`.  The element `r = t + c` embeds the dual `𝔤*` into `𝔤 ⊕ 𝔤` by
`ξ ↦ ((ξ ⊗ id) r, -(id ⊗ ξ) r)`, and `𝔤 ⊕ 𝔤` acts on `G` through left and right translations;
the resulting vector fields `ã(ξ) = r₊(ξ)^R - r₋(ξ)^L` on `G` are the dressing action of `𝔤*`
(`HopfAlgebra.PoissonGVariety.IsMomentMap.dressing`).

For an affine Poisson `G`-variety `X`, with ring of functions `A`, a `G`-equivariant map
`μ : X → G` (for the conjugation action of `G` on itself) is a moment map when

`{μ(h), a} = ∑ i, μ(ã(eⁱ).h) · (e_i.a)` for all `h` in `O(G)` and `a` in `A`,

where `e_i` is a basis of `𝔤` with dual basis `eⁱ`, `μ(h)` is the pullback of `h` and `e_i.a` is
the infinitesimal action of `e_i` on `a`.

## Main definitions

* `HopfAlgebra.IsFactorizablePoissonGroup G P c t`: the Poisson-Lie structure `P` on `G` is the
  factorizable one of the invariant element `c` and its classical twist `t`.
* `HopfAlgebra.PoissonGVariety.IsMomentMap.dressing c t ξ`: the vector field on `G` of the
  dressing action of the linear form `ξ`.
* `HopfAlgebra.PoissonGVariety.IsMomentMap X c t μ`: the map `μ` is a moment map for the Poisson
  `G`-variety `X`.
-/

universe u w

open TensorProduct

namespace HopfAlgebra

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- The Poisson-Lie structure `P` on the group `G` is the *factorizable* one attached to the
elements `c` and `t` of `𝔤 ⊗ 𝔤`: `c` is a nondegenerate symmetric invariant element, invariant
also under the adjoint action of the group, `t` is a classical twist of `c`, that is an
antisymmetric element with `½[t, t] = -φ` for the trivector `φ = [c₁₂, c₁₃]` (so that `r = t + c`
solves the classical Yang-Baxter equation), and the Poisson bracket of `P` is the one of the
bivector `t^L - t^R`. -/
def IsFactorizablePoissonGroup (P : PoissonGroup R G)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : Prop :=
  LieAlgebra.IsClassicalTwist R c t ∧ IsAdInvariant G c ∧
    P.bracket = sklyaninBracket R G t

variable {G}

/-- The vector field on `G` by which the linear form `ξ` on `𝔤` acts in the dressing action of
the factorizable structure of `c` and `t`.  With `r = t + c`, `r₊(ξ) = (ξ ⊗ id) r` and
`r₋(ξ) = -(id ⊗ ξ) r`, the pair `(r₊(ξ), r₋(ξ))` of `𝔤 ⊕ 𝔤` acts on `G` through left and right
translations, `h ↦ r₊(ξ) h - h r₋(ξ)`: the field is the right-invariant vector field of `r₊(ξ)`
minus the left-invariant vector field of `r₋(ξ)`. -/
noncomputable def PoissonGVariety.IsMomentMap.dressing
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (ξ : Module.Dual R (TangentLieAlgebra R G)) : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G :=
  let r := t + c
  rightInvariantField G (TensorProduct.lid R _ (ξ.rTensor _ r)) -
    leftInvariantField G (-TensorProduct.rid R _ (ξ.lTensor _ r))

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Multiplicative moment map** (Ganev, Jordan, Safronov, Definition 2.5).  Let `G` be an
affine group scheme with Lie algebra `𝔤`, free of finite rank, and with the factorizable
Poisson-Lie structure `P` of an invariant element `c` and a classical twist `t`
(`IsFactorizablePoissonGroup`), and let `X` be an affine Poisson `G`-variety with ring of
functions `A`.  A map `μ : X → G`, given by its pullback `μ : O(G) → A`, is a *moment map* when

* it is `G`-equivariant for the conjugation action of `G` on itself, and
* for every function `h` on `G` and every `a` in `A`,
  `{μ(h), a} = ∑ i, μ(ã(eⁱ).h) · (e_i.a)`,

where `e_i` is a basis of `𝔤`, `eⁱ` the dual basis, `ã(ξ)` the vector field on `G` of the
dressing action of the linear form `ξ` for `r = t + c` (`IsMomentMap.dressing`), and `e_i.a` the
infinitesimal action of `e_i` on `a`.  The variety `X` with such a `μ` is then a Hamiltonian
`G`-Poisson variety.

See more: ganev-jordan-safronov p.12
See more: ganev-jordan-safronov p.11; ganev-jordan-safronov p.12
Convention: `G` is an affine group scheme over a commutative ring whose Lie algebra is free of finite rank, given by its Hopf algebra, and `X` is the spectrum of any commutative algebra; the dressing field of `ξ` is `((ξ ⊗ id) r)^R + ((id ⊗ ξ) r)^L` for `r = t + c`, where `x^R = (x ⊗ id) ∘ Δ` is the right-invariant and `x^L = (id ⊗ x) ∘ Δ` the left-invariant vector field of `x`; the infinitesimal action is `x.a = (x ⊗ id) (ρ a)` for the coaction `ρ`, the derivative of `p ↦ a (exp (s x) · p)`; with these signs, which the source leaves to the definition of the embedding of `𝔤*` into `𝔤 ⊕ 𝔤` and of the two actions, the identity map of `G` under conjugation is a moment map of `(c, t)` for the bivector `∑ c^{ab} e_a^L ∧ e_b^R - t^{ad}`, so the bivector `∑ c^{ab} e_a^R ∧ e_b^L - t^{ad}` printed in the source is that of the structure `(-c, t)`, which has the same Poisson-Lie group, and a moment map of `(c, t)` is a Poisson morphism to the former; the basis is the one chosen by `Module.Free.chooseBasis`, and the sum does not depend on it. -/
def PoissonGVariety.IsMomentMap [Module.Free R (TangentLieAlgebra R G)]
    [Module.Finite R (TangentLieAlgebra R G)] {P : PoissonGroup R G} (X : PoissonGVariety G A P)
    (c t : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G)
    (μ : FunctionAlgebra R G →ₐ[R] A) : Prop :=
  IsFactorizablePoissonGroup G P c t ∧
    X.coaction.toLinearMap ∘ₗ μ.toLinearMap = μ.toLinearMap.lTensor _ ∘ₗ conjCoaction ∧
    ∀ (h : FunctionAlgebra R G) (a : A), X.bracket (μ h) a =
      ∑ i, μ (IsMomentMap.dressing c t
          ((Module.Free.chooseBasis R (TangentLieAlgebra R G)).coord i) h) *
        X.toGVariety.action (Module.Free.chooseBasis R (TangentLieAlgebra R G) i) a

end HopfAlgebra
