/-
The dual Poisson-Lie group of a factorizable Poisson-Lie group, as a subgroup of the double.
-/
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Algebra.Lie.Bialgebra.TangentPair
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Dual Poisson–Lie groups

A factorizable Poisson–Lie group `G` is given by a classical r-matrix `r` in the tensor square of
its Lie algebra `𝔤`.  The dual Lie algebra `𝔤*` then lies in `𝔤 ⊕ 𝔤`, and the dual Poisson–Lie group
`G*` is a subgroup of `G × G` with this Lie algebra.

## Main definitions

* `HopfAlgebra.DualPoissonLieGroup G r`: the dual Poisson–Lie groups of `G` and `r`.
* `HopfAlgebra.DualPoissonLieGroup.orbitComorphism`: the map `G* → G`, `(p, q) ↦ p q⁻¹`, on
  functions.
* `HopfAlgebra.DualPoissonLieGroup.EquivariantAction`: the actions of `𝔤` on `G*` for which this map
  is equivariant for conjugation.
-/

noncomputable section

universe u

open TensorProduct

namespace HopfAlgebra

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- A **dual Poisson–Lie group** `G*` of the factorizable Poisson–Lie group `G` with classical
r-matrix `r`.

The tensor `r` solves the classical Yang–Baxter equation, and `r + r₂₁` is a nondegenerate
symmetric tensor that is invariant under `G`.  Then the linear forms `ξ` on the Lie algebra `𝔤` of
`G` embed in `𝔤 ⊕ 𝔤` by `ξ ↦ (r₊ξ, r₋ξ)`, where `r₊ξ = (ξ ⊗ 1) r` and `r₋ξ = -(1 ⊗ ξ) r`.  The group
`G*` is a closed subgroup of `G × G`, given by its ideal, whose Lie algebra is the image of this
embedding.  It carries a Poisson bracket for which the multiplication is a Poisson map and whose
linear part at the unit is the Lie bracket of `𝔤`, the dual of the Lie algebra of `G*`.

See more: standard; ganev-jordan-safronov p.12
Convention: the source assumes that `𝔤*` integrates to a group; here the group is a closed subgroup of `G × G`, as in its examples, and it need not be connected. -/
structure DualPoissonLieGroup (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) where
  isClassicalYangBaxter : LieAlgebra.IsClassicalYangBaxter R r
  isInvariantPairing : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r)
  isAdInvariant : IsAdInvariant G (r + TensorProduct.comm R _ _ r)
  /-- The ideal of the functions that vanish on `G*`. -/
  ideal : Ideal (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
  [isHopfIdeal : ideal.IsHopfIdeal R]
  lie_iff (X Y : TangentLieAlgebra R G) :
    (∀ f ∈ ideal, ComplementaryLemmas.tangentPair G X Y f = 0) ↔
      ∃ ξ : Module.Dual R (TangentLieAlgebra R G),
        X = TensorProduct.lid R _ (ξ.rTensor _ r) ∧ Y = -TensorProduct.rid R _ (ξ.lTensor _ r)
  /-- The Poisson structure of `G*`. -/
  poisson : PoissonHopfAlgebra R ((FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⧸ ideal)
  /-- The differential `δ f` of a function at the unit is the element of `𝔤` on which `ξ` has the
  value of the tangent vector `(r₊ξ, r₋ξ)` at `f`. -/
  linearPart : ∃ δ : FunctionAlgebra R G ⊗[R] FunctionAlgebra R G →ₗ[R] TangentLieAlgebra R G,
    (∀ (ξ : Module.Dual R (TangentLieAlgebra R G)) f, ξ (δ f) = ComplementaryLemmas.tangentPair G
      (TensorProduct.lid R _ (ξ.rTensor _ r)) (-TensorProduct.rid R _ (ξ.lTensor _ r)) f) ∧
    ∀ f g h, poisson.bracket (Ideal.Quotient.mk ideal f) (Ideal.Quotient.mk ideal g) =
      Ideal.Quotient.mk ideal h → δ h = ⁅δ f, δ g⁆

variable {G} in
def DualPoissonLieGroup.orbitComorphism {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G}
    (D : DualPoissonLieGroup G r) :
    FunctionAlgebra R G →ₐ[R] (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⧸ D.ideal :=
  (Ideal.Quotient.mkₐ R D.ideal).comp
    ((Algebra.TensorProduct.map (AlgHom.id R _) (antipodeAlgHom R _)).comp
      (Bialgebra.comulAlgHom R _))

variable {G} in
structure DualPoissonLieGroup.EquivariantAction
    {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G} (D : DualPoissonLieGroup G r) where
  act : TangentLieAlgebra R G →ₗ[R] Derivation R
    ((FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⧸ D.ideal)
    ((FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⧸ D.ideal)
  act_lie (X Y : TangentLieAlgebra R G)
    (f : (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G) ⧸ D.ideal) :
    act ⁅X, Y⁆ f = -(act X (act Y f) - act Y (act X f))
  intertwine (X : TangentLieAlgebra R G) (h : FunctionAlgebra R G) :
    act X (D.orbitComorphism h) =
      D.orbitComorphism (coactionField conjCoaction (TangentLieAlgebra.toDual R G X) h)

end HopfAlgebra
