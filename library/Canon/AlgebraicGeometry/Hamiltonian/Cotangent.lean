/-
The cotangent bundle of an algebraic group as a Hamiltonian algebra.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.AlgebraicGeometry.Hamiltonian.CotangentFunctions

/-!
# The cotangent bundle of a group

In the left-invariant trivialisation the cotangent bundle of `G` is `G × 𝔤*`, with coordinate
ring `ℂ[G] ⊗ Sym 𝔤`, an element of `𝔤` being a linear function on `𝔤*`.  The group `G × G` acts
by `(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)`.

## Main definitions

* `HamiltonianAlgebra.IsCotangentTrivialization T e`: the algebra isomorphism `e` identifies
  `T` with `T*G ≅ G × 𝔤*`.
* `HamiltonianAlgebra.IsCotangent T`: such an isomorphism exists.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace HamiltonianAlgebra

open ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- The isomorphism `e` identifies the Hamiltonian algebra `T` of `G × G` with the cotangent
bundle `T*G ≅ G × 𝔤*` in its left-invariant trivialisation, with the canonical symplectic
structure and the action `(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)`.  With an element `η` of `𝔤` seen
as the function `(g, ν) ↦ ν η`, the bracket has `{f, f'} = 0`, `{η, f} = -η f` and
`{η, η'} = -⁅η, η'⁆`, where `η f` is the left-invariant derivative `(id ⊗ η) (Δ f)`; the comoment
map of the right copy is `η ↦ -η` and that of the left copy sends `ξ` to
`(g, ν) ↦ ⟨Ad*_g ν, ξ⟩ = ν (Ad_{g⁻¹} ξ)`.  Such an isomorphism exists exactly when `T` is `T*G` with
its canonical symplectic form and the action by left and right translations
(`HamiltonianAlgebra.isCotangent_iff_vectorFields`).  Read through the left-invariant vector fields,
it is one exactly when it carries the canonical symplectic form, the translations and moment maps
linear along the fibres: `HamiltonianAlgebra.isCotangentTrivialization_trans_iff`.  Every group has
such a `T`, and only one up to isomorphism (`HamiltonianAlgebra.exists_isCotangent_iff_isomorphic`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: the sign of the canonical symplectic structure is the one for which these comoment maps generate the infinitesimal actions on functions `f ↦ d/dt f(exp(-tξ) x)`; points act on functions by `(g f)(x) = f(g⁻¹ x)`. -/
structure IsCotangentTrivialization
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) : Prop where
  /-- Functions on the group commute. -/
  bracket_base : ∀ f f', T.poisson.bracket (e (baseFunction f)) (e (baseFunction f')) = 0
  /-- A linear function on the fibre differentiates functions on the group. -/
  bracket_fibre_base : ∀ η f, T.poisson.bracket (e (fibreFunction η)) (e (baseFunction f)) =
    -e (baseFunction (TensorProduct.rid ℂ G.functions
      ((PointDerivation.toForm ℂ G.functions η).lTensor G.functions (Coalgebra.comul f))))
  /-- The bracket of linear functions on the fibre is minus the Lie bracket. -/
  bracket_fibre : ∀ η η', T.poisson.bracket (e (fibreFunction η)) (e (fibreFunction η')) =
    -e (fibreFunction ⁅η, η'⁆)
  /-- The left copy translates the group on the left. -/
  act_left_base : ∀ (g : G.Point) f, (T.action (.inl ())).act g (e (baseFunction f)) =
    e (baseFunction (leftShift (pointInv g) f))
  /-- The left copy fixes the fibre coordinates. -/
  act_left_fibre : ∀ (g : G.Point) η, (T.action (.inl ())).act g (e (fibreFunction η)) =
    e (fibreFunction η)
  /-- The right copy translates the group on the right. -/
  act_right_base : ∀ (g : G.Point) f, (T.action (.inr ())).act g (e (baseFunction f)) =
    e (baseFunction (rightShift g f))
  /-- The right copy acts on the fibre coordinates by the adjoint action. -/
  act_right_fibre : ∀ (g : G.Point) η, (T.action (.inr ())).act g (e (fibreFunction η)) =
    e (fibreFunction (PointDerivation.adjoint g η))
  /-- The comoment map of the left copy. -/
  comoment_left : ∀ (g : G.Point) (ξ : G.LieAlg),
    restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ)
  /-- The comoment map of the right copy. -/
  comoment_right : ∀ η : G.LieAlg,
    (T.action (.inr ())).comoment η = -e (fibreFunction η)

/-- The Hamiltonian algebra `T` of `G × G` is the cotangent bundle `T*G`: some isomorphism
identifies it with `G × 𝔤*` with the canonical symplectic structure, the action
`(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)` and the comoment map
`(ξ, η) ↦ ((g, ν) ↦ ⟨Ad*_g ν, ξ⟩ - ν η)`. This is the cotangent bundle with its canonical symplectic
form, on which the two copies of the group act by translations
(`HamiltonianAlgebra.isCotangent_iff_vectorFields`). It is the identity of `G`: the algebras `T` of
this kind are those whose composite with every algebra `X` of `G` and another group is `X`
(`HamiltonianAlgebra.isCotangent_iff_isComposite`).

See more: moore-tachikawa-2d-tqfts-whose p.5 -/
def IsCotangent (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))) :
    Prop :=
  ∃ e, T.IsCotangentTrivialization e

end HamiltonianAlgebra
