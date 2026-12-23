/-
The elementary operators of the pieces of a Morse decomposition of a two-dimensional cobordism.
-/
import Canon.Bordism.Morse

/-!
# The operators of the pieces of a Morse decomposition

A Morse function on an oriented cobordism `Σ` between closed oriented one-manifolds, together
with regular levels `0 = t₀ < t₁ < ⋯ < tₙ = 1` that separate its critical values, cuts `Σ` into
the pieces `Σᵢ = f⁻¹ [tᵢ₋₁, tᵢ]`: this is a slicing, `BordismB.AdaptedMorseFunction.Slicing`.
Each piece is a union of cylinders and at most one disc or pair of pants.  For a commutative
Frobenius algebra `C`, a piece whose lower level has `m` circles and whose upper level has `m'`
circles gives a linear map `C^{⊗m} → C^{⊗m'}`, and the operator of the whole cobordism is the
composite of these maps.

## Main definition

* `BordismB.AdaptedMorseFunction.Slicing.slabOperator s k C i`: the operator of the `i`-th piece
  of the slicing `s`.
-/

namespace BordismB.AdaptedMorseFunction.Slicing

open scoped Manifold ContDiff TensorProduct

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- The **operator of a piece of a Morse decomposition**, `U_{Σᵢ} : C^{⊗m} → C^{⊗m'}`, for the
`i`-th piece `Σᵢ = f⁻¹ [tᵢ, tᵢ₊₁]` of a slicing `s` of a Morse function `f` on a two-dimensional
cobordism and a commutative Frobenius algebra `C`.  Here `m` and `m'` are the numbers of circles
of the levels `tᵢ` and `tᵢ₊₁`, and the tensor factors follow the enumerations of these circles
that the slicing carries.  The operator is read off the connected components of the piece.  On a
pure tensor, the entries of the incoming circles of a component are multiplied, and the product
goes to the outgoing circles of that component: through the trace `ε` when it has none, as it is
when it has one, and multiplied into the copairing `∑ φⱼ ⊗ φʲ` when it has two, the first factor
at the outgoing circle that comes first.  So a cylinder gives the identity of `C` between the
factors of its two circles, a disc that opens a circle gives the unit `1`, a disc that closes a
circle gives `ε`, a pair of pants that joins two circles gives the product, and a pair of pants
that splits a circle gives `φ ↦ ∑ φ φⱼ ⊗ φʲ`.

See more: moore-segal-dbranes-ktheory-2d-tft p.68
See more: moore-segal-dbranes-ktheory-2d-tft p.69
See more: moore-segal-dbranes-ktheory-2d-tft p.68 ; moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the Morse decomposition is the slicing `s`, with its levels and its enumerations of the circles of every level; when the function has no critical point it has the single piece `Σ`; the ground ring may be any commutative semiring, a field being a case; the pattern of a piece is given to `morseOperator.cospan`, whose formula covers any number of circles in a component, and the pieces of a slicing only have the components listed above. -/
noncomputable def slabOperator (s : f.Slicing oin oout) (k : Type*) (C : Type*) [CommSemiring k]
    [CommSemiring C] [Algebra k C] [Coalgebra k C] [FrobeniusAlgebra k C] (i : Fin s.slabs) :
    ⨂[k]^(s.count i.castSucc) C →ₗ[k] ⨂[k]^(s.count i.succ) C :=
  morseOperator.cospan k C (s.incoming i) (s.outgoing i)

end BordismB.AdaptedMorseFunction.Slicing
