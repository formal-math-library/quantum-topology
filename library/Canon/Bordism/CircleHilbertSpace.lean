/-
The Hilbert space of the circle of a unitary topological quantum field theory in two dimensions.
-/
import Canon.Lemmas.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.CircleListing

/-!
# The Hilbert space of the circle

Let `T` be a unitary topological quantum field theory in two dimensions.  The maps `U f` of the
orientation-preserving diffeomorphisms `f` between two circles all agree, so the spaces of all
circles are identified with one Hilbert space `H`, the space `T.H circle` of the standard circle.
The circle with the opposite orientation is a circle too, and through these identifications the
forms `(·, ·)_Σ` and the maps `y ↦ y*` of the theory become a symmetric bilinear form and a
conjugate-linear involution of `H`.  The space of a closed one-manifold with `n` circles as
components is the tensor power `H^{⊗n}`, on which the diffeomorphisms that permute the components
permute the factors.

## Main definition

* `BordismB.UnitarySurfaceTheory.circleSpace`: the identifications of the spaces of the circles
  with the Hilbert space of the circle of a unitary topological quantum field theory in two
  dimensions and of the spaces of the closed one-manifolds with `n` circles as components with
  its `n`-th tensor power, its symmetric bilinear form and its conjugate-linear involution, with
  the relation `(x, y*) = ⟨x, y⟩` between them.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

/-- The **Hilbert space `H` of the circle** of a unitary topological quantum field theory `T`
in two dimensions: the identifications of the spaces of all circles with `H` and of the space of
every closed one-manifold with `n` circles as components with `H^{⊗n}`, its inner product, its
symmetric bilinear form `(·, ·)` and its conjugate-linear involution `x ↦ x*`.

The space is `T.H circle`, the space of the standard circle, with the inner product of the
theory.  A circle is a connected closed oriented one-manifold `Σ`; its space is identified with
`H` by the map `U(Σ, S¹)`, the map `U f` of any orientation-preserving diffeomorphism `f` from
`Σ` to the standard circle, all of which have the same map.  A closed oriented one-manifold `M`
whose components are the circles `Σ₁, …, Σₙ` is given with an orientation-preserving
diffeomorphism `φ` from `M` to the disjoint union of `n` standard circles, `Σᵢ` being the
preimage of the `i`-th of them; the space of `M` is identified with the tensor power `H^{⊗n}` by
the map `U φ` and the isomorphisms `tensor` and `unit` of the theory, which make
`x₁ ⊗ ⋯ ⊗ xₙ` the vector `pureTensor x` of the space of the standard circles.  The standard
circle with the opposite orientation is a circle, identified with the standard circle by the
complex conjugation `c`.  Through this identification the form of the theory on `H_Σ × H_Σ̄`,
for `Σ` the standard circle, becomes the form `(x, y) = (x, U_c y)_Σ` on `H`, and the map
`y ↦ y*` of the theory from `H_Σ` to `H_Σ̄` becomes the map `y ↦ U_c⁻¹ (y*)` of `H`.

The value is made of the identifications `H_Σ ≃ H`, the identifications of `H^{⊗n}` with the
spaces of the manifolds `M`, this form and this map, a conjugate-linear map of `H`, together
with the facts that make them the structure of the source: the identification of `Σ` is the map
`U f` of every `f` as above, so that the identifications turn the map of every
orientation-preserving diffeomorphism between circles into the identity of `H`; a diffeomorphism
from `M` to `M'` that carries the `i`-th component of `M` to the `σ i`-th component of `M'`, for
a permutation `σ`, acts on `H^{⊗n}` by carrying the `i`-th factor to the `σ i`-th place; the
form is symmetric, the map is an involution, and `(x, y*) = ⟨x, y⟩`.

See more: durhuus-jonsson-unitary-2d-tft p.5
See more: durhuus-jonsson-unitary-2d-tft p.3
See more: durhuus-jonsson-unitary-2d-tft p.5
Convention: `H` is the space `T.H circle` of the standard circle `S¹ ⊂ ℂ`, and a circle is a connected closed oriented one-manifold; a closed one-manifold with components `Σ₁, …, Σₙ` is a closed oriented one-manifold with an orientation-preserving diffeomorphism `φ` onto `S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))`, `Σᵢ` being the preimage of the `i`-th circle `circleIncl n i`; the standard circle with the opposite orientation is identified with `S¹` by the complex conjugation `z ↦ z⁻¹`, an orientation-preserving diffeomorphism from `S¹` to its reverse; `⟨x, y⟩`, linear in `x`, is Mathlib's `inner ℂ y x`. -/
def circleSpace (T : UnitarySurfaceTheory) :
    {p : ((∀ (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier], T.H M ≃ₗᵢ[ℂ] T.H circle) ×
          (∀ (n : ℕ) (M : ClosedOrientedManifold 1)
            (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier),
            M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ →
            ((⨂[ℂ]^n (T.H circle)) ≃ₗ[ℂ] T.H M))) ×
        (T.H circle →ₗ[ℂ] T.H circle →ₗ[ℂ] ℂ) × (T.H circle →ₛₗ[starRingEnd ℂ] T.H circle) //
      (∀ (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier]
          (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
          (hf : M.orientation.Preserves circle.orientation f) (x : T.H M),
          p.1.1 M x = T.U f hf x) ∧
        (∀ (M N : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
          (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
          (x : T.H M), p.1.1 N (T.U f hf x) = p.1.1 M x) ∧
        (∀ (n : ℕ) (M : ClosedOrientedManifold 1)
          (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
          (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
          (x : Fin n → T.H circle),
          T.U φ hφ (p.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x)) = T.pureTensor x) ∧
        (∀ (n : ℕ) (M M' : ClosedOrientedManifold 1)
          (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
          (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
          (ψ : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
          (hψ : M'.orientation.Preserves (BraidRep.tensorPow circle n).orientation ψ)
          (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
          (hf : M.orientation.Preserves M'.orientation f) (σ : Equiv.Perm (Fin n)),
          (∀ i z, ψ (f (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n (σ i))) →
          ∀ x : Fin n → T.H circle, T.U f hf (p.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x)) =
            p.1.2 n M' ψ hψ (PiTensorProduct.tprod ℂ (x ∘ σ.symm))) ∧
        (∀ x y, p.2.1 x y = p.2.1 y x) ∧ (∀ x, p.2.2 (p.2.2 x) = x) ∧
        ∀ x y, p.2.1 x (p.2.2 y) = inner ℂ y x} :=
  ⟨((fun M _ => T.circleIdent M, T.tensorPowerIdent), T.circleForm,
      { toFun := T.circleStar
        map_add' := T.circleStar_add
        map_smul' := T.circleStar_smul }),
    fun _ _ => T.circleIdent_eq, fun _ _ _ _ => T.circleIdent_U,
    fun _ _ => T.U_tensorPowerIdent_tprod, fun _ _ _ => T.U_tensorPowerIdent_of_perm,
    T.circleForm_symm, T.circleStar_circleStar, T.circleForm_circleStar⟩

end UnitarySurfaceTheory

end BordismB
