/-
The space of a closed one-manifold whose components are `n` circles as a tensor power.
-/
import Canon.Lemmas.Bordism.CirclePermutation
import Canon.Lemmas.Bordism.SurfaceTheory
import Canon.Lemmas.Bordism.TensorPowerIdent

/-!
# The space of `n` circles as a tensor power

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle`.
A closed oriented one-manifold `M` whose components are `n` circles `Σ₁, …, Σₙ` is given with an
orientation-preserving diffeomorphism `φ` from `M` to the disjoint union of `n` standard
circles, which lists the components: `Σᵢ` is the preimage of the `i`-th standard circle.  The
space of `M` is then identified with `H^{⊗n}`, and a diffeomorphism that carries the `i`-th
component of `M` to the `σ i`-th component of `M'` carries the `i`-th tensor factor to the
`σ i`-th place.

## Main definitions and results

* `BordismB.UnitarySurfaceTheory.tensorPowerIdent`: the identification of `H^{⊗n}` with the
  space of `M`.
* `U_tensorPowerIdent_tprod`: it is the identification `tensorPowerEquiv` of the standard
  circles, carried over by `U φ`.
* `U_tensorPowerIdent_of_perm`: diffeomorphisms permute the tensor factors as they permute the
  components.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- The identification of the tensor power `H^{⊗n}` with the space of a closed oriented
one-manifold `M` whose components are `n` circles, listed by an orientation-preserving
diffeomorphism `φ` from `M` to the disjoint union of `n` standard circles: the identification
`tensorPowerEquiv` of `H^{⊗n}` with the space of the standard circles, followed by the inverse of
the map `U φ`. -/
def tensorPowerIdent (n : ℕ) (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ) :
    (⨂[ℂ]^n (T.H circle)) ≃ₗ[ℂ] T.H M :=
  (T.tensorPowerEquiv n).trans (T.U φ hφ).symm.toLinearEquiv

variable {n : ℕ} {M M' : ClosedOrientedManifold 1}

/-- The identification of `H^{⊗n}` with the space of `M`, followed by the map `U φ` of the
listing `φ` of the components of `M`, carries `x₁ ⊗ ⋯ ⊗ xₙ` to the pure tensor of
`x₁, …, xₙ`. -/
theorem U_tensorPowerIdent_tprod
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (x : Fin n → T.H circle) :
    T.U φ hφ (T.tensorPowerIdent n M φ hφ (PiTensorProduct.tprod ℂ x)) = T.pureTensor x := by
  change T.U φ hφ ((T.U φ hφ).symm (T.tensorPowerEquiv n (PiTensorProduct.tprod ℂ x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, T.tensorPowerEquiv_tprod]

/-- **Diffeomorphisms permute the tensor factors as they permute the components.**  Let the
components of `M` and of `M'` be listed by `φ` and `ψ`.  If an orientation-preserving
diffeomorphism `f` from `M` to `M'` carries the `i`-th component of `M` into the `σ i`-th
component of `M'` for every `i`, then its map carries `x₁ ⊗ ⋯ ⊗ xₙ` to the tensor product of
the vectors `x ∘ σ⁻¹`. -/
theorem U_tensorPowerIdent_of_perm
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (ψ : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hψ : M'.orientation.Preserves (BraidRep.tensorPow circle n).orientation ψ)
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) (hf : M.orientation.Preserves M'.orientation f)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i z, ψ (f (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n (σ i)))
    (x : Fin n → T.H circle) :
    T.U f hf (T.tensorPowerIdent n M φ hφ (PiTensorProduct.tprod ℂ x)) =
      T.tensorPowerIdent n M' ψ hψ (PiTensorProduct.tprod ℂ (x ∘ σ.symm)) := by
  have hfψ := preserves_trans hf hψ
  have hg := T.U_pureTensor_of_perm (φ.symm.trans (f.trans ψ))
    (preserves_trans (preserves_symm φ hφ) hfψ) σ h x
  rw [T.U_trans φ.symm (preserves_symm φ hφ) (f.trans ψ) hfψ, T.U_trans f hf ψ hψ] at hg
  refine (T.U ψ hψ).injective ?_
  rw [T.U_tensorPowerIdent_tprod, ← hg]
  refine congrArg (fun v => T.U ψ hψ (T.U f hf v)) ?_
  change (T.U φ hφ).symm (T.tensorPowerEquiv n (PiTensorProduct.tprod ℂ x)) = _
  rw [T.tensorPowerEquiv_tprod, T.U_symm]

end UnitarySurfaceTheory

end BordismB
