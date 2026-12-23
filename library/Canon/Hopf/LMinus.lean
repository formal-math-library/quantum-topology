/-
The operators `l_V⁻(v ⊗ w)` on the finite-dimensional modules of a quasitriangular Hopf
algebra, and the braided Hopf subalgebra `u` that the corresponding elements span.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.FDRep
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The operators `l_V⁻(v ⊗ w)` and the braided Hopf subalgebra `u`

Let `A` be a Hopf algebra over a field `k` with antipode `S` and with a universal R-matrix
`R = ∑ R'ᵢ ⊗ R''ᵢ`; a ribbon Hopf algebra is one. The finite-dimensional modules of `A` form
a braided category, with braiding `c`, and the dual space of a module `V` is a module `V∨` for
the action `(a w) x = w (S⁻¹ a • x)`, for which the evaluation `V ⊗ V∨ → k` is a homomorphism.

For `v` in `V` and `w` in `V∨` the double braiding `c² = c_{X,V∨} ∘ c_{V∨,X}` on `V∨ ⊗ X`,
followed by the evaluation of `v` against the first factor, is an operator `l_V⁻(v ⊗ w)` on
every finite-dimensional module `X`. It is the action of the element
`∑ ⟨v, R''ⱼ R'ᵢ w⟩ R'ⱼ R''ᵢ` of `A`, and these elements span a subspace `u` of `A`.

The algebra `A` is also a module over itself by the adjoint action `a ▷ x = ∑ a₁ x S(a₂)`, and
with this action, its own product and counit, the comultiplication
`∇x = ∑ (R''ᵢ ▷ x₂) ⊗ R'ᵢ x₁` and the antipode `γ_U(x) = u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, where
`u = ∑ S(R''ᵢ) R'ᵢ` is the Drinfeld element, it is the braided Hopf algebra `U` dual to the
braided Hopf algebra of functions. The braided Hopf subalgebra `u` is the subspace `u` with the
restrictions of these operations.

## Main definitions

* `Hopf.lMinus hR V v w X`: the operator `l_V⁻(v ⊗ w)` on `X`.
* `Hopf.dualBraidedComul R`, `Hopf.dualBraidedAntipode R`: the comultiplication `∇` and the
  antipode `γ_U` of `U`.
* `Hopf.lMinusSpan hR`: the subspace `u` spanned by the elements `l_V⁻(v ⊗ w)`, with the
  restrictions of the operations of `U`.
-/

namespace Hopf

universe u v

open TensorProduct HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The inverse `S⁻¹` of the antipode of a Hopf algebra with a universal R-matrix, as a linear
automorphism; the antipode of such a Hopf algebra is bijective. -/
noncomputable def IsUniversalRMatrix.antipodeSymm (hR : IsUniversalRMatrix k R) : A ≃ₗ[k] A :=
  (LinearEquiv.ofBijective (antipode k) hR.antipode_bijective).symm

/-- The linear form `a ↦ ⟨v, a w⟩` on `A`, for a vector `v` of a module `V` and a linear form
`w` on `V`, where `a` acts on the dual space of `V` by `(a w) x = w (S⁻¹ a • x)`: it sends `a`
to `w (S⁻¹ a • v)`. -/
noncomputable def FDRep.dualCoeff (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : Module.Dual k A :=
  w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ hR.antipodeSymm.toLinearMap

/-- The element `∑ ⟨v, R''ⱼ R'ᵢ w⟩ R'ⱼ R''ᵢ` of `A`, for `R = ∑ R'ᵢ ⊗ R''ᵢ`: the first leg of
the monodromy `R₂₁ R = ∑ R''ⱼ R'ᵢ ⊗ R'ⱼ R''ᵢ` is contracted against the linear form
`a ↦ ⟨v, a w⟩`. -/
noncomputable def lMinusElement (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : A :=
  TensorProduct.lid k A
    ((FDRep.dualCoeff hR V v w).rTensor A (TensorProduct.comm k A A R * R))

/-- The operator `l_V⁻(v ⊗ w)` on a finite-dimensional module `X` of a Hopf algebra `A` with
universal R-matrix `R = ∑ R'ᵢ ⊗ R''ᵢ`, for a finite-dimensional module `V`, a vector `v` of `V`
and a vector `w` of the dual module `V∨`: it sends `x` to `∑ ⟨v, R''ⱼ R'ᵢ w⟩ R'ⱼ R''ᵢ x`, the
sum over `i` and `j`. This is the value of `(ev ⊗ id_X) ∘ (id_V ⊗ c²)` at `v ⊗ w ⊗ x`, where
`c² = c_{X,V∨} ∘ c_{V∨,X}` is the double braiding on `V∨ ⊗ X` and `ev` is the evaluation
`V ⊗ V∨ → k`. For varying `X` these operators are the action of one element of `A`.

Convention: `V∨` is the dual space of `V` on which `a` acts by the transpose of `S⁻¹ a`, the action for which the evaluation `V ⊗ V∨ → k` is a homomorphism; so `⟨v, a w⟩ = w (S⁻¹ a • v)`. `R` is any universal R-matrix: the ribbon element of a ribbon Hopf algebra is not used.

See more: lyubashenko-invariants-mcg p.16 -/
noncomputable def lMinus (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) (X : FDRep k A) : Module.End k X.V :=
  X.ρ (lMinusElement hR V v w)

/-- The linear map `∇` attached to a Hopf algebra `A` and a two-tensor `R = ∑ R'ᵢ ⊗ R''ᵢ`: for
`Δ x = ∑ x₁ ⊗ x₂` it sends `x` to `∑ (R''ᵢ ▷ x₂) ⊗ R'ᵢ x₁`, where `a ▷ y = ∑ a₁ y S(a₂)` is the
adjoint action. For a universal R-matrix `R` it is the comultiplication of the braided Hopf
algebra `U`. -/
noncomputable def dualBraidedComul (R : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  (TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
    TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul

/-- The linear map `γ_U` attached to a Hopf algebra `A` and a two-tensor `R = ∑ R'ᵢ ⊗ R''ᵢ`: it
sends `x` to `u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, where `u = ∑ S(R''ᵢ) R'ᵢ` is the Drinfeld element of `R`.
The sum is the product of the two legs of `(S ⊗ id)((x ⊗ 1) R₂₁)`, and `u⁻¹` is
`Ring.inverse u`, which is `0` when `u` is not invertible. For a universal R-matrix `R` the
element `u` is invertible and `γ_U` is the antipode of the braided Hopf algebra `U`. -/
noncomputable def dualBraidedAntipode (R : A ⊗[k] A) : A →ₗ[k] A :=
  LinearMap.mulLeft k (Ring.inverse (drinfeldElement k R)) ∘ₗ LinearMap.mul' k A ∘ₗ
    (antipode k).rTensor A ∘ₗ LinearMap.mulRight k (TensorProduct.comm k A A R) ∘ₗ
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap

/-- The braided Hopf subalgebra `u` of a Hopf algebra `A` with universal R-matrix
`R = ∑ R'ᵢ ⊗ R''ᵢ` over a field: a subspace of `A` together with five operations on it. The
subspace is the linear span of the elements `l_V⁻(v ⊗ w) = ∑ ⟨v, R''ⱼ R'ᵢ w⟩ R'ⱼ R''ᵢ` of `A`,
over all finite-dimensional modules `V`, all vectors `v` of `V` and all vectors `w` of the dual
module `V∨`; each of these is the element of `A` that acts on every finite-dimensional module as
the operator `l_V⁻(v ⊗ w)`. The operations are the restrictions to this subspace of the
operations of the braided Hopf algebra `U`, which is `A` with, in this order,

* the adjoint action `a ▷ x = ∑ a₁ x S(a₂)` of `A`;
* the product of `A`;
* the comultiplication `∇x = ∑ (R''ᵢ ▷ x₂) ⊗ R'ᵢ x₁`;
* the counit of `A`;
* the antipode `γ_U(x) = u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, where `u = ∑ S(R''ᵢ) R'ᵢ` is the Drinfeld
  element.

The operations take their values in `A` and in `A ⊗ A`: that `u` is stable under them, that it
is finite-dimensional and that it lies in `h₊ h₋` are not part of the definition.

Convention: `R` is any universal R-matrix: no ribbon element is used, since `ν κ⁻¹` is `u⁻¹` in a ribbon Hopf algebra. `V∨` is the dual space of `V` with `a` acting by the transpose of `S⁻¹ a`, so `⟨v, a w⟩ = w (S⁻¹ a • v)`. The operations take values in `A` and `A ⊗ A`; stability of `u` is not asked.

See more: lyubashenko-invariants-mcg p.16
See more: lyubashenko-invariants-mcg p.12 -/
noncomputable def lMinusSpan (hR : IsUniversalRMatrix k R) :
    Σ u : Submodule k A, (A →ₗ[k] u →ₗ[k] A) × (u →ₗ[k] u →ₗ[k] A) × (u →ₗ[k] A ⊗[k] A) ×
      (u →ₗ[k] k) × (u →ₗ[k] A) :=
  ⟨Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      lMinusElement hR V v w = a},
    (adjoint k).compl₂ (Submodule.subtype _),
    (LinearMap.mul k A).domRestrict₁₂ _ _,
    (dualBraidedComul R).domRestrict _,
    (Coalgebra.counit (R := k) (A := A)).domRestrict _,
    (dualBraidedAntipode R).domRestrict _⟩

end Hopf
