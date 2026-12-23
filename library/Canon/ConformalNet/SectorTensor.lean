/-
Tensor products of sectors and of intertwiners.
-/
import Canon.ConformalNet.Dual

/-!
# Tensor products of sectors

Sectors form a symmetric monoidal category under the tensor product of Hilbert spaces: a sector
between two defects and one between two others give a sector between the tensor products of the
defects, and two intertwiners give one between the tensor products of their sectors.

## Main definitions

* `ConformalNet.Sector.IsTensor`: a sector is the tensor product of two sectors.
* `ConformalNet.Sector.IsTensorHom`: an intertwiner is the tensor product of two intertwiners.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}

/-- `L` is the tensor product of the sectors `H` and `K`, by the identification `U` of its space
with the Hilbert tensor product of theirs: every interval, white, black or around one of the two
defect points, acts through an element of the first factor by the action on `H` and through one of
the second factor by the action on `K`.

See more: bdh-conformal-nets-iv p.9
Convention: the products of the nets and of the four defects are given by their identifications with spatial tensor products, none is chosen; the actions are compared on elements of either factor, which generate. -/
def IsTensor (φ : BicolouredNet.TensorProduct τ σ D D' F) (ψ : BicolouredNet.TensorProduct τ σ E E'
    G)
    (H : Sector D E) (K : Sector D' E') (L : Sector F G)
    (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space) : Prop :=
  (∀ J h z v, (∀ x, τ.iso J z = leftFactor _ x →
      U (L.white J h z v) = leftAmp (H.white J h x) (U v)) ∧
    ∀ y, τ.iso J z = rightFactor _ y → U (L.white J h z v) = rightAmp (K.white J h y) (U v)) ∧
  (∀ J h z v, (∀ x, σ.iso J z = leftFactor _ x →
      U (L.black J h z v) = leftAmp (H.black J h x) (U v)) ∧
    ∀ y, σ.iso J z = rightFactor _ y → U (L.black J h z v) = rightAmp (K.black J h y) (U v)) ∧
  (∀ I h z v, (∀ x, φ.iso I z = leftFactor _ x →
      U (L.upper I h z v) = leftAmp (H.upper I h x) (U v)) ∧
    ∀ y, φ.iso I z = rightFactor _ y → U (L.upper I h z v) = rightAmp (K.upper I h y) (U v)) ∧
  ∀ I h z v, (∀ x, ψ.iso I z = leftFactor _ x →
      U (L.lower I h z v) = leftAmp (H.lower I h x) (U v)) ∧
    ∀ y, ψ.iso I z = rightFactor _ y → U (L.lower I h z v) = rightAmp (K.lower I h y) (U v)

/-- The intertwiner `c` is the tensor product of `a` and `b`, through identifications `U` and `U'`
of the spaces of `L` and `L'` with Hilbert tensor products: it sends the vector of `ξ ⊗ η` to that
of `a ξ ⊗ b η`.

See more: bdh-conformal-nets-iv p.9
Convention: the identifications are any isometries, meant for those of `IsTensor`; such vectors have dense span, so at most one intertwiner is the tensor product. -/
def IsTensorHom {H H' : Sector D E} {K K' : Sector D' E'} {L L' : Sector F G}
    (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space)
    (U' : L'.space ≃ₗᵢ[ℂ] HilbertTensor H'.space K'.space)
    (a : Hom H H') (b : Hom K K') (c : Hom L L') : Prop :=
  ∀ ξ η, U' (c.toCLM (U.symm (tensorVector ξ η))) = tensorVector (a.toCLM ξ) (b.toCLM η)

end ConformalNet.Sector
