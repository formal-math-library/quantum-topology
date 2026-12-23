import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Basic

/-!
# Frobenius lifts

A Frobenius lift of a `p`-cyclotomic spectrum factors its Frobenius map `X ⟶ X^{tC_p}` through the
homotopy fixed points `X^{hC_p}`.
-/

universe u

open CategoryTheory MonoidalClosed Simplicial

noncomputable section

namespace SSet

variable {C : QCat.{u}} {B : SSet.{u}} {ι : Type} {f : ι → (B ⟶ B)}
  {τ : ∀ i, ResidualTate C (f i)}

/-- A *Frobenius lift* of the Frobenius map `φ_i : X ⟶ X^{tC_p}`: an equivariant map
`φ̃ : X ⟶ X^{hC_p}` with a homotopy `can ∘ φ̃ ≃ φ_i`, where `X^{hC_p}` is `f_* X` and
`can : X^{hC_p} ⟶ X^{tC_p}` is the canonical map. The book defines it for a `p`-cyclotomic spectrum
`X : PCyclotomicSpectrum p τ`, where all maps are `C_{p^∞}`-equivariant. For a cyclotomic spectrum
`X : CyclotomicSpectrum T τ` and a prime `p`, the maps are equivariant for the circle, whose
classifying space `T.B` is that of the topological group.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 121, prose.
Catalogue: ht-def-frobenius-lift. -/
structure FrobeniusLift (X : FrobeniusSpectrum τ) (i : ι) where
  /-- `φ̃ : X ⟶ X^{hC_p}`. -/
  lift : Edge X.obj ((τ i).push.pushRight.hom.app _ X.obj)
  /-- The homotopy `can ∘ φ̃ ≃ φ_i`, a 2-simplex. -/
  homotopy : (localSystems B C).obj _⦋2⦌
  homotopy_lift : faceOf 2 homotopy = lift.edge
  homotopy_can : faceOf 0 homotopy = (evalAt _ X.obj).app _ (τ i).can
  homotopy_frob : faceOf 1 homotopy = (X.frob i).edge

end SSet
