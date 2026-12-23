/-
2-morphisms of the signature bordism bicategory named by their bordism and their weights.
-/
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.ClosedUpMap
import Canon.Lemmas.BordismPresentation.Signature.Unique

/-!
# Cells named by bordism and weights

Two representatives are compared by the signatures of corresponding open and closed parts of
their bounding 4-manifolds.  Where equal signatures make the classes equal, a 2-morphism of
signature weight zero is determined by its class of bordisms.

## Main definitions

* `BordismPresentation.Signature.SameSignatures`: corresponding parts have equal signatures.
* `BordismPresentation.Signature.WeightsDetermine A B`: equal signatures give equal classes.

## Main results

* `BordismPresentation.Signature.WeightsDetermine.mk_eq_mk`: from a diffeomorphism of the
  bordisms alone.
* `BordismPresentation.Signature.WeightsDetermine.eq_of_hasZeroSignature`: a 2-morphism of weight
  zero is determined by its class of bordisms.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B : Obj}

/-- Open and closed parts of the bounding 4-manifolds of `x` and `y` which meet the closed-up
3-manifolds in sets corresponding under `φ` have equal signatures. -/
def SameSignatures {f g : Hom A B} (x y : TwoHom f g)
    (φ : x.closed.carrier → y.closed.carrier) : Prop :=
  ∀ (U : Opens x.bounding.carrier) (U' : Opens y.bounding.carrier),
    IsClosed (U : Set x.bounding.carrier) → IsClosed (U' : Set y.bounding.carrier) →
    (∀ p, p ∈ x.bounding.boundaryPart U ↔ φ p ∈ y.bounding.boundaryPart U') →
    ∀ s, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) s ↔
      Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U') s

/-- Bounding 4-manifolds of weight zero have the same signatures, whatever the correspondence of
their boundaries. -/
theorem sameSignatures_of_hasZeroSignature {f g : Hom A B} {x y : TwoHom f g}
    (hx : x.bounding.HasZeroSignature) (hy : y.bounding.HasZeroSignature)
    (φ : x.closed.carrier → y.closed.carrier) : SameSignatures x y φ := by
  intro U U' hU hU' _ s
  constructor
  · intro h
    obtain rfl : s = 0 := x.bounding.isSignature_restrictOpens_unique U hU h (hx U hU)
    exact hy U' hU'
  · intro h
    obtain rfl : s = 0 := y.bounding.isSignature_restrictOpens_unique U' hU' h (hy U' hU')
    exact hx U hU

/-- The signatures determine the 2-morphisms from `A` to `B` over given bordisms: representatives
with diffeomorphic bordisms and closed-up 3-manifolds whose bounding 4-manifolds have equal
signatures are of one class. -/
def WeightsDetermine (A B : Obj) : Prop :=
  ∀ {f g : Hom A B} (x y : TwoHom f g)
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier)
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.closed.carrier),
    (x.bordism.orientation.Preserves y.bordism.orientation ψ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.sourceCollar p) = y.bordism.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.targetCollar p) = y.bordism.targetCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.inCollar p) = y.bordism.inCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.outCollar p) = y.bordism.outCollar p) →
    (x.closed.orientation.Preserves y.closed.orientation φ ∧
      (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) ∧
      (∀ p, φ (x.inclSource p) = y.inclSource p) ∧ (∀ p, φ (x.inclIn p) = y.inclIn p) ∧
      (∀ p, φ (x.inclOut p) = y.inclOut p) ∧ ∀ p, φ (x.inclTarget p) = y.inclTarget p) →
    SameSignatures x y φ → TwoClass.mk x = TwoClass.mk y

/-- Where signatures determine the classes, a diffeomorphism of the bordisms which respects the
collars gives equality of classes as soon as the signatures agree along every extension of it to
the closed-up 3-manifolds. -/
theorem WeightsDetermine.mk_eq_mk (hdet : WeightsDetermine A B) {f g : Hom A B}
    {x y : TwoHom f g}
    (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier)
    (hψ : x.bordism.orientation.Preserves y.bordism.orientation ψ) {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
      ψ (x.bordism.sourceCollar p) = y.bordism.sourceCollar p)
    (htgt : ∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
      ψ (x.bordism.targetCollar p) = y.bordism.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ψ (x.bordism.inCollar p) = y.bordism.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ψ (x.bordism.outCollar p) = y.bordism.outCollar p)
    (hsig : ∀ φ : x.closed.carrier → y.closed.carrier,
      (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) → SameSignatures x y φ) :
    TwoClass.mk x = TwoClass.mk y := by
  obtain ⟨φ, hφ, hX, hS, hI, hO, hT⟩ :=
    x.isClosedUp.exists_diffeomorph y.isClosedUp ψ hψ hε hsrc htgt hin hout
  exact hdet x y ψ φ ⟨hψ, ε, hε, hsrc, htgt, hin, hout⟩ ⟨hφ, hX, hS, hI, hO, hT⟩ (hsig φ hX)

/-- Where signatures determine the classes, a 2-morphism of signature weight zero is determined
by its class of bordisms. -/
theorem WeightsDetermine.eq_of_hasZeroSignature (hdet : WeightsDetermine A B) {f g : Hom A B}
    {c c' : TwoClass f g} (hc : c.HasZeroSignature) (hc' : c'.HasZeroSignature)
    (h : c.bordismClass = c'.bordismClass) : c = c' := by
  obtain ⟨x, rfl, hx⟩ := hc
  obtain ⟨y, rfl, hy⟩ := hc'
  obtain ⟨ψ, hψ, ε, hε, hsrc, htgt, hin, hout⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h
  exact hdet.mk_eq_mk ψ hψ hε hsrc htgt hin hout
    fun φ _ => sameSignatures_of_hasZeroSignature hx hy φ

end BordismPresentation.Signature

end
