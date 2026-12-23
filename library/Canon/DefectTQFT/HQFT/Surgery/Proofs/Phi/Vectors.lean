/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Centre.Theory
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.Spanning
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Decoration
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling

/-!
# The vectors of decorated fillings in the theory of the centre

A second colouring of an extended filling gives the vector of the filling coloured by products in
the anomaly free theory of the centre.  These vectors follow gluings and disjoint unions for
corresponding colourings, and on closed fillings they are products of two formulas.

## Main definitions

* `ShortProofs.SurgeryHQFT.productVector`: the vector.

## Main results

* `ShortProofs.SurgeryHQFT.productVector_glued`, `productVector_union`: the laws.
* `ShortProofs.SurgeryHQFT.productVector_closed`: the closed values.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  {S : BraidedGCrossed k G C} (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}
  (v : ∀ P : Filling (Crossing.structure' a cr) φ, H.space P.surface)

/-- The vector of an extended filling with a second colouring: that of the filling coloured by
products. -/
def productVector (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling) :
    (ExtendedHQFT.ofHQFT H).space R.surface :=
  v (prodFilling a cr R.toFilling A)

variable {a cr v}

/-- Corresponding second colourings of a glued filling give the glued vector. -/
theorem productVector_glued (hglue : KeepsGluing H v) {R Q : ExtendedFilling S φ}
    {W : WeightedXCobordism X x} {f : R.surface.Iso W.base₀} {e : W.base₁.Iso Q.surface}
    (g : XCobordism.Gluing R.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (R.attachIso W f).toXHomeomorph)
    (F : R.toFilling.GraphImage Q.toFilling g.j₀)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m)
    (hb : Function.Bijective F.index)
    (hmap : ∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w)
    {A : NeutralDecoration R.toFilling} {B : NeutralDecoration Q.toFilling}
    (hAB : GraphImage.IsCorresponding F A B) :
    productVector a cr v Q B = (ExtendedHQFT.ofHQFT H).act e ((ExtendedHQFT.ofHQFT H).τ W
      ((ExtendedHQFT.ofHQFT H).act f (productVector a cr v R A))) :=
  hglue (prodFilling a cr R.toFilling A) W.toXCobordism (prodFilling a cr Q.toFilling B)
    f.toXHomeomorph g e.toXHomeomorph (graphImageProd a cr F hAB) he hb hmap

/-- Corresponding second colourings of a disjoint union give the product vector. -/
theorem productVector_union (hunion : KeepsUnion H v) {P P' Q : ExtendedFilling S φ}
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index)) {A : NeutralDecoration P.toFilling}
    {A' : NeutralDecoration P'.toFilling} {B : NeutralDecoration Q.toFilling}
    (hA : GraphImage.IsCorresponding F A B) (hA' : GraphImage.IsCorresponding F' A' B) :
    (ExtendedHQFT.ofHQFT H).tensorIso D₁ (productVector a cr v Q B) =
      productVector a cr v P A ⊗ₜ[k] productVector a cr v P' A' :=
  hunion (prodFilling a cr P.toFilling A) (prodFilling a cr P'.toFilling A')
    (prodFilling a cr Q.toFilling B) D₀ D₁.toDisjointUnion (graphImageProd a cr F hA)
    (graphImageProd a cr F' hA') hi hj hc

section Closed

variable [IsAlgClosed k] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (hS : S.IsGModular)
  {v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface}

include hS in
/-- The vector of a closed connected decorated filling is the product of the two formulas. -/
theorem productVector_closed {D D' c : k}
    (hv : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      ∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
          (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value c N R fun a => (hR a).mem)
    (hc : c = D * D') (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling)
    (Q : SurgeryPresentation R.toFilling) (h : IsEmpty R.surface.toXManifold.M)
    (hR : ConnectedSpace R.toFilling.bare.W) {N : G → ℕ} {Rep : ∀ g, Fin (N g) → C}
    (hRep : ∀ g, S.grading.IsRepresentativeSimples k g (Rep g)) {N₁ : ℕ} {I : Fin N₁ → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (ExtendedHQFT.ofHQFT H).unitIso R.surface h (productVector hS.1.anchor _ v R A) =
      Q.value D N Rep (fun g => (hRep g).mem) * revValue Q A D' I hI.mem :=
  value_centre_toProd hS hv hc A Q h hR hRep hI

end Closed

end ShortProofs.SurgeryHQFT

end
