/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling

/-!
# Families of intertwiners of fillings

Given two theories `V` and `H` with gluing anomaly, a family of linear maps from the space of `V`
to that of `H`, one for every extended filling, spans in every `Hom` space a subspace; we list
what a family has to satisfy for these subspaces to be the surgery theory with gluing anomaly.
In the application `V` is the theory of the neutral component with reversed braiding and `H` the
anomaly free theory of the centre.

## Main definitions

* `ShortProofs.SurgeryHQFT.conjIso`: intertwiners carried along an isomorphism of surfaces.
* `ShortProofs.SurgeryHQFT.IsGlued`: an extended filling is another one glued to a cobordism.
* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily`: the conditions on a family.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Linear maps between the spaces of two theories, carried along an isomorphism of extended
surfaces. -/
def conjIso (V H : ExtendedHQFT X x k) {M N : ExtendedXSurface X x} (e : M.Iso N) :
    (V.space M →ₗ[k] H.space M) ≃ₗ[k] (V.space N →ₗ[k] H.space N) :=
  (V.act e).arrowCongr (H.act e)

/-- The extended filling `Q` is `P` with the weighted cobordism `W` glued along `f`, the outgoing
surface being identified by `e`. -/
def IsGlued (P : ExtendedFilling S φ) (W : WeightedXCobordism X x) (f : P.surface.Iso W.base₀)
    (Q : ExtendedFilling S φ) (e : W.base₁.Iso Q.surface) : Prop :=
  ∃ (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (P.attachIso W f).toXHomeomorph) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
    (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) ∧
    Function.Bijective F.index ∧
    (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) ∧
    WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- A family of intertwiners from which the surgery theory with gluing anomaly can be made: it
commutes with the operators of gluings and with disjoint unions, its images span, it has the
surgery values on closed connected fillings and does not vanish on all closed ones; the linear
relations between carried intertwiners survive gluing, gluing twice is gluing the composite, and
homotopic maps of a cobordism give one intertwiner. -/
structure IsIntertwiningFamily (V H : ExtendedHQFT X x k) (D : k)
    (Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface) : Prop where
  /-- The intertwiner of a glued filling intertwines the operators of the cobordism. -/
  glue : ∀ P W f Q e, IsGlued P W f Q e → ∀ y,
    H.act e (H.τ W (H.act f (Φ P y))) = Φ Q (V.act e (V.τ W (V.act f y)))
  /-- The intertwiner of a disjoint union is the tensor product. -/
  union : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (Set.range F.index) (Set.range F'.index) →
    Q.weight = P.weight + P'.weight →
    ∀ y, H.tensorIso D₁ (Φ Q y) = TensorProduct.map (Φ P) (Φ P') (V.tensorIso D₁ y)
  /-- The images span. -/
  span_eq_top : ∀ M : ExtendedXSurface X x, Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (y : V.space P.surface),
      z = H.act e (Φ P y)} = ⊤
  /-- The surgery values. -/
  closed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
    ConnectedSpace P.toFilling.bare.W →
    ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
      (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (y : V.space P.surface),
      H.unitIso P.surface h (Φ P y) =
        P.presentedValue Q D N R (fun a => (hR a).mem) * V.unitIso P.surface h y
  /-- Some closed filling has a nonzero intertwiner. -/
  exists_ne_zero : ∃ P : ExtendedFilling S φ, IsEmpty P.surface.toXManifold.M ∧ Φ P ≠ 0
  /-- A linear relation between carried intertwiners survives gluing. -/
  glue_relation : ∀ (W : WeightedXCobordism X x) (n : ℕ) (P : Fin n → ExtendedFilling S φ)
    (f : ∀ i, (P i).surface.Iso W.base₀) (Q : Fin n → ExtendedFilling S φ)
    (e : ∀ i, W.base₁.Iso (Q i).surface) (c : Fin n → k),
    (∀ i, IsGlued (P i) W (f i) (Q i) (e i)) →
    ∑ i, c i • conjIso V H (f i) (Φ (P i)) = 0 →
    ∑ i, c i • conjIso V H (isoSymm (e i)) (Φ (Q i)) = 0
  /-- Gluing twice is gluing the composite. -/
  glue_glue : ∀ (W₀ W₁ W : WeightedXCobordism X x) (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁),
    e₀.toXHomeomorph = g.base₀ → e₁.toXHomeomorph = g.base₁ →
    WeightedXCobordism.IsGluing W₀ W₁ W f g →
    ∀ (P : ExtendedFilling S φ) (h : P.surface.Iso W₀.base₀),
      ∃ (Q₀ : ExtendedFilling S φ) (a₀ : W₀.base₁.Iso Q₀.surface) (b₁ : Q₀.surface.Iso W₁.base₀)
        (Q₁ : ExtendedFilling S φ) (a₁ : W₁.base₁.Iso Q₁.surface) (b : P.surface.Iso W.base₀)
        (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface),
        (∀ m, b₁.toXHomeomorph.toDiffeomorph m = f.toXHomeomorph.toDiffeomorph
          (a₀.toXHomeomorph.toDiffeomorph.symm m)) ∧
        (∀ m, b.toXHomeomorph.toDiffeomorph m = e₀.toXHomeomorph.toDiffeomorph
          (h.toXHomeomorph.toDiffeomorph m)) ∧
        IsGlued P W₀ h Q₀ a₀ ∧ IsGlued Q₀ W₁ b₁ Q₁ a₁ ∧ IsGlued P W b Q a ∧
        conjIso V H (isoSymm a) (Φ Q) = conjIso V H e₁ (conjIso V H (isoSymm a₁) (Φ Q₁))
  /-- Homotopic maps of a cobordism give one intertwiner. -/
  glue_homotopy : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
    W.toXCobordism.charMap.HomotopicRel g
      ((modelWithCornersEuclideanHalfSpace 3).boundary W.toXCobordism.W) →
    ∀ (e₀ : W.base₀.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
      (e₁ : W.base₁.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁),
    (∀ m, e₀.toXHomeomorph.toDiffeomorph m = m) → (∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) →
    ∀ (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀),
      ∃ (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface)
        (f' : P.surface.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
        (Q' : ExtendedFilling S φ) (a' : (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁.Iso Q'.surface),
        (∀ m, f'.toXHomeomorph.toDiffeomorph m =
          e₀.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) ∧
        IsGlued P W f Q a ∧ IsGlued P _ f' Q' a' ∧
        conjIso V H (isoSymm a') (Φ Q') = conjIso V H e₁ (conjIso V H (isoSymm a) (Φ Q))

end ShortProofs.SurgeryHQFT

end
