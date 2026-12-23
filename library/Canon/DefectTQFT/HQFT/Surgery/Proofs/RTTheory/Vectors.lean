/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.UnionVector
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Theory

/-!
# Vectors of fillings in the theory of a graph functor

The laws of the vectors of fillings with graphs inside, stated in the theory with gluing anomaly
of a graph functor.

## Main results

* `ShortProofs.SurgeryHQFT.rtExtended_vector_glued`: gluing applies `act` and `τ`.
* `ShortProofs.SurgeryHQFT.rtExtended_vector_union`: unions go to products.
-/

open CategoryTheory MonoidalCategory DGGPR HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open Set
open scoped TensorProduct

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] {k : Type v} [Field k]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ S : DecoratedSurface C, S.marks = ∅ → Module.Finite k (obj S))

/-- **The vector of a glued filling** is moved by the operators of the theory. -/
theorem rtExtended_vector_glued {W₀ W₁ W : WeightedXCobordism X x}
    [IsEmpty W₀.toXCobordism.base₀.M] [IsEmpty W.toXCobordism.base₀.M]
    (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g) (e : W₁.base₁.Iso W.base₁)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C W₀.base₁) (outletBordism C W₀))
    (G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C W.base₁) (outletBordism C W))
    (hfig : G'.figure = G.figure.map g.j₀) :
    let V := rtExtended X x hZ hfin
    fillingVector map ε ⟨outletBordism C W, G', W.weight⟩ =
      V.act e (V.τ W₁ (V.act f (fillingVector map ε ⟨outletBordism C W₀, G, W₀.weight⟩))) := by
  intro V
  rw [fillingVector_glued hZ f g hg e he G G' hfig, isoTransport_eq_operator,
    isoTransport_eq_operator]
  rfl

/-- **The vector of a disjoint union of fillings** is the product of the vectors. -/
theorem rtExtended_vector_union {P P' Q : WeightedXCobordism X x}
    [IsEmpty P.toXCobordism.base₀.M] [IsEmpty P'.toXCobordism.base₀.M]
    [IsEmpty Q.toXCobordism.base₀.M]
    (D₀ : XCobordism.DisjointUnion P.toXCobordism P'.toXCobordism Q.toXCobordism)
    (D₁ : P.base₁.DisjointUnion P'.base₁ Q.base₁)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hn : Q.weight = P.weight + P'.weight)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C P.base₁) (outletBordism C P))
    (G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C P'.base₁) (outletBordism C P'))
    (H : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C Q.base₁) (outletBordism C Q))
    (h₁ : H.figure.1 = (G.figure.map D₀.i).1 ∪ (G'.figure.map D₀.j).1)
    (h₂ : H.figure.2 = (G.figure.map D₀.i).2 ∪ (G'.figure.map D₀.j).2) :
    (rtExtended X x hZ hfin).tensorIso D₁
        (fillingVector map ε ⟨outletBordism C Q, H, Q.weight⟩) =
      fillingVector map ε ⟨outletBordism C P, G, P.weight⟩ ⊗ₜ[k]
        fillingVector map ε ⟨outletBordism C P', G', P'.weight⟩ := by
  refine (LinearEquiv.eq_symm_apply _).1 ?_
  refine (fillingVector_union hZ D₀ D₁ hi hj hn G G' H h₁ h₂ (rtUnion D₁).toDiffeomorph
    (rtUnion_inl D₁) (rtUnion_inr D₁) (rtUnion D₁).preserves (rtUnion D₁).image_marks
    (rtUnion D₁).comap_lagrangian).trans ?_
  exact LinearMap.congr_fun (congrArg (fun e => ((μ _ _) ≪≫ e).hom.hom)
    (diffeoTransport_eq_operator hZ (rtUnion D₁))) _

end ShortProofs.SurgeryHQFT

end
