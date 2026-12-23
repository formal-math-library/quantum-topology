/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling

/-!
# The vectors of decorated fillings in the theory of the reversed neutral component

A decorated filling gives a filling over the point coloured in the neutral component with
reversed braiding, hence a vector in the theory of a graph functor on that component.  These
vectors lie in the span of the bridged vectors and follow gluings and disjoint unions along
corresponding decorations.

## Main definitions

* `ShortProofs.SurgeryHQFT.neutralExtended`: the extended filling over the point.
* `ShortProofs.SurgeryHQFT.neutralVector`: its vector, in the space over the target.

## Main results

* `ShortProofs.SurgeryHQFT.neutralVector_mem`: it lies in the span.
* `ShortProofs.SurgeryHQFT.neutralVector_glued`: gluing applies the operators of the theory.
* `ShortProofs.SurgeryHQFT.neutralVector_union`: unions go to products.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open scoped TensorProduct

noncomputable section

universe w' v' v u

namespace ShortProofs.SurgeryHQFT

attribute [local instance] neutralBraided

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  {S : BraidedGCrossed k G C} {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- A decorated extended filling as an extended filling over the point. -/
def neutralExtended (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling) :
    ExtendedFilling (revNeutralCrossed S) pointConcat :=
  ⟨neutralFilling R.toFilling A, R.lagrangian, R.isLagrangian, R.weight⟩

variable [RightRigidCategory (RevNeutral S)]
  {obj : DecoratedSurface (RevNeutral S) → ModuleCat.{v} k}
  {map : ∀ {S₁ T : DecoratedSurface (RevNeutral S)}, DecoratedCobordism S₁ T → (obj S₁ ⟶ obj T)}
  {μ : ∀ S₁ T : DecoratedSurface (RevNeutral S), obj S₁ ⊗ obj T ≅ obj (S₁.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (obj T))

/-- The vector of a decorated filling in the theory of the reversed neutral component. -/
def neutralVector (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling) :
    (rtExtended X x hZ hfin).space R.surface :=
  bridgedVector hZ hfin (neutralExtended R A)

/-- It lies in the span of the bridged vectors. -/
theorem neutralVector_mem (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling) :
    neutralVector hZ hfin R A ∈ bridgedSpan hZ hfin R.surface :=
  (congrArg (· ∈ bridgedSpan hZ hfin R.surface)
    (act_eq_refl (rtExtended PUnit.{1} PUnit.unit hZ hfin) _ (fun _ => rfl)
      (bridgedVector hZ hfin (neutralExtended R A)))).mp
    (act_bridgedVector_mem hZ hfin (M := R.surface) (neutralExtended R A)
      (isoRefl (forgetSurface R.surface)))

/-- **Gluing applies the operators of the theory along corresponding decorations.** -/
theorem neutralVector_glued {R Q : ExtendedFilling S φ} {W : WeightedXCobordism X x}
    {f : R.surface.Iso W.base₀} {e : W.base₁.Iso Q.surface}
    {g : XCobordism.Gluing R.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (R.attachIso W f).toXHomeomorph}
    {F : R.toFilling.GraphImage Q.toFilling g.j₀}
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m)
    (hF : Function.Bijective F.index)
    (hg : WeightedXCobordism.IsGluing R.bare W.forgetTarget Q.bare (R.attachIso W f) g)
    {A : NeutralDecoration R.toFilling} {A' : NeutralDecoration Q.toFilling}
    (hA : GraphImage.IsCorresponding F A A') :
    let V := rtExtended X x hZ hfin
    neutralVector hZ hfin Q A' = V.act e (V.τ W (V.act f (neutralVector hZ hfin R A))) :=
  bridgedVector_glued hZ hfin (P := neutralExtended R A) (Q := neutralExtended Q A')
    (W := W.forgetTarget) (f := R.attachIso W f) hg (e := forgetIso e) he
    (GraphImage.toNeutral F hA) hF.surjective

/-- **Unions go to products along corresponding decorations.** -/
theorem neutralVector_union {P P' Q : ExtendedFilling S φ}
    {D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare}
    {D₁ : P.surface.DisjointUnion P'.surface Q.surface}
    {F : P.toFilling.GraphImage Q.toFilling D₀.i} {F' : P'.toFilling.GraphImage Q.toFilling D₀.j}
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hc : IsCompl (Set.range F.index) (Set.range F'.index))
    (hw : Q.weight = P.weight + P'.weight)
    {A : NeutralDecoration P.toFilling} {A' : NeutralDecoration P'.toFilling}
    {A'' : NeutralDecoration Q.toFilling} (hA : GraphImage.IsCorresponding F A A'')
    (hA' : GraphImage.IsCorresponding F' A' A'') :
    neutralVector hZ hfin Q A'' = ((rtExtended X x hZ hfin).tensorIso D₁).symm
      (neutralVector hZ hfin P A ⊗ₜ neutralVector hZ hfin P' A') :=
  ((rtExtended PUnit.{1} PUnit.unit hZ hfin).tensorIso (forgetUnion D₁)).eq_symm_apply.2
    (bridgedVector_union hZ hfin (P := neutralExtended P A) (P' := neutralExtended P' A')
      (Q := neutralExtended Q A'') D₀ (forgetUnion D₁) (GraphImage.toNeutral F hA)
      (GraphImage.toNeutral F' hA') hi hj hc hw)

end ShortProofs.SurgeryHQFT

end
