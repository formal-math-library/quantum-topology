import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherFusion.Condensation.SourcePushout

/-!
# Coherent transformations out of glued sources

A functor to diagrams of simplicial sets gives a diagram of spaces of coherent transformations out
of its values.  When the values are pushouts along monomorphisms of those of other functors, these
spaces are homotopy fibre products, so the Segal and completeness conditions pass from the pieces to
the glued functor.

## Main results

* `Checks.FunctorSpace.isSegalSpace_of_isPushout`
* `Checks.FunctorSpace.isCompleteNFoldSegal_of_isPushout`
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion HigherCat.NUpleSimplicialSpace

variable {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u})

/-- The space of coherent transformations into a diagram, as a functor of the source. -/
def transformations : (D ⥤ SSet.{u})ᵒᵖ ⥤ SSet.{u} where
  obj F := coherentNat F.unop G
  map α := HigherCat.coherentNat.precomp α.unop G
  map_id _ := HigherCat.coherentNat.precomp_id _ _
  map_comp _ _ := HigherCat.coherentNat.precomp_comp _ _ _

variable {G} (hG : ∀ d, SSet.KanComplex (G.obj d))

section Levels

variable {J : Type*} [Category J] {S T Q P : J ⥤ D ⥤ SSet.{u}} {α : S ⟶ T} {π : S ⟶ Q} {β : T ⟶ P}
  {γ : Q ⟶ P} (h : ∀ k, IsPushout (α.app k) (π.app k) (β.app k) (γ.app k))

include h in
/-- The restrictions of coherent transformations on a glued source agree. -/
theorem restrictions_comp :
    Functor.whiskerRight (NatTrans.op β) (transformations G) ≫
        Functor.whiskerRight (NatTrans.op α) (transformations G) =
      Functor.whiskerRight (NatTrans.op γ) (transformations G) ≫
        Functor.whiskerRight (NatTrans.op π) (transformations G) :=
  NatTrans.ext (funext fun k => (HigherFusion.coherentNat.isPullback_precomp (h k.unop)).w)

include hG in
/-- Coherent transformations out of a glued source form a homotopy fibre product. -/
theorem isWeakEquivalence_lift_restrictions (hα : ∀ k d, Mono ((α.app k).app d)) (k : Jᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.lift (restrictions_comp (G := G) h)).app k) := by
  have := hα k.unop
  have := HigherCat.coherentNat.fibration_precomp_of_mono (α.app k.unop) hG
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (HigherFusion.coherentNat.isPullback_precomp (h k.unop))

end Levels

include hG

/-- Glued sources give a Segal space when their pieces do. -/
theorem isSegalSpace_of_isPushout {S T Q P : SimplexCategory ⥤ D ⥤ SSet.{u}} {α : S ⟶ T}
    {π : S ⟶ Q} {β : T ⟶ P} {γ : Q ⟶ P}
    (h : ∀ k, IsPushout (α.app k) (π.app k) (β.app k) (γ.app k))
    (hα : ∀ k d, Mono ((α.app k).app d)) (hT : IsSegalSpace (T.op ⋙ transformations G))
    (hS : IsSegalSpace (S.op ⋙ transformations G)) (hQ : IsSegalSpace (Q.op ⋙ transformations G)) :
    IsSegalSpace (P.op ⋙ transformations G) := by
  have hH := isSegalSpace_hoPullbackFunctor
    (Functor.whiskerRight (NatTrans.op α) (transformations G))
    (Functor.whiskerRight (NatTrans.op π) (transformations G)) hT hS hQ
  exact (isSegalSpace_iff_of_isWeakEquivalence (hoPullbackFunctor.lift (restrictions_comp h))
    (fun _ => isWeakEquivalence_lift_restrictions hG h hα _)
    (fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex hG) hH.1).2 hH

/-- Glued sources give a complete n-fold Segal space when their pieces do. -/
theorem isCompleteNFoldSegal_of_isPushout {n : ℕ}
    {S T Q P : (Fin n → SimplexCategory) ⥤ D ⥤ SSet.{u}} {α : S ⟶ T} {π : S ⟶ Q} {β : T ⟶ P}
    {γ : Q ⟶ P} (h : ∀ k, IsPushout (α.app k) (π.app k) (β.app k) (γ.app k))
    (hα : ∀ k d, Mono ((α.app k).app d))
    (hT : IsCompleteNFoldSegal (T.op ⋙ transformations G))
    (hS : IsCompleteNFoldSegal (S.op ⋙ transformations G))
    (hQ : IsCompleteNFoldSegal (Q.op ⋙ transformations G)) :
    IsCompleteNFoldSegal (P.op ⋙ transformations G) := by
  have hK : ∀ k, SSet.KanComplex ((hoPullbackFunctor
      (Functor.whiskerRight (NatTrans.op α) (transformations G))
      (Functor.whiskerRight (NatTrans.op π) (transformations G))).obj k) := fun k => by
    have := hT.2.1 k.unop
    have := hS.2.1 k.unop
    have := hQ.2.1 k.unop
    exact kanComplex_hoPullback _ _
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    (hoPullbackFunctor.lift (restrictions_comp h)) (isWeakEquivalence_lift_restrictions hG h hα)
    (fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex hG) hK).2
      ⟨isNFoldSegal_hoPullbackFunctor _ _ hT.1 hS.1 hQ.1, fun k => hK (op k),
        fun i => (hT.2.2 i).hoPullbackFunctor _ _ (hS.2.2 i) (hQ.2.2 i)⟩

end Checks.FunctorSpace
