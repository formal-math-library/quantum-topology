/-
The bar construction of a cocone on the disc-like subsets that contain both end points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Bar
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Discs
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# The bar construction of a cocone on discs with both end points

A cocone on the disc-like open subsets of `[-1, 1]` that contain both end points, whose diagram
inverts the inclusions that are bijective on gaps, is naturally equivalent to the pull-back along
the count of gaps of a cocone on the opposite simplex category, and the two are colimit cocones
at the same time.

## Main results

* `FactorizationHomology.Bridge.exists_bar_of_inverts`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set InfinityCat
open scoped Simplicial

universe u

namespace FactorizationHomology.Bridge

namespace GapData

variable {X Y : GapData}

theorem bijective_index_of_isIso (f : X ⟶ Y) (hf : IsIso (gaps.map f)) :
    Function.Bijective (index (leOfHom f)) := by
  have : IsIso (gaps.map f).unop := inferInstance
  exact (SimplexCategory.orderIsoOfIso (asIso (gaps.map f).unop)).bijective

end GapData

/-- A diagram on the discs with both end points that inverts the inclusions that are bijective on
gaps does so on configurations. -/
theorem invertsSameGaps_discsIso {W : SSet.{u + 1}} [SSet.Quasicategory W]
    (f : nerve EndsDisc.{u} ⟶ W)
    (hf : ∀ ⦃U U' : EndsDisc.{u}⦄ (a : U ⟶ U'),
      Function.Bijective (IntervalOp.gapMap a.hom.down.down) →
        IsInvertibleEdge (SSet.Edge.mk' (f.app (op ⦋1⦌) (ComposableArrows.mk₁ a)))) :
    GapData.InvertsSameGaps (GapData.discsIso.hom ≫ f) := fun Y Z g hg ↦ by
  have h₁ : IsIso ((GapData.dataFunctor ⋙ GapData.gaps).map (GapData.toDiscFunctor.{u}.map g)) := by
    change IsIso ((GapData.toDiscFunctor.{u} ⋙ GapData.dataFunctor ⋙ GapData.gaps).map g)
    rw [← CategoryTheory.Functor.assoc, GapData.toDiscFunctor_dataFunctor,
      CategoryTheory.Functor.id_comp]
    exact hg
  have h₂ := GapData.bijective_index_of_isIso
    (GapData.dataFunctor.map (GapData.toDiscFunctor.{u}.map g)) h₁
  have h₃ : Function.Bijective
      (IntervalOp.gapMap (GapData.toDiscFunctor.{u}.map g).hom.down.down) := by
    have e := EndsDisc.index_data (GapData.toDiscFunctor.{u}.map g).hom.down.down
      (leOfHom (GapData.dataFunctor.map (GapData.toDiscFunctor.{u}.map g)))
    exact e ▸ h₂
  refine isEquivalenceEdge_mk'_congr ?_
    ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (hf (GapData.toDiscFunctor.map g) h₃))
  exact congrArg (f.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- A cocone on the discs with both end points whose diagram inverts the inclusions that are
bijective on gaps is naturally equivalent to a cocone on the opposite simplex category pulled
back along the count of gaps, and one is a colimit cocone exactly when the other is. -/
theorem exists_bar_of_inverts {W : SSet.{u + 1}} [SSet.Quasicategory W]
    {h : nerve EndsDisc.{u} ⊗ Δ[1] ⟶ W} {x : W _⦋0⦌} (hx : SSet.ι₁ ≫ h = SSet.const x)
    (hinv : ∀ ⦃U U' : EndsDisc.{u}⦄ (a : U ⟶ U'),
      Function.Bijective (IntervalOp.gapMap a.hom.down.down) →
        IsInvertibleEdge (SSet.Edge.mk' ((SSet.ι₀ ≫ h).app (op ⦋1⦌) (ComposableArrows.mk₁ a)))) :
    ∃ bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ W, SSet.ι₁ ≫ bar = SSet.const x ∧
      AreNaturallyEquivalent h (IntervalOp.Disc.gapsMap.{u} ▷ Δ[1] ≫ bar) ∧
      (IsColimitCocone h x ↔ IsColimitCocone bar x) := by
  let e := GapData.discsIso.{u}
  let s := GapData.simplicesIso.{u}
  have hk : SSet.ι₁ ≫ e.hom ▷ Δ[1] ≫ h = SSet.const x := by
    rw [SSet.ι₁_comp_assoc, hx, SSet.comp_const]
  obtain ⟨bar, hbar, ⟨H, hH⟩, hiff⟩ := GapData.exists_bar hk (by
    rw [SSet.ι₀_comp_assoc]
    exact invertsSameGaps_discsIso _ hinv)
  refine ⟨s.inv ▷ Δ[1] ≫ bar, by rw [SSet.ι₁_comp_assoc, hbar, SSet.comp_const], ?_, ?_⟩
  · have hg : IntervalOp.Disc.gapsMap.{u} =
        e.inv ≫ SSet.uliftFunctor.{u + 1, 0}.map (nerveMap GapData.gaps) ≫ s.hom := by
      rw [← GapData.discsIso_gaps, Iso.inv_hom_id_assoc]
    refine areNaturallyEquivalent_iff.2 ⟨SSet.Homotopy.ofCylinder (H.precomp (e.inv ▷ Δ[1])).h
      ?_ ?_, fun y ↦ SSet.isEquivalenceEdge_of_edge_eq
        (e := (H.precomp (e.inv ▷ Δ[1])).track y) rfl (hH.precomp (e.inv ▷ Δ[1]) y)⟩
    · rw [(H.precomp _).h₀, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp]
    · rw [(H.precomp _).h₁, hg]
      simp only [comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc s.hom s.inv,
        Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  · rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
    constructor
    · intro hh
      exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso s.inv
        (hiff.1 (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e.hom hh))
    · intro hb
      have h₁ := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso s.hom hb
      rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp] at h₁
      have h₂ := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e.inv (hiff.2 h₁)
      rwa [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h₂

end FactorizationHomology.Bridge
