import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase

/-!
# Adjunctions of bar constructions

An adjunction of linear functors between left tensored infinity-categories is an adjunction over
the monoidal infinity-category, so it pulls back to an adjunction between their bar constructions
with a fixed infinity-category over it (Lurie, *Higher algebra*, Proposition 7.3.2.5).

## Main results

* `InfinityCat.IsLinearAdjunction.exists_barAdjunction`: the adjunction of the maps of bar
  constructions, and its counit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {N₀ N₁ : SSet.QCat.{u}}
  {l₀ : N₀.obj ⟶ A} {l₁ : N₁.obj ⟶ A} {F : N₀ ⟶ N₁} {G : N₁ ⟶ N₀} {adj : Adjunction F G}

/-- **An adjunction of linear functors gives an adjunction of bar constructions**, its functors
being the maps of bar constructions.  Its counit is constant in the first component and is the
given counit in the second. -/
theorem IsLinearAdjunction.exists_barAdjunction (h : IsLinearAdjunction p l₀ l₁ adj)
    [hC : Quasicategory (pullback r l₀)] [hD : Quasicategory (pullback r l₁)] :
    ∃ adj' : Adjunction (C := ⟨pullback r l₀, hC⟩) (D := ⟨pullback r l₁, hD⟩)
        (ObjectProperty.homMk (barMap r F.hom h.1.1))
        (ObjectProperty.homMk (barMap r G.hom h.2.1.1)),
      adj'.counit ≫ pullback.fst r l₁ = fst _ _ ≫ pullback.fst r l₁ ∧
        adj'.counit ≫ pullback.snd r l₁ = (pullback.snd r l₁ ▷ Δ[1]) ≫ adj.counit := by
  obtain ⟨F', G', adj', hover, hF, hG, hc⟩ := h.isOver.exists_of_isPullback
    (C' := ⟨pullback r l₀, hC⟩) (D' := ⟨pullback r l₁, hD⟩)
    (IsPullback.of_hasPullback r l₀).flip (IsPullback.of_hasPullback r l₁).flip
  have hF' : F' = ObjectProperty.homMk (barMap r F.hom h.1.1) :=
    ObjectProperty.hom_ext _ (pullback.hom_ext (hover.1.trans (barMap_fst F.hom h.1.1).symm)
      (hF.trans (barMap_snd F.hom h.1.1).symm))
  have hG' : G' = ObjectProperty.homMk (barMap r G.hom h.2.1.1) :=
    ObjectProperty.hom_ext _ (pullback.hom_ext (hover.2.1.trans (barMap_fst G.hom h.2.1.1).symm)
      (hG.trans (barMap_snd G.hom h.2.1.1).symm))
  subst hF' hG'
  exact ⟨adj', hover.2.2.2.1, hc⟩

end InfinityCat
