import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.FurtherTheory.ClassifyingNerve
import Canon.Lemmas.FurtherTheory.SegalUniversalArrow
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal
import Canon.Lemmas.SatakeTheory.IndCompletion.CompletionNerve

/-!
# Restriction of functors with values in sets

Functors with values in discrete spaces have discrete mapping spaces, which consist of the natural
transformations.  So restriction along a map of simplicial sets is a homotopy equivalence on the
mapping space of two such functors as soon as every natural transformation of the restrictions
extends in exactly one way.

## Main results

* `ComplementaryLemmas.DiscreteRestriction.isHomotopyEquivalence_pre`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (pre)

noncomputable section

namespace ComplementaryLemmas.DiscreteRestriction

variable {K K' : SSet.{u + 1}} (k : K' ⟶ K)

/-- Natural transformations of the restrictions of two functors extend in exactly one way. -/
def ExtendsUniquely {Y : SSet.{u + 1}} (q₀ q₁ : K ⟶ Y) : Prop :=
  ∀ H' : K' ⊗ Δ[1] ⟶ Y, ι₀ ≫ H' = k ≫ q₀ → ι₁ ≫ H' = k ≫ q₁ →
    ∃! H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = q₀ ∧ ι₁ ≫ H = q₁ ∧ k ▷ _ ≫ H = H'

variable {k} {C : Type (u + 1)} [Category.{u} C]

/-- Restriction carries the edge of a natural transformation to that of its restriction. -/
theorem homotopyEdge_map_pre {Y : SSet.{u + 1}} {q₀ q₁ : K ⟶ Y} {H : K ⊗ Δ[1] ⟶ Y}
    (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) :
    ((FurtherNotions.YonedaRigid.homotopyEdge H h₀ h₁).map ((pre k).app Y)).edge =
      yonedaEquiv (MonoidalClosed.curry (k ▷ _ ≫ H)) :=
  (congrArg (((pre k).app Y).app _) (TwoCells.funSimplex_eq_yonedaEquiv_curry H)).trans
    (pre_app_yonedaEquiv_curry k H)

/-- Functors of two variables have unique extensions of natural transformations when they do as
functors on the product. -/
theorem ExtendsUniquely.curry {M Y : SSet.{u + 1}} {q₀ q₁ : M ⊗ K ⟶ Y}
    (h : ExtendsUniquely (M ◁ k) q₀ q₁) :
    ExtendsUniquely k (MonoidalClosed.curry q₀) (MonoidalClosed.curry q₁) := by
  have e₀ (L : SSet.{u + 1}) : M ◁ (ι₀ : L ⟶ _) = ι₀ ≫ (α_ M L Δ[1]).hom := rfl
  have e₁ (L : SSet.{u + 1}) : M ◁ (ι₁ : L ⟶ _) = ι₁ ≫ (α_ M L Δ[1]).hom := rfl
  intro H' h₀ h₁
  obtain ⟨H, ⟨a₀, a₁, a⟩, hu⟩ := h ((α_ M K' Δ[1]).hom ≫ MonoidalClosed.uncurry H')
    (by
      rw [← Category.assoc, ← e₀, ← MonoidalClosed.uncurry_natural_left, h₀,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry])
    (by
      rw [← Category.assoc, ← e₁, ← MonoidalClosed.uncurry_natural_left, h₁,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry])
  refine ⟨MonoidalClosed.curry ((α_ M K Δ[1]).inv ≫ H), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, e₀, Category.assoc, Iso.hom_inv_id_assoc, a₀]
  · rw [← MonoidalClosed.curry_natural_left, e₁, Category.assoc, Iso.hom_inv_id_assoc, a₁]
  · rw [← MonoidalClosed.curry_natural_left, associator_inv_naturality_middle_assoc, a,
      Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]
  · rintro G ⟨b₀, b₁, b⟩
    refine (MonoidalClosed.curry_uncurry G).symm.trans (congrArg MonoidalClosed.curry ?_)
    rw [← hu ((α_ M K Δ[1]).hom ≫ MonoidalClosed.uncurry G) ⟨?_, ?_, ?_⟩, Iso.inv_hom_id_assoc]
    · rw [← Category.assoc, ← e₀, ← MonoidalClosed.uncurry_natural_left, b₀,
        MonoidalClosed.uncurry_curry]
    · rw [← Category.assoc, ← e₁, ← MonoidalClosed.uncurry_natural_left, b₁,
        MonoidalClosed.uncurry_curry]
    · rw [associator_naturality_middle_assoc, ← MonoidalClosed.uncurry_natural_left, b]

variable (M : SSet.{u + 1})

/-- The functors of two variables with values in a category embed in a strict Segal set. -/
def twoVariables (C : Type (u + 1)) [Category.{u} C] (K : SSet.{u + 1}) :
    (ihom K).obj ((ihom M).obj (nerve C)) ⟶ (ihom (K ⊗ M)).obj (nerve (AsSmall.{0} C)) :=
  (curryFunctorsIso K M (nerve C)).inv ≫ (ihom _).map (NerveProducts.nerveIsoAsSmall (C := C)).hom

instance : Mono (twoVariables M C K) := by
  unfold twoVariables
  infer_instance

/-- Restriction is an isomorphism of the mapping spaces of two functors with values in a category
when natural transformations extend uniquely. -/
theorem isIso_mapSpaceMap_pre {q₀ q₁ : K ⟶ (ihom M).obj (nerve C)} (h : ExtendsUniquely k q₀ q₁) :
    IsIso (mapSpaceMap ((pre k).app ((ihom M).obj (nerve C))) (diagramVertex q₀)
      (diagramVertex q₁)) := by
  have := FurtherTheory.isStrictSegal_ihom_nerve (D := AsSmall.{0} C) (K ⊗ M)
  have := FurtherTheory.isStrictSegal_ihom_nerve (D := AsSmall.{0} C) (K' ⊗ M)
  refine FurtherTheory.SegalPart.isIso_of_bijective_vertices (twoVariables M C K')
    (twoVariables M C K) _ ⟨fun v v' hv => ?_, fun t => ?_⟩
  · obtain ⟨H, h₀, h₁, e⟩ := FurtherNotions.YonedaRigid.exists_homotopyEdge_eq (MapSpace.vertexEdge v)
    obtain ⟨H', h₀', h₁', e'⟩ :=
      FurtherNotions.YonedaRigid.exists_homotopyEdge_eq (MapSpace.vertexEdge v')
    have hH : k ▷ _ ≫ H = k ▷ _ ≫ H' := by
      refine MonoidalClosed.curry_injective (yonedaEquiv.injective ?_)
      rw [← homotopyEdge_map_pre h₀ h₁, ← homotopyEdge_map_pre h₀' h₁', e, e',
        ← SatakeTheory.IndCompletion.vertexEdge_mapSpaceMap,
        ← SatakeTheory.IndCompletion.vertexEdge_mapSpaceMap]
      exact congrArg (fun w => (MapSpace.vertexEdge w).edge) hv
    obtain rfl := (h (k ▷ _ ≫ H') (by rw [← h₀', ι₀_comp_assoc])
      (by rw [← h₁', ι₁_comp_assoc])).unique ⟨h₀, h₁, hH⟩ ⟨h₀', h₁', rfl⟩
    exact FurtherTheory.SegalPart.vertexEdge_injective (e.symm.trans e')
  · obtain ⟨H', h₀, h₁, e⟩ := FurtherNotions.YonedaRigid.exists_homotopyEdge_eq
      ((MapSpace.vertexEdge t).ofEq (pre_app_diagramVertex k q₀) (pre_app_diagramVertex k q₁))
    obtain ⟨H, ⟨h₀', h₁', hH⟩, -⟩ := h H' h₀ h₁
    obtain ⟨v, hv⟩ := MapSpace.exists_vertexEdge_eq
      (FurtherNotions.YonedaRigid.homotopyEdge H h₀' h₁')
    refine ⟨v, FurtherTheory.SegalPart.vertexEdge_injective (Edge.ext ?_)⟩
    dsimp only
    rw [SatakeTheory.IndCompletion.vertexEdge_mapSpaceMap, hv, homotopyEdge_map_pre h₀' h₁', hH]
    exact (TwoCells.funSimplex_eq_yonedaEquiv_curry H').symm.trans (congrArg Edge.edge e)

/-- **Restriction of functors with values in sets.** Seen as functors to spaces, two functors have
mapping spaces that restriction maps to each other by a homotopy equivalence when natural
transformations of the restrictions extend uniquely. -/
theorem isHomotopyEquivalence_pre {q₀ q₁ : K ⟶ (ihom M).obj (nerve (Type u))}
    (h : ExtendsUniquely k q₀ q₁) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap ((pre k).app ((ihom M).obj infinityCategoryOfSpaces.{u}))
        (diagramVertex (q₀ ≫ (ihom M).map discreteMap))
        (diagramVertex (q₁ ≫ (ihom M).map discreteMap))) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  let D : (ihom M).obj (nerve (Type u)) ⟶ (ihom M).obj infinityCategoryOfSpaces.{u} :=
    (ihom M).map discreteMap
  have hd (L : SSet.{u + 1}) := isFullyFaithful_ihom_map (F := D) (isFullyFaithful_ihom_map
    ((isFullyFaithful_iff (D := infinityCategoryOfSpaces.{u}) (F := discreteMap.{u})).1
      RepresentableTwoPoints.isFullyFaithful_discreteMap) M) L
  have hk := isIso_mapSpaceMap_pre M h
  have e (q : K ⟶ (ihom M).obj (nerve (Type u))) : ((ihom K).map D).app _ (diagramVertex q) =
      diagramVertex (q ≫ D) := ihom_map_app_diagramVertex _ _
  rw [← e, ← e]
  refine MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left (hd K _ _) ?_
  have e' : (ihom K).map D ≫ (pre k).app _ = (pre k).app _ ≫ (ihom K').map D := (pre k).naturality _
  rw [e']
  refine isHomotopyEquivalence_mapSpaceMap_comp ?_ (hd K' _ _)
  exact (MapSpace.isHomotopyEquivalence_iff _).2 ⟨inv (mapSpaceMap ((pre k).app _)
    (diagramVertex q₀) (diagramVertex q₁)), by rw [IsIso.hom_inv_id], by rw [IsIso.inv_hom_id]⟩

end ComplementaryLemmas.DiscreteRestriction
