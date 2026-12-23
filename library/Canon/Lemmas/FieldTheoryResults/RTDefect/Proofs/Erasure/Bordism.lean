/-
Figures in bordisms without their invisible parts.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Figure
import Canon.RibbonGraph.InManifold

/-!
# Erasing and unions of figures in bordisms

Erasing, and forgetting the tags, commute with maps and unions of figures in bordisms, and
purity of a union or of an image is purity of the parts.

## Main results

* `FieldTheoryResults.RTDefect.Tagged.eraseFigure_map_sup`: erasing two moved figures.
* `FieldTheoryResults.RTDefect.Tagged.isPureFigure_map_sup_iff`: purity of two moved figures.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR
open LatticeConjectures.Skein (mapFigure)
open scoped Manifold

noncomputable section

universe v u v' u'

namespace FieldTheoryResults.RTDefect.Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y Z : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]

/-- Carrying colours along commutes with two maps and a union. -/
theorem mapFigure_map_sup {V : Type u'} [Category.{v'} V] {B : Type u} [Category.{v} B]
    (F : B ⥤ V) (i : X → Z) (j : Y → Z) (T : BordismFigure B X) (T' : BordismFigure B Y) :
    mapFigure F (T.map i ⊔ T'.map j) =
      (BordismFigure.map i (mapFigure F T) ⊔ BordismFigure.map j (mapFigure F T') :
        BordismFigure V Z) :=
  (Prod.ext (image_union _ _ _) (image_union _ _ _) :
    mapFigure F (T.map i ⊔ T'.map j) = (mapFigure F (T.map i) ⊔ mapFigure F (T'.map j) :
      BordismFigure V Z)).trans
    (congrArg₂ (· ⊔ ·) (DefectTQFT.RT.Recolour.mapFigure_map F i T)
      (DefectTQFT.RT.Recolour.mapFigure_map F j T'))

/-- The visible ribbons and kept coupons of a moved figure are moved. -/
theorem keptFigure_map (j : X → Y) (T : BordismFigure (Tagged C) X) :
    keptFigure (T.map j) = BordismFigure.map j (keptFigure T) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨y, hy, rfl⟩, hv⟩
    exact ⟨y, ⟨hy, hv⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hv⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hv⟩
  · rintro ⟨⟨y, hy, rfl⟩, hv⟩
    exact ⟨y, ⟨hy, hv⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hv⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hv⟩

/-- **Erasing commutes with two maps and a union.** -/
theorem eraseFigure_map_sup (i : X → Z) (j : Y → Z) (T : BordismFigure (Tagged C) X)
    (T' : BordismFigure (Tagged C) Y) :
    eraseFigure (T.map i ⊔ T'.map j) =
      (BordismFigure.map i (eraseFigure T) ⊔ BordismFigure.map j (eraseFigure T') :
        BordismFigure C Z) :=
  (congrArg (mapFigure forget) (((Prod.ext (sep_union ..) (sep_union ..)) :
      keptFigure (T.map i ⊔ T'.map j) =
        (keptFigure (T.map i) ⊔ keptFigure (T'.map j) : BordismFigure (Tagged C) Z)).trans
    (congrArg₂ (· ⊔ ·) (keptFigure_map i T) (keptFigure_map j T')))).trans
      (mapFigure_map_sup forget i j _ _)

/-- **A union of two moved figures is pure when both are.** -/
theorem isPureFigure_map_sup_iff (i : X → Z) (j : Y → Z) (T : BordismFigure (Tagged C) X)
    (T' : BordismFigure (Tagged C) Y) :
    IsPureFigure (T.map i ⊔ T'.map j) ↔ IsPureFigure T ∧ IsPureFigure T' := by
  constructor
  · exact fun h => ⟨⟨fun z hz => h.1 _ (Or.inl (mem_image_of_mem _ hz)),
        fun w hw => h.2 _ (Or.inl (mem_image_of_mem _ hw))⟩,
      ⟨fun z hz => h.1 _ (Or.inr (mem_image_of_mem _ hz)),
        fun w hw => h.2 _ (Or.inr (mem_image_of_mem _ hw))⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, h₁', h₂'⟩
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      exacts [h₁ y hy, h₁' y hy]
    · rcases hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      exacts [h₂ y hy, h₂' y hy]

end FieldTheoryResults.RTDefect.Tagged

end
