import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and coequalizers of von Neumann regular morphisms

A morphism `d` of a preadditive category is von Neumann regular when `d ≫ d' ≫ d = d` for some
`d'`. If the difference `f - g` of two parallel morphisms is von Neumann regular, a coequalizer
of `f` and `g` is split by `𝟙 - d' ≫ (f - g)`, and every additive functor sends it to a
coequalizer.

* `CategoryTheory.Limits.nonempty_isColimit_mapCocone_of_regular`: an additive functor sends a
  colimit cofork of such a pair to a colimit cocone.
* `CategoryTheory.Limits.preservesColimitsOfShape_walkingParallelPair_of_regular`: an additive
  functor out of a category all of whose morphisms are von Neumann regular preserves
  coequalizers.
-/

namespace CategoryTheory.Limits

open Category

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] {E : Type u₂} [Category.{v₂} E]
  [Preadditive E] (F : D ⥤ E) [F.Additive]

/-- If the difference `f - g` of two parallel morphisms is von Neumann regular, every additive
functor sends a colimit cofork of `f` and `g` to a colimit cocone. -/
theorem nonempty_isColimit_mapCocone_of_regular {X Y : D} {f g : X ⟶ Y} (d' : Y ⟶ X)
    (hd : (f - g) ≫ d' ≫ (f - g) = f - g) {c : Cofork f g} (hc : IsColimit c) :
    Nonempty (IsColimit (F.mapCocone c)) := by
  have hq : f ≫ (𝟙 Y - d' ≫ (f - g)) = g ≫ (𝟙 Y - d' ≫ (f - g)) := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp, Preadditive.comp_sub, comp_id, hd, sub_self]
  have hs : c.π ≫ Cofork.IsColimit.desc hc _ hq = 𝟙 Y - d' ≫ (f - g) :=
    Cofork.IsColimit.π_desc' hc _ hq
  have hπ : (f - g) ≫ c.π = 0 := by rw [Preadditive.sub_comp, c.condition, sub_self]
  have hs' : Cofork.IsColimit.desc hc _ hq ≫ c.π = 𝟙 c.pt := by
    apply Cofork.IsColimit.hom_ext hc
    rw [← assoc, hs, Preadditive.sub_comp, id_comp, assoc, hπ, comp_zero, sub_zero, comp_id]
  have hc' : IsColimit (Cofork.ofπ (F.map c.π)
      (by rw [← F.map_comp, ← F.map_comp, c.condition]) : Cofork (F.map f) (F.map g)) :=
    Cofork.IsColimit.mk' _ fun t => ⟨F.map (Cofork.IsColimit.desc hc _ hq) ≫ t.π, by
      have ht : (F.map f - F.map g) ≫ t.π = 0 := by
        rw [Preadditive.sub_comp, t.condition, sub_self]
      rw [Cofork.π_ofπ, ← F.map_comp_assoc, hs, F.map_sub, F.map_id, F.map_comp, F.map_sub,
        Preadditive.sub_comp, id_comp, assoc, ht, comp_zero, sub_zero], fun {m} hm => by
      rw [Cofork.π_ofπ] at hm
      rw [← hm, ← F.map_comp_assoc, hs', F.map_id, id_comp]⟩
  exact ⟨IsColimit.ofIsoColimit ((isColimitMapCoconeCoforkEquiv F c.condition).symm hc')
    ((Cocone.functoriality _ F).mapIso (Cofork.isoCoforkOfπ c).symm)⟩

/-- An additive functor out of a preadditive category all of whose morphisms are von Neumann
regular preserves coequalizers. -/
theorem preservesColimitsOfShape_walkingParallelPair_of_regular
    (hreg : ∀ {X Y : D} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    PreservesColimitsOfShape WalkingParallelPair F where
  preservesColimit {K} := by
    have : PreservesColimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) F :=
      ⟨fun {c} hc => by
        obtain ⟨d', hd⟩ := hreg (K.map WalkingParallelPairHom.left -
          K.map WalkingParallelPairHom.right)
        exact nonempty_isColimit_mapCocone_of_regular F d' hd hc⟩
    exact preservesColimit_of_iso_diagram F (diagramIsoParallelPair K).symm

end CategoryTheory.Limits
