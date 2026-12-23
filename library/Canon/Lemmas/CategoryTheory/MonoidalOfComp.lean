import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors and fully faithful functors

A functor is monoidal if its composite with a fully faithful monoidal functor is.  So two monoidal
structures on a category for which one fully faithful functor is monoidal have the same monoidal
functors.

## Main definitions

* `CategoryTheory.Functor.monoidalOfComp`: the monoidal structure of the functor.

## Main results

* `CategoryTheory.Monoidal.nonempty_monoidal_iff`: the comparison of two monoidal structures.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

namespace Functor

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- A functor is monoidal if it becomes so after a fully faithful monoidal functor. -/
@[implicit_reducible]
def monoidalOfComp (F : C ⥤ D) (G : D ⥤ E) [G.Monoidal] [G.Full] [G.Faithful]
    [(F ⋙ G).Monoidal] : F.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := G.preimageIso ((εIso G).symm ≪≫ εIso (F ⋙ G))
      μIso := fun X Y => G.preimageIso ((μIso G _ _).symm ≪≫ μIso (F ⋙ G) X Y)
      μIso_hom_natural_left := fun f X => G.map_injective (by
        simp only [map_comp, map_whiskerRight, preimageIso_hom, map_preimage, Iso.trans_hom,
          Iso.symm_hom, μIso_inv, μIso_hom, Category.assoc, μ_δ_assoc]
        exact congrArg (_ ≫ ·) (μ_natural_left (F ⋙ G) f X))
      μIso_hom_natural_right := fun X f => G.map_injective (by
        simp only [map_comp, map_whiskerLeft, preimageIso_hom, map_preimage, Iso.trans_hom,
          Iso.symm_hom, μIso_inv, μIso_hom, Category.assoc, μ_δ_assoc]
        exact congrArg (_ ≫ ·) (μ_natural_right (F ⋙ G) X f))
      associativity := fun X Y Z => G.map_injective (by
        simp only [map_comp, map_whiskerLeft, map_whiskerRight, map_associator, preimageIso_hom,
          map_preimage, Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, Category.assoc, μ_δ_assoc,
          comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, whiskerLeft_μ_δ_assoc]
        exact congrArg (_ ≫ _ ≫ ·) (associativity (F ⋙ G) X Y Z))
      left_unitality := fun X => G.map_injective (by
        simp only [map_comp, map_whiskerRight, map_leftUnitor, preimageIso_hom, map_preimage,
          Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv, εIso_hom, Category.assoc,
          μ_δ_assoc, comp_whiskerRight]
        exact congrArg (_ ≫ _ ≫ ·) (left_unitality (F ⋙ G) X))
      right_unitality := fun X => G.map_injective (by
        simp only [map_comp, map_whiskerLeft, map_rightUnitor, preimageIso_hom, map_preimage,
          Iso.trans_hom, Iso.symm_hom, μIso_inv, μIso_hom, εIso_inv, εIso_hom, Category.assoc,
          μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
        exact congrArg (_ ≫ _ ≫ ·) (right_unitality (F ⋙ G) X)) }

end Functor

namespace Monoidal

variable [MonoidalCategory D] [MonoidalCategory E]

/-- The composite of a monoidal functor with a functor `J` is monoidal if `J` becomes monoidal after
some fully faithful monoidal functor. -/
theorem nonempty_monoidal_comp {C' : Type*} [Category* C'] [MonoidalCategory C]
    [MonoidalCategory C'] (J : C' ⥤ C) (G : C ⥤ D) [G.Full] [G.Faithful] [G.Monoidal]
    [(J ⋙ G).Monoidal] (F : C ⥤ E) [F.Monoidal] : Nonempty (J ⋙ F).Monoidal :=
  letI := J.monoidalOfComp G
  ⟨inferInstance⟩

/-- Two monoidal structures for which a fully faithful functor is monoidal have the same monoidal
functors. -/
theorem nonempty_monoidal_iff (i j : MonoidalCategory C) (G : C ⥤ D) [G.Full] [G.Faithful]
    (hi : letI := i; G.Monoidal) (hj : letI := j; G.Monoidal) (F : C ⥤ E) :
    (letI := i; Nonempty F.Monoidal) ↔ (letI := j; Nonempty F.Monoidal) :=
  ⟨fun ⟨h⟩ => @nonempty_monoidal_comp C D E _ _ _ _ _ C _ i j (𝟭 C) G _ _ hi hj F h,
    fun ⟨h⟩ => @nonempty_monoidal_comp C D E _ _ _ _ _ C _ j i (𝟭 C) G _ _ hj hi F h⟩

end Monoidal

end CategoryTheory

end
