/-
Restriction of relative sections.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Restriction of relative sections

Sections that are given on part of their domain restrict along a map of domains that takes the
part to the part, with the maps restricting.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.restrictSections`, with `lift_restrictSections`.
* `FieldTheoryResults.DefectTriple.relativeSections_ext`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat MonoidalClosed

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A A' W W' V S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S} {v' : W' ⟶ S}
  {P : (W ⟶ V) → Prop} {P' : (W' ⟶ V) → Prop} {m : A ⟶ W} {m' : A' ⟶ W'}
  {B : A ⟶ V} {B' : A' ⟶ V}

/-- Restriction of relative sections along a map of their domains. -/
def restrictSections (j : W' ⟶ W) (hv : j ≫ v = v') (a : A' ⟶ A) (ha : m' ≫ j = a ≫ m)
    (hB : a ≫ B = B') (hP : ∀ g : W ⟶ V, g ≫ q = v → P g → P' (j ≫ g)) :
    (relativeSections q v P m B : SSet.{u}) ⟶ (relativeSections q v' P' m' B' : SSet.{u}) :=
  Subcomplex.lift (curry (j ▷ _ ≫ uncurry (relativeSections q v P m B).ι))
    (range_curry_le_relativeSections _
      (by rw [Category.assoc, uncurry_relativeSections_comp, whiskerRight_fst_assoc, hv])
      (by rw [← comp_whiskerRight_assoc, ha, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc, hB])
      fun y => by
        rw [lift_whiskerRight_assoc, Category.id_comp]
        have e : lift j (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι =
            j ≫ lift (𝟙 W) (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι := by
          rw [comp_lift_assoc, Category.comp_id, comp_const]
        rw [e]
        exact hP _ (relativeSections_vertex y).2 (relativeSections_vertex y).1)

variable (j : W' ⟶ W) (hv : j ≫ v = v') (a : A' ⟶ A) (ha : m' ≫ j = a ≫ m)
    (hB : a ≫ B = B') (hP : ∀ g : W ⟶ V, g ≫ q = v → P g → P' (j ≫ g))

/-- The family of restricted sections. -/
theorem whiskerLeft_restrictSections :
    W' ◁ restrictSections j hv a ha hB hP ≫ uncurry (relativeSections q v' P' m' B').ι =
      j ▷ _ ≫ uncurry (relativeSections q v P m B).ι := by
  rw [← uncurry_natural_left, restrictSections, Subcomplex.lift_ι, uncurry_curry]

/-- The map of a restricted section. -/
theorem lift_restrictSections (x : (relativeSections q v P m B : SSet.{u}) _⦋0⦌) :
    lift (𝟙 W') (SSet.const ((restrictSections j hv a ha hB hP).app _ x)) ≫
        uncurry (relativeSections q v' P' m' B').ι =
      j ≫ lift (𝟙 W) (SSet.const x) ≫ uncurry (relativeSections q v P m B).ι := by
  rw [← const_comp, ← lift_whiskerLeft_assoc, whiskerLeft_restrictSections,
    lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]

/-- A relative section is its map. -/
theorem relativeSections_ext {x y : (relativeSections q v P m B : SSet.{u}) _⦋0⦌}
    (h : lift (𝟙 W) (SSet.const x) ≫ uncurry (relativeSections q v P m B).ι =
      lift (𝟙 W) (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι) : x = y :=
  Subtype.ext ((homVertexEquiv W V).symm.injective
    ((homVertexEquiv_symm_app_eq_lift_comp_uncurry (relativeSections q v P m B).ι x).trans
      (h.trans (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ y).symm)))

end FieldTheoryResults.DefectTriple

end
