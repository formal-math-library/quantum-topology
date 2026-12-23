/-
The reading of the surfaces without marks in a map on marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.FamiliesReading
import Canon.Bridge.Proofs.FactorizationHomology.Reading.ReadingComap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading

/-!
# Surfaces without marks in the reading of marked surfaces

The reading of a map on marked surfaces, at the families without marks, is the reading of its
composite with the inclusion of the surfaces without marks.

## Main definitions

* `FactorizationHomology.Bridge.unmarkedFamilies`: families of surfaces as families without marks.

## Main results

* `FactorizationHomology.Bridge.readObj_unmarkedFamilies`.
* `FactorizationHomology.Bridge.comap_markedReading_unmarkedFamilies`.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor DiskFunctor MarkedPointSurface

/-- The functor of families of the inclusion of the surfaces without marks. -/
abbrev unmarkedFamFunctor :=
  famFunctor (U' := MarkedPointSurface.forget.{w + 1})
    (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor

/-- Families of surfaces as families of marked surfaces without marks. -/
def unmarkedFamilies : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) ⥤ coveringClass.{w + 1}.Wide where
  obj X := ⟨unmarkedFamFunctor.obj X⟩
  map {X Y} F := ⟨unmarkedFamFunctor.map F, coversMarks_of_marks_eq_empty _ fun _ => rfl⟩
  map_id X := Subtype.ext (unmarkedFamFunctor.map_id X)
  map_comp {X Y Z} F G := Subtype.ext (unmarkedFamFunctor.map_comp F G)

theorem continuous_unmarkedFamilies_map (X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) :
    Continuous fun F : X ⟶ Y => unmarkedFamilies.map F :=
  continuous_induced_rng.2
    (continuous_famFunctor_map (U' := MarkedPointSurface.forget.{w + 1})
      (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor
      continuous_unmarkedFunctor_map X Y)

/-- The inclusion sends the triangle of morphisms of families to that of their images. -/
theorem app_unmarked_partTriangle
    {X Y Z : {_X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) // True}} (a : X.1 ⟶ Y.1) (b : Y.1 ⟶ Z.1)
    {c : X.1 ⟶ Z.1} (γ : Path c (a ≫ b)) :
    ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked).app (op ⦋2⦌)
        (partTriangle (P := fullPart IsFamily.{w}) a b γ).simplex =
      (partTriangle (P := coveringPart.{w})
        (X := DiskFunctor.comapObj unmarkedFamilies (fun _ _ => trivial) X)
        (Y := DiskFunctor.comapObj unmarkedFamilies (fun _ _ => trivial) Y)
        (Z := DiskFunctor.comapObj unmarkedFamilies (fun _ _ => trivial) Z)
        (unmarkedFamilies.map a) (unmarkedFamilies.map b)
        ((γ.map (continuous_unmarkedFamilies_map X.1 Z.1)).cast rfl
          (unmarkedFamilies.map_comp a b).symm)).simplex := by
  refine Subtype.ext ?_
  refine (OperadicNerve.nerveMap_triangle continuous_unmarkedFunctor_map _ _ _).trans ?_
  exact OperadicNerve.triangle_congr rfl rfl fun t => rfl

/-- The categories of the composite with the inclusion are those at families without marks. -/
theorem readObj_unmarkedFamilies {k : Type w} [CommRing k]
    (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
    (X : {_X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) // True}) :
    readObj (familiesData (Mkd2Op.unmarked ≫ 𝔾)) X =
      readObj (markedData 𝔾) ⟨unmarkedFamilies.obj X.1, trivial⟩ := by
  refine (congrArg (readObj · X) (CellMap.ofHom_comp 𝔾
    ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked))).trans ?_
  exact (heq_of_tri_eq (tri_comap_partTriangle (P := fullPart IsFamily.{w}) (P₂ := coveringPart.{w})
    (CellMap.ofHom 𝔾) ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked) unmarkedFamilies
    continuous_unmarkedFamilies_map (fun _ _ => trivial) app_unmarked_partTriangle (𝟙 X.1) (𝟙 X.1)
    ((Path.refl (𝟙 X.1)).cast rfl (Category.comp_id _))
    ((Path.refl (unmarkedFamilies.map (𝟙 X.1))).cast rfl
      ((unmarkedFamilies.map_comp _ _).symm.trans
        (congrArg unmarkedFamilies.map (Category.comp_id _))))
    rfl rfl fun _ => rfl)).1

/-- At the families without marks the reading is that of the composite with the inclusion. -/
theorem comap_markedReading_unmarkedFamilies {k : Type w} [CommRing k]
    (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) :
    (markedReading 𝔾).comap (hC := (fullPart IsFamily.{w}).continuous_comp) unmarkedFamilies
        continuous_unmarkedFamilies_map (fun _ _ => trivial) =
      familiesReading (Mkd2Op.unmarked ≫ 𝔾) := by
  refine (readFunctor_comap (P := fullPart IsFamily.{w}) (P₂ := coveringPart.{w}) (CellMap.ofHom 𝔾)
    ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked) unmarkedFamilies
    continuous_unmarkedFamilies_map (fun _ _ => trivial)
    app_unmarked_partTriangle).symm.trans ?_
  exact congrArg readFunctor (CellMap.ofHom_comp 𝔾 _).symm

end FactorizationHomology.Bridge

end
