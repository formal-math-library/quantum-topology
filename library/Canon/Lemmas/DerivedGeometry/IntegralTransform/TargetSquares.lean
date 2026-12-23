import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps

/-!
# The squares of a change of the target factor

A map `v : U' ⟶ U` over `V` acts on fibre products and on path replacements by keeping the point
of `X`, respectively of `V`, and the path; the square with the maps to the path replacements
commutes strictly.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.toPathReplacement_mapRight`
* `DerivedGeometry.Prestack.fibreProduct.mapRight_proj`
-/

universe u

open CategoryTheory Limits SSet

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] {X U U' V : Prestack k} (f : X ⟶ V) {g : U ⟶ V} {g' : U' ⟶ V}
  (v : U' ⟶ U) (h : v ≫ g = g')

/-- The change of the second factor keeps the start of a path. -/
theorem mapRight_proj : mapRight (𝟙 V) v h ≫ pathReplacement.proj g = pathReplacement.proj g' :=
  mapRight_fst v h

/-- The square of a change of the second factor with the maps to the path replacements. -/
theorem toPathReplacement_mapRight :
    toPathReplacement f g' ≫ mapRight (𝟙 V) v h = mapRight f v h ≫ toPathReplacement f g := by
  refine hom_ext ?_ ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapRight_fst v h)).trans
      (toPathReplacement_fst f g'))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (toPathReplacement_fst f g)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f) (mapRight_fst v h))))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapRight_snd v h)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (toPathReplacement_snd f g'))))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toPathReplacement_snd f g)).trans
          (mapRight_snd v h))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg ((toPathReplacement f g').hom.left ≫ ·)
      (mapRight_path (f := 𝟙 V) v h)).trans (toPathReplacement_path f g'))).trans
        ((Category.assoc _ _ _).trans ((congrArg ((mapRight f v h).hom.left ≫ ·)
          (toPathReplacement_path f g)).trans (mapRight_path v h))).symm

end DerivedGeometry.Prestack.fibreProduct
