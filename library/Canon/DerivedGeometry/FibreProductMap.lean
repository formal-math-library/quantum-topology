import Canon.DerivedGeometry.PrestackFibreProduct

/-!
# Maps of fibre products of prestacks

A map over `V` of the second factor of a fibre product of prestacks induces a map of the fibre
products.  In particular the fibre product of `f : X ⟶ V` and `g : U ⟶ V` maps to that of `f` and
the identity of `V`, the space of paths out of the image of `f`, by composition with `g`; this
makes the square of the two maps to `V` commute strictly.  A pair of maps with equal composites to
`V` gives a map to the fibre product by constant paths, such as the diagonal.

## Main definitions

* `DerivedGeometry.Prestack.fibreProduct.mapRight f u h`: the induced map.
* `DerivedGeometry.Prestack.fibreProduct.lift a b h`: the map from a strict cone.
-/

universe u

open CategoryTheory Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U U' V : Prestack k} (f : X ⟶ V)

/-- A map `v : U' ⟶ U` with `v ≫ g = g'` sends a triple of a point of `X`, a point of `U'` and a
path between their images to the triple with the image of the second point in `U`.

See more: standard textbooks -/
noncomputable def fibreProduct.mapRight {g : U ⟶ V} {g' : U' ⟶ V} (v : U' ⟶ U)
    (h : v ≫ g = g') : fibreProduct f g' ⟶ fibreProduct f g :=
  ObjectProperty.homMk (Over.homMk
    (pullback.map (InfinityCat.imagesOfPair f.hom g'.hom) (VerticalPath.ends V.obj.hom)
      (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends V.obj.hom)
      (pullback.map X.obj.hom U'.obj.hom X.obj.hom U.obj.hom (𝟙 _) v.hom.left (𝟙 _)
        (by simp) (by simp))
      (𝟙 _) (𝟙 _)
      (by
        subst h
        rw [Category.comp_id]
        apply pullback.hom_ext
        · simp [InfinityCat.imagesOfPair]
          erw [pullback.lift_fst, pullback.lift_fst]
          rw [← Category.assoc]
          erw [pullback.lift_fst]
          simp
        · simp [InfinityCat.imagesOfPair]
          erw [pullback.lift_snd, pullback.lift_snd]
          rw [← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _)]
          erw [pullback.lift_snd]
          simp)
      (by simp))
    (by
      change _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ X.obj.hom =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ X.obj.hom
      erw [pullback.lift_fst_assoc]
      rw [Category.assoc]
      congr 1
      erw [pullback.lift_fst_assoc]
      simp))

variable {f}

/-- Maps to the two factors with equal composites to `V` give a map to the fibre product, with
constant paths.

See more: standard textbooks -/
noncomputable def fibreProduct.lift {g : U ⟶ V} {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U)
    (h : a ≫ f = b ≫ g) : T ⟶ fibreProduct f g :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift a.hom b.hom
    (congrArg InducedCategory.Hom.hom h))

end DerivedGeometry.Prestack
