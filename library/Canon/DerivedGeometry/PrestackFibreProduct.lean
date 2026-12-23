import Canon.DerivedGeometry.PullbackHomotopy
import Canon.InfinityCat.FibrewisePaths

/-!
# Fibre products of prestacks

The fibre product of two maps of prestacks has as points the triples of two points and a path
between their images.  The path gives a natural transformation between the two ways of pulling
quasi-coherent sheaves back to the fibre product.

## Main definitions

* `DerivedGeometry.Prestack.fibreProduct f g`: the fibre product, with its projections
  `fibreProduct.fst` and `fibreProduct.snd`.
* `DerivedGeometry.Prestack.fibreProduct.pullbackTransformation f g`: the transformation between
  the two composite pullbacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The *fibre product* of two maps of prestacks `f : X ⟶ V` and `g : U ⟶ V`: over an animated
algebra its points are the triples of a point of `X`, a point of `U` and a path from the image of
the first to the image of the second, the homotopy fibre product of the spaces of points
(`DerivedGeometry.Prestack.fibreProduct.exists_iso_hoPullback`). Two maps to `X` and `U` with a path
between their images in `V` come from exactly one map to it
(`DerivedGeometry.Prestack.fibreProduct.existsUnique_hom`). The space of maps from a prestack to it
is the homotopy fibre product of the spaces of maps to `X` and `U`
(`DerivedGeometry.Prestack.fibreProduct.exists_iso_mapOver`).

See more: standard textbooks
Convention: fibre products are those of functors to spaces, modelled by fibrewise paths on the left fibrations; the path runs from the image in the first argument to the image in the second. -/
noncomputable def fibreProduct : Prestack k :=
  ⟨InfinityCat.pathFibreProduct f.hom g.hom,
    InfinityCat.pathFibreProduct.leftFibrations_hom f.hom g.hom X.property U.property V.property⟩

/-- The first projection of the fibre product. Over every animated algebra it is the first
projection of the homotopy fibre product of the spaces of points
(`DerivedGeometry.Prestack.fibreProduct.exists_iso_hoPullback`). A map to the fibre product is given
by its composites with the two projections and the path between their images:
`DerivedGeometry.Prestack.fibreProduct.existsUnique_hom`.

See more: standard textbooks -/
noncomputable def fibreProduct.fst : fibreProduct f g ⟶ X :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.fst _ _)

/-- The second projection of the fibre product. Over every animated algebra it is the second
projection of the homotopy fibre product of the spaces of points
(`DerivedGeometry.Prestack.fibreProduct.exists_iso_hoPullback`). A map to the fibre product is given
by its composites with the two projections and the path between their images:
`DerivedGeometry.Prestack.fibreProduct.existsUnique_hom`. The space of maps from a prestack to the
fibre product is the homotopy fibre product of the spaces of maps to `X` and `U`, and composing with
this map is its second projection (`DerivedGeometry.Prestack.fibreProduct.exists_iso_mapOver`).

See more: standard textbooks -/
noncomputable def fibreProduct.snd : fibreProduct f g ⟶ U :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.snd _ _)

/-- The paths of the fibre product lie over constant paths of animated algebras. -/
theorem fibreProduct.homotopy_proj :
    InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ V.proj =
      CartesianMonoidalCategory.fst _ _ ≫ (fibreProduct f g).proj := by
  unfold InfinityCat.pathFibreProduct.homotopy
  erw [Category.assoc, VerticalPath.ev_comp,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]
  rw [← VerticalPath.source_comp, ← VerticalPath.ends_fst]
  erw [Category.assoc, ← Limits.pullback.condition_assoc]
  congr 2
  erw [Limits.pullback.lift_fst_assoc]
  rw [Category.assoc, Over.w f.hom]

/-- The natural transformation between the two composite pullbacks to the fibre product: from
pullback along the first projection followed by `f` to pullback along the second projection
followed by `g`, given at each point of the fibre product by its path.

See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: the commutation of the square of pullbacks is recorded as the transformation induced by the paths that are part of the points of the fibre product. -/
noncomputable def fibreProduct.pullbackTransformation [Algebra ℚ k] :
    (QCoh V : SSet.{u + 1}) ⊗ Δ[1] ⟶ QCoh (fibreProduct f g) :=
  pullbackHomotopy (X := fibreProduct f g)
    (InfinityCat.pathFibreProduct.homotopy f.hom g.hom) (fibreProduct.homotopy_proj f g)

end DerivedGeometry.Prestack
