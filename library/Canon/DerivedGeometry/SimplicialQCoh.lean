import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.DerivedGeometry.SimplicialModuleFamily
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Quasi-coherent sheaves over an arbitrary commutative ring

Over any commutative ring `k` animated algebras are presented by simplicial commutative algebras.
A point of a prestack `Y` with such a presentation of its algebra is a simplicial point, and
`QC(Y)` is the infinity-category of coCartesian sections over these points of the family of
modules over simplicial algebras: the limit of the categories of modules over the points.  It
comes with its pointwise symmetric monoidal structure and with pullback along maps of prestacks.

## Main definitions

* `DerivedGeometry.Prestack.simplicialPointsOf Y`: the simplicial points of `Y`.
* `DerivedGeometry.Prestack.QCTensor Y`, with `qcProj Y` to pointed finite sets.
* `DerivedGeometry.Prestack.QC Y`: the underlying infinity-category.
* `DerivedGeometry.Prestack.qcPullback f`: pullback along a map of prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The pairs of a point of `Y` and a simplicial algebra with the same animated algebra: the
affines over `Y`, with their algebras presented by simplicial ones. `QC(Y)` is the limit of the
infinity-categories of modules over these algebras:
`DerivedGeometry.Prestack.exists_isEquivalence_limit_modules`.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: an affine over Y is a point with a presentation of its algebra by a simplicial commutative algebra. -/
noncomputable def simplicialPointsOf (Y : Prestack k) :
    (Y.points ⊗ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})).Subcomplex :=
  fibreProduct Y.proj (animatedAlgebras.ofSimplicialAlgebraFunctor k)

/-- The simplicial algebra of a simplicial point. -/
noncomputable abbrev simplicialPointsOf.algebra (Y : Prestack k) :
    (simplicialPointsOf Y : SSet.{u + 1}) ⟶ nerve (SimplicialObject (CommAlgCat.{u} k)) :=
  (simplicialPointsOf Y).ι ≫ snd _ _

/-- A map of prestacks carries simplicial points to simplicial points. -/
theorem range_simplicialPointsMap_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((simplicialPointsOf X).ι ≫ Hom.points f ▷ _) ≤ simplicialPointsOf Y := by
  rintro d _ ⟨⟨⟨x, B⟩, hx⟩, rfl⟩
  change Y.proj.app d ((Hom.points f).app d x) = _
  rw [← NatTrans.comp_app_apply, Hom.points_proj]
  exact hx

/-- The map that a map of prestacks induces on simplicial points. -/
noncomputable def simplicialPointsMap {X Y : Prestack k} (f : X ⟶ Y) :
    (simplicialPointsOf X : SSet.{u + 1}) ⟶ simplicialPointsOf Y :=
  Subcomplex.lift ((simplicialPointsOf X).ι ≫ Hom.points f ▷ _) (range_simplicialPointsMap_le f)

/-- The map of simplicial points keeps the simplicial algebra. -/
theorem simplicialPointsMap_algebra {X Y : Prestack k} (f : X ⟶ Y) :
    simplicialPointsMap f ≫ simplicialPointsOf.algebra Y = simplicialPointsOf.algebra X := by
  rw [simplicialPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]

/-- The total space of the symmetric monoidal infinity-category `QC(Y)` of quasi-coherent
sheaves on a prestack over any commutative ring: over a pointed finite set, the families of
tuples of modules at the simplicial points of `Y` that send every map of points to a coCartesian
edge, that is, to an equivalence with the base change.  The underlying infinity-category is the
limit of those of modules over all the affines over `Y`
(`DerivedGeometry.Prestack.exists_isEquivalence_limit_modules`), and tensor products are those of
the values at each of them (`DerivedGeometry.Prestack.isSymmetricMonoidal_qcTensor`).

See more: ben-zvi-francis-nadler-integral-transforms p.17 ; ben-zvi-francis-nadler-integral-transforms p.16
Convention: k is any commutative ring and derived algebras are simplicial ones; the limit over affines is taken as the coCartesian sections over the points presented by simplicial algebras, with the pointwise tensor product. -/
noncomputable def QCTensor (Y : Prestack k) :
    ((ihom (simplicialPointsOf Y : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
      InfinityCat.NFin.{u + 1}).Subcomplex :=
  InfinityCat.coCartesianSections (simplicialModuleFamilyProj k)
    (simplicialPointsOf.algebra Y ▷ InfinityCat.NFin.{u + 1})

/-- The map of `QC(Y)` to pointed finite sets, which makes it a symmetric monoidal
infinity-category. The tensor product is that of modules at every point:
`DerivedGeometry.Prestack.isSymmetricMonoidal_qcTensor`.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: symmetric monoidal infinity-categories lie over the nerve of pointed finite sets. -/
noncomputable abbrev qcProj (Y : Prestack k) :
    (QCTensor Y : SSet.{u + 1}) ⟶ InfinityCat.NFin.{u + 1} :=
  (QCTensor Y).ι ≫ snd _ _

/-- The infinity-category `QC(Y)` of quasi-coherent sheaves on a prestack over any commutative
ring: the families that give each point a module over its algebra and each map of points an
equivalence with the base change.  It is the limit of the infinity-categories of modules over all
the affines over `Y` (`DerivedGeometry.Prestack.exists_isEquivalence_limit_modules`).

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: k is any commutative ring; the limit over affines is taken as coCartesian sections over the points presented by simplicial algebras. -/
noncomputable abbrev QC (Y : Prestack k) : (QCTensor Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.underlying (qcProj Y)

/-- The pullback `f^*` of quasi-coherent sheaves along a map of prestacks, on the symmetric
monoidal infinity-categories: restriction of sections along the map of points. The value of `f^* F`
at an affine over `X` is that of `F` at the same affine over `Y`
(`DerivedGeometry.Prestack.qcPullback_comp_eval`). The whole family of values of `f^* F`, with its
comparisons, is that of `F` restricted along the map of points
(`DerivedGeometry.Prestack.qcPullback_ι`), and `(f ≫ g)^*` is `g^*` followed by `f^*`
(`DerivedGeometry.Prestack.qcPullback_comp`). It is a symmetric monoidal functor
(`DerivedGeometry.Prestack.isSymmetricMonoidal_qcPullback`).

See more: ben-zvi-francis-nadler-integral-transforms p.17 -/
noncomputable def qcPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (QCTensor Y : SSet.{u + 1}) ⟶ QCTensor X :=
  InfinityCat.coCartesianSectionsRestrict _ _ (simplicialPointsMap f) ≫
    Subcomplex.homOfLE (le_of_eq (by
      rw [QCTensor, ← comp_whiskerRight, simplicialPointsMap_algebra]))

/-- Pullback lies over pointed finite sets. -/
theorem qcPullback_proj {X Y : Prestack k} (f : X ⟶ Y) : qcPullback f ≫ qcProj X = qcProj Y :=
  InfinityCat.coCartesianSectionsRestrict_proj (simplicialModuleFamilyProj k)
    (simplicialPointsOf.algebra Y ▷ InfinityCat.NFin.{u + 1}) (simplicialPointsMap f)

end DerivedGeometry.Prestack
