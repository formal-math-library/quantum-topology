import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Limits of module categories over diagrams of points

A diagram of points of a prestack `Y` is a map `a : K ⟶ Y.points` from any simplicial set.  The
limit of the infinity-categories of modules along it is formed as for all the points: the
coCartesian sections of the module family over the simplices of `K` together with an equivalence
of their images with a simplex of points whose algebras are presented by semifree dg algebras.
An arbitrary point is only equivalent to a presented one, and this is why the equivalence is part
of the indexing.  Restriction of sections maps `QCoh Y` to the limit.

## Main definitions

* `DerivedGeometry.Prestack.diagramModules Y a`: the limit of `Mod` along the diagram `a`.
* `DerivedGeometry.Prestack.diagramRestriction Y a`: restriction from `QCoh Y` to this limit.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}}

/-- The simplices of `K` with a family of invertible arrows out of their image under `a`: the
replacement of `K` by a simplicial set over `P` that reaches everything equivalent to an image. -/
noncomputable def equivalentPoints {P : SSet.{u + 1}} (a : K ⟶ P) :
    (K ⊗ (InfinityCat.invertibleArrows P : SSet.{u + 1})).Subcomplex where
  obj d := {x | (fst _ _ ≫ a).app d x = (snd _ _ ≫ InfinityCat.invertibleArrows.ev P 0).app d x}
  map {d d'} φ x hx := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, NatTrans.naturality_apply, NatTrans.naturality_apply,
      hx]

/-- The end of the family of invertible arrows. -/
noncomputable abbrev equivalentPoints.map {P : SSet.{u + 1}} (a : K ⟶ P) :
    (equivalentPoints a : SSet.{u + 1}) ⟶ P :=
  (equivalentPoints a).ι ≫ snd _ _ ≫ InfinityCat.invertibleArrows.ev P 1

/-- The simplicial subset of `K × DGAlgebra k` of the pairs with the same animated algebra. -/
noncomputable def diagramPoints (g : K ⟶ animatedAlgebras k) : (K ⊗ DGAlgebra k).Subcomplex where
  obj d := {x | (fst _ _ ≫ g).app d x = (snd _ _ ≫ toAnimated k).app d x}
  map {d d'} φ x hx := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, NatTrans.naturality_apply, NatTrans.naturality_apply,
      hx]

/-- The dg algebra of a presented simplex of the diagram. -/
noncomputable abbrev diagramPoints.algebra (g : K ⟶ animatedAlgebras k) :
    (diagramPoints g : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (diagramPoints g).ι ≫ snd _ _

/-- The map to pointed finite sets of the coCartesian sections along a diagram. -/
noncomputable abbrev diagramModulesProj [Algebra ℚ k] (g : K ⟶ animatedAlgebras k) :
    (InfinityCat.coCartesianSections (moduleFamilyProj k)
      (diagramPoints.algebra g ▷ InfinityCat.NFin.{u + 1}) : SSet.{u + 1}) ⟶
        InfinityCat.NFin.{u + 1} :=
  InfinityCat.coCartesianSectionsProj (moduleFamilyProj k)
    (diagramPoints.algebra g ▷ InfinityCat.NFin.{u + 1})

namespace Prestack

/-- The limit of the infinity-categories of modules along a diagram `a` of points of `Y`: the
families that give each vertex of the diagram a module over the algebra of its point and each
edge an equivalence with the base change.

See more: gaitsgory-rozenblyum-vol1 p.185
See more: gaitsgory-rozenblyum-vol1 p.181
Convention: a limit of infinity-categories is taken as coCartesian sections; a vertex of the diagram is presented by an invertible arrow from its point to a point whose algebra has a semifree dg algebra as presentation, and likewise for simplices; k contains ℚ; the diagram is any simplicial set over the points. -/
noncomputable abbrev diagramModules [Algebra ℚ k] (Y : Prestack k) (a : K ⟶ Y.points) :
    SSet.{u + 1} :=
  (InfinityCat.underlying (diagramModulesProj (equivalentPoints.map a ≫ Y.proj)) : SSet.{u + 1})

/-- A diagram of points carries its presented simplices to dg points. -/
theorem range_diagramPointsMap_le (Y : Prestack k) (a : K ⟶ Y.points) :
    Subcomplex.range ((diagramPoints (a ≫ Y.proj)).ι ≫ a ▷ DGAlgebra k) ≤ dgPoints Y := by
  rintro d _ ⟨⟨⟨x, R⟩, hx⟩, rfl⟩
  exact hx

/-- The map from the presented simplices of a diagram of points to the dg points. -/
noncomputable def diagramPointsMap (Y : Prestack k) (a : K ⟶ Y.points) :
    (diagramPoints (a ≫ Y.proj) : SSet.{u + 1}) ⟶ dgPoints Y :=
  Subcomplex.lift ((diagramPoints (a ≫ Y.proj)).ι ≫ a ▷ DGAlgebra k) (range_diagramPointsMap_le Y a)

/-- The map to dg points keeps the dg algebra. -/
theorem diagramPointsMap_algebra (Y : Prestack k) (a : K ⟶ Y.points) :
    diagramPointsMap Y a ≫ dgPoints.algebra Y = diagramPoints.algebra (a ≫ Y.proj) := by
  rw [diagramPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]

/-- Restriction of sections from all dg points to those of a diagram of points. -/
noncomputable def diagramRestrictionTensor [Algebra ℚ k] (Y : Prestack k) (a : K ⟶ Y.points) :
    (QCohTensor Y : SSet.{u + 1}) ⟶ InfinityCat.coCartesianSections (moduleFamilyProj k)
      (diagramPoints.algebra (a ≫ Y.proj) ▷ InfinityCat.NFin.{u + 1}) :=
  InfinityCat.coCartesianSectionsRestrict _ _ (diagramPointsMap Y a) ≫
    Subcomplex.homOfLE (le_of_eq (by rw [← comp_whiskerRight, diagramPointsMap_algebra]))

/-- Restriction keeps the pointed finite set. -/
theorem diagramRestrictionTensor_proj [Algebra ℚ k] (Y : Prestack k) (a : K ⟶ Y.points) :
    diagramRestrictionTensor Y a ≫ diagramModulesProj (a ≫ Y.proj) = qcohProj Y :=
  InfinityCat.coCartesianSectionsRestrict_proj (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (diagramPointsMap Y a)

/-- Restriction carries sheaves to families of modules along the diagram. -/
theorem range_diagramRestriction_le [Algebra ℚ k] (Y : Prestack k) (a : K ⟶ Y.points) :
    Subcomplex.range ((QCoh Y).ι ≫ diagramRestrictionTensor Y a) ≤
      InfinityCat.underlying (diagramModulesProj (a ≫ Y.proj)) := by
  rintro d _ ⟨⟨x, hx⟩, rfl⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (diagramRestrictionTensor_proj Y a) d) x
  exact Set.mem_of_eq_of_mem (s := (Subcomplex.ofSimplex (InfinityCat.NFin.pt 1)).obj d) h hx

/-- The restriction functor from `QCoh(Y)` to the limit of the module categories along a diagram
`a` of points of `Y`: a family on all presented points is read at the presented points equivalent
to the images of the simplices of the diagram.

See more: gaitsgory-rozenblyum-vol1 p.185 -/
noncomputable def diagramRestriction [Algebra ℚ k] (Y : Prestack k) (a : K ⟶ Y.points) :
    (QCoh Y : SSet.{u + 1}) ⟶ diagramModules Y a :=
  Subcomplex.lift ((QCoh Y).ι ≫ diagramRestrictionTensor Y (equivalentPoints.map a))
    (range_diagramRestriction_le Y (equivalentPoints.map a))

end Prestack

end DerivedGeometry
