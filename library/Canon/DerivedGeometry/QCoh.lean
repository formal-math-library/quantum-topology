import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Quasi-coherent sheaves on a prestack

For a commutative ring `k` containing `ℚ`, animated `k`-algebras are modelled by semifree
connective commutative dg algebras, and their modules form a family of symmetric monoidal
infinity-categories over these.  A quasi-coherent sheaf on a prestack `Y` is a coCartesian
section of this family over the dg points of `Y`: it gives each point a module over its algebra
and each map of points a coherent equivalence with the base change.  These sections form a
simplicial set over pointed finite sets, the pointwise symmetric monoidal structure.

## Main definitions

* `DerivedGeometry.Prestack.dgPoints Y`: the points of `Y` over semifree dg algebras.
* `DerivedGeometry.Prestack.QCohTensor Y`, with `qcohProj Y` to pointed finite sets.
* `DerivedGeometry.Prestack.QCoh Y`: its underlying infinity-category.
* `DerivedGeometry.Prestack.pullback f`: pullback along a map of prestacks.
* `DerivedGeometry.Prestack.evaluation Y y`: the module of a sheaf at a dg point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The points of `Y` with a semifree dg algebra presenting their algebra: the simplicial subset
of `Y.points × DGAlgebra k` of the pairs with the same animated algebra.  Over the source's ground
field, which has characteristic zero, they are the points of `Y`: the map that forgets the dg
algebra is an equivalence (`DerivedGeometry.Prestack.isEquivalence_dgPoints_points`).  Here `k` is
any commutative ring, and unless it contains `ℚ` nothing is claimed of this simplicial set.

See more: gaitsgory-rozenblyum-vol1 p.178
Convention: the source's pairs of an affine scheme and a map to Y, the affine scheme given by a semifree connective commutative dg algebra. -/
noncomputable def dgPoints (Y : Prestack k) : (Y.points ⊗ DGAlgebra k).Subcomplex where
  obj d := {x | (fst _ _ ≫ Y.proj).app d x = (snd _ _ ≫ toAnimated k).app d x}
  map {d d'} φ x hx := by
    rw [Set.mem_preimage, Set.mem_ofPred_eq, NatTrans.naturality_apply, NatTrans.naturality_apply,
      hx]

/-- The dg algebra of a dg point. With it the dg points are the fibre product of the points of `Y`
and the semifree dg algebras over the animated algebras
(`DerivedGeometry.Prestack.isPullback_dgPoints`), so they are a left fibration over the dg algebras
(`DerivedGeometry.Prestack.leftFibrations_dgPointsAlgebra`).

See more: gaitsgory-rozenblyum-vol1 p.178
Convention: affine schemes are written through their algebras, so maps of points go along maps of algebras. -/
noncomputable abbrev dgPoints.algebra (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (dgPoints Y).ι ≫ snd _ _

/-- A map of prestacks carries dg points to dg points. -/
theorem range_dgPointsMap_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((dgPoints X).ι ≫ Hom.points f ▷ DGAlgebra k) ≤ dgPoints Y := by
  rintro d _ ⟨⟨⟨x, R⟩, hx⟩, rfl⟩
  change Y.proj.app d ((Hom.points f).app d x) = (toAnimated k).app d R
  rw [← NatTrans.comp_app_apply, Hom.points_proj]
  exact hx

/-- The map that a map of prestacks induces on dg points. -/
noncomputable def dgPointsMap {X Y : Prestack k} (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ⟶ dgPoints Y :=
  Subcomplex.lift ((dgPoints X).ι ≫ Hom.points f ▷ DGAlgebra k) (range_dgPointsMap_le f)

/-- The map of dg points keeps the dg algebra. -/
theorem dgPointsMap_algebra {X Y : Prestack k} (f : X ⟶ Y) :
    dgPointsMap f ≫ dgPoints.algebra Y = dgPoints.algebra X := by
  rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]

/-- The total space of the symmetric monoidal infinity-category `QCoh(Y)` of quasi-coherent
sheaves: over a pointed finite set, the families of tuples of modules at the dg points of `Y`
that send every map of points to a coCartesian edge, that is, to an equivalence with the base
change.  The underlying infinity-category is the limit of the infinity-categories of modules over
the affines over `Y` (`DerivedGeometry.Prestack.exists_isEquivalence_limit_dgModules`).  Tensor
products are taken at each point: an edge is coCartesian over the pointed finite sets exactly if its
values at all points of `Y` are (`FurtherNotions.SheafLimits.isCoCartesianEdge_qcohProj_iff`).  The
source's `QCoh(Y)` is a symmetric monoidal DG category; here the action of complexes is no part of
the structure, it is the notion `sheafModule`.

See more: gaitsgory-rozenblyum-vol1 p.181 ; gaitsgory-rozenblyum-vol1 p.196
Convention: the source's symmetric monoidal structure on QCoh(Y) is given by its total simplicial set over pointed finite sets, whose fibre over the set with one element is QCoh(Y) itself; k contains ℚ, and animated algebras are presented by semifree connective commutative dg algebras, over which the modules form the family; so the points range over the points of Y with such a presentation of their algebra; a limit of infinity-categories is taken as its coCartesian sections; the action of complexes, which makes QCoh(Y) a DG category, is no part of the structure, it is the notion `sheafModule`. -/
noncomputable def QCohTensor [Algebra ℚ k] (Y : Prestack k) :
    ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗ InfinityCat.NFin.{u + 1}).Subcomplex :=
  InfinityCat.coCartesianSections (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})

/-- The map of `QCoh(Y)` to pointed finite sets, the structure map of its pointwise symmetric
monoidal structure.

See more: gaitsgory-rozenblyum-vol1 p.180 ; gaitsgory-rozenblyum-vol1 p.196
Convention: a symmetric monoidal structure is given as the map of its total simplicial set to pointed finite sets. -/
noncomputable abbrev qcohProj [Algebra ℚ k] (Y : Prestack k) :
    (QCohTensor Y : SSet.{u + 1}) ⟶ InfinityCat.NFin.{u + 1} :=
  InfinityCat.coCartesianSectionsProj (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})

/-- The infinity-category underlying the DG category `QCoh(Y)` of quasi-coherent sheaves on a
prestack `Y`: the families that give each point a module over its algebra and each map of points
an equivalence with the base change.  It is the limit of the infinity-categories of modules over the
points of `Y`, the evaluations being the projections of the limit
(`DerivedGeometry.qcoh_is_limit_over_points_proved`).  It is the limit of the infinity-categories of
modules over the affines over `Y` (`DerivedGeometry.Prestack.exists_isEquivalence_limit_dgModules`).

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: the limit of the categories of modules over the points is taken as the coCartesian sections of the module family over the points presented by semifree dg algebras, for k containing ℚ; its structure of a DG category, the action of complexes, is the notion `sheafModule`. -/
noncomputable abbrev QCoh [Algebra ℚ k] (Y : Prestack k) : (QCohTensor Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.underlying (qcohProj Y)

/-- The pullback `f^*` of quasi-coherent sheaves along a map of prestacks, as a symmetric monoidal
functor: restriction of sections along the map of points. Its value at a point `x` of `X` is the
value of the sheaf at the image of `x`, as for the map of limits in the source:
`DerivedGeometry.Prestack.pullback_evaluation_ι`. Along a map to an affine prestack it is the base
change of modules: `DerivedGeometry.Prestack.exists_pullback_evaluation_baseChange`.

See more: gaitsgory-rozenblyum-vol1 p.180 ; gaitsgory-rozenblyum-vol1 p.196
Convention: the functor is given on the total simplicial sets of the symmetric monoidal structures; on the single sheaves it is `underlyingPullback`; the action of complexes, for which f^* is linear, is no part of it. -/
noncomputable def pullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    (QCohTensor Y : SSet.{u + 1}) ⟶ QCohTensor X :=
  InfinityCat.coCartesianSectionsRestrict _ _ (dgPointsMap f) ≫
    Subcomplex.homOfLE (le_of_eq (by
      rw [QCohTensor, ← comp_whiskerRight, dgPointsMap_algebra]))

/-- Pullback lies over pointed finite sets. -/
theorem pullback_proj [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    pullback f ≫ qcohProj X = qcohProj Y :=
  InfinityCat.coCartesianSectionsRestrict_proj (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (dgPointsMap f)

/-- The symmetric monoidal functor `y^*` of quasi-coherent sheaves at a dg point `y`, a map to `Y`
from `Spec` of its algebra: the value of a sheaf at `y`, a module over the algebra of `y`.

See more: gaitsgory-rozenblyum-vol1 p.181 ; gaitsgory-rozenblyum-vol1 p.196
Convention: the functor is given on the total simplicial sets of the symmetric monoidal structures, as tensor products are formed at each point; on the single sheaves it is `underlyingEvaluation`, the source's value of a sheaf at a point; the action of complexes, for which it is linear, is no part of it. -/
noncomputable def evaluation [Algebra ℚ k] (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (QCohTensor Y : SSet.{u + 1}) ⟶ Mod ((dgPoints.algebra Y).app _ y) :=
  Subcomplex.lift (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) y)
    (InfinityCat.range_le_fibre _ _ _ (by
      rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc,
        ← moduleFamilyProj, InfinityCat.coCartesianSectionsEval_comp, Category.assoc,
        whiskerRight_fst, lift_fst_assoc, SSet.const_comp]))

/-- Evaluation lies over pointed finite sets. -/
theorem evaluation_proj [Algebra ℚ k] (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    evaluation Y y ≫ modProj _ = qcohProj Y := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
  have h := InfinityCat.coCartesianSectionsEval_comp (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) y =≫ snd _ _
  rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd] at h
  exact h

/-- The modules over the points of `Y`: the pairs of a dg point and a module over its algebra, a
simplicial subset of the product of the dg points and the family of modules.  It is the base change
of the family of all modules along the algebras of the points
(`DerivedGeometry.Prestack.isPullback_modulesOverPoints`).  As for the dg points, nothing is claimed
unless the ring `k` contains `ℚ`.

See more: gaitsgory-rozenblyum-vol1 p.178
Convention: the diagram of the categories of modules over the points, whose limit is QCoh(Y), as its total simplicial set over the points; the modules are the tuples of length one. -/
noncomputable def modulesOverPoints (Y : Prestack k) :
    ((dgPoints Y : SSet.{u + 1}) ⊗ moduleFamily k).Subcomplex where
  obj d := {x | (fst _ _ ≫ dgPoints.algebra Y).app d x =
      (snd _ _ ≫ moduleFamilyToAlgebra k).app d x ∧
    (snd (dgPoints Y : SSet.{u + 1}) (moduleFamily k)).app d x ∈ (InfinityCat.fibre (moduleFamilyToNFin k)
      (InfinityCat.NFin.pt.{u + 1} 1)).obj d}
  map {d d'} φ x hx := by
    refine ⟨?_, ?_⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx.1]
    · rw [NatTrans.naturality_apply]
      exact (InfinityCat.fibre (moduleFamilyToNFin k) _).map φ hx.2

/-- The dg point of a module over a point.

See more: gaitsgory-rozenblyum-vol1 p.178 -/
noncomputable abbrev modulesOverPoints.proj (Y : Prestack k) :
    (modulesOverPoints Y : SSet.{u + 1}) ⟶ dgPoints Y :=
  (modulesOverPoints Y).ι ≫ fst _ _

/-- The module of a module over a point, in the family of all modules.

See more: gaitsgory-rozenblyum-vol1 p.178 -/
noncomputable abbrev modulesOverPoints.module (Y : Prestack k) :
    (modulesOverPoints Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  (modulesOverPoints Y).ι ≫ snd _ _

/-- The functor of infinity-categories underlying the pullback `f^*` of quasi-coherent sheaves
along a map of prestacks.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: QCoh(Y) and f^* are taken as the infinity-category and the functor underlying the source's DG category and functor of DG categories; the action of complexes, for which f^* is linear, is no part of them. -/
noncomputable def underlyingPullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    (QCoh Y : SSet.{u + 1}) ⟶ QCoh X :=
  Subcomplex.lift ((QCoh Y).ι ≫ pullback f) (InfinityCat.range_le_fibre _ _ _ (by
    rw [Category.assoc, pullback_proj, InfinityCat.fibre_ι_comp]))

/-- The module of a single quasi-coherent sheaf at a dg point `y`.

See more: gaitsgory-rozenblyum-vol1 p.178 -/
noncomputable def underlyingEvaluation [Algebra ℚ k] (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (QCoh Y : SSet.{u + 1}) ⟶
      InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :=
  Subcomplex.lift ((QCoh Y).ι ≫ evaluation Y y) (InfinityCat.range_le_fibre _ _ _ (by
    rw [Category.assoc, evaluation_proj, InfinityCat.fibre_ι_comp]))

/-- The identity point of `Spec` of the animated algebra of a dg algebra `R`, as a dg point. For `k`
containing `ℚ` it is the initial dg point
(`SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint`), and the value there is an
equivalence from the quasi-coherent sheaves to the modules over `R`
(`SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint`).

See more: gaitsgory-rozenblyum-vol1 p.178 -/
noncomputable def Spec.dgIdentityPoint (R : (DGAlgebra k) _⦋0⦌) :
    (dgPoints (Spec ((toAnimated k).app _ R)) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(Spec.identityPoint ((toAnimated k).app _ R), R),
    Spec.proj_identityPoint ((toAnimated k).app _ R)⟩

end DerivedGeometry.Prestack
