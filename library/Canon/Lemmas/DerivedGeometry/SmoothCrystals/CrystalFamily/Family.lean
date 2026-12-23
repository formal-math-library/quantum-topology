import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.ChainPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.Extension

/-!
# The crystal family at points in reductions

The modules of the crystals at the chosen lifts form a family over the pairs of a chain of tuples
of D-modules and a chain of points of its last scheme in reductions, over the resolved algebras
and the positions, in which coCartesian maps of tuples, with any maps of points, give coCartesian
edges.  For points of prestacks compared with the schemes it is a family at their dg points.

## Main definitions and results

* `DerivedGeometry.reductionPairs.family`, with `family_proj`: the family;
* `DerivedGeometry.reductionPairs.isFamily_family`: it is a family at dg points;
* `DerivedGeometry.reductionPairs.isCoCartesianEdge_family`: coCartesian maps give such edges.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet

noncomputable section

namespace DerivedGeometry.reductionPairs

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The algebras of points in reductions. -/
def algebras {C : Type (u + 1)} [Category.{u} C] (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    diagramMappingSimplex (ReductionPoint.diagram G) ⟶ nerve (CommAlgCat.{u} k) where
  app _ := ↾fun x => x.2 ⋙ ReductionPoint.forget _
  naturality _ _ _ := rfl

variable (k) in
/-- The resolved algebras of points in reductions, as a cocone. -/
def resolvedAlgebras {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    ReductionPoint.diagram G ⟶ (CategoryTheory.Functor.const C).obj (DGAlgebra k) where
  app c := nerveMap (ReductionPoint.forget (G.obj c)) ≫ resolvedPoints k
  naturality _ _ _ := rfl

/-- The map of the cocone is the resolution of the algebras. -/
theorem desc_resolvedAlgebras {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    desc (resolvedAlgebras k G) = algebras k G ≫ resolvedPoints k :=
  rfl

/-- A composite of maps of simplicial sets at a simplex. -/
theorem app_comp_of_eq {X Y Z : SSet.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) {d : SimplexCategoryᵒᵖ}
    (x : X.obj d) {y : Y.obj d} (h : f.app d x = y) : (f ≫ g).app d x = g.app d y :=
  congrArg (g.app d) h

variable (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **The crystal family at points in reductions.** -/
def family : (reductionPairs P : SSet.{u + 1}) ⟶ moduleFamily k :=
  toAffinePoint P ≫ AffineCrystalPoint.family P

omit [CharZero k] in
/-- The chains of affine points have the algebras and positions of the pairs. -/
theorem toAffinePoint_pairs :
    toAffinePoint P ≫ nerveMap (IndexedCrystalPoint.base P (affineSchemes k)) ≫
        (affinePairs k).hom =
      lift ((reductionPairs P).ι ≫ snd _ _ ≫ algebras k P.ι)
        ((reductionPairs P).ι ≫ fst _ _ ≫ operatorToNFin (DModuleTuple.proj (P := P))) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg (fun F : ComposableArrows (CommAlgCat.{u} k × FinPtd.{u + 1}) d.unop.len =>
    (F ⋙ CategoryTheory.Prod.fst _ _, F ⋙ CategoryTheory.Prod.snd _ _))
    (toAffinePoint_base P x)

/-- The family lies over the resolved algebras and the positions. -/
theorem family_proj :
    family P ≫ moduleFamilyProj k =
      lift ((reductionPairs P).ι ≫ snd _ _ ≫ algebras k P.ι ≫ resolvedPoints k)
        ((reductionPairs P).ι ≫ fst _ _ ≫ operatorToNFin (DModuleTuple.proj (P := P))) := by
  rw [family, Category.assoc, AffineCrystalPoint.family_proj,
    reassoc_of% (toAffinePoint_pairs P), lift_whiskerRight]
  simp only [Category.assoc]

/-- **CoCartesian maps of tuples give coCartesian edges**, along any maps of points. -/
theorem isCoCartesianEdge_family (e : (reductionPairs P : SSet.{u + 1}) _⦋1⦌)
    (he : (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((DModuleTuple.proj.{u} (P := P)).map
        (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom)
      (show ComposableArrows (DModuleTuple P) 1 from e.1.1).hom) :
    IsCoCartesianEdge (moduleFamilyProj k) ((family P).app _ e) := by
  obtain ⟨⟨σ, ⟨d, t⟩⟩, hd⟩ := e
  change σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = d at hd
  subst hd
  rw [family, app_comp_of_eq (toAffinePoint P) (AffineCrystalPoint.family P)
    (d := op ⦋1⦌) _ (ComposableArrows.mk₁_hom (C := AffineCrystalPoint P) (chain σ t)).symm]
  exact AffineCrystalPoint.isCoCartesianEdge_family _ he

variable {F : P.FullSubcategory ⥤ Prestack k}
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

omit [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- The algebras of the dg points of points in reductions are their resolved algebras. -/
theorem toPointsFamily_algebras :
    ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k) =
      resolvedAlgebras k P.ι :=
  NatTrans.ext (funext fun c => ReductionPoint.toDgPoints_algebra (η.app c))

/-- **The crystal family is a family at dg points of the de Rham prestacks.** -/
theorem isFamily_family :
    IsFamily (operatorToNFin (DModuleTuple.proj (P := P)))
      (ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k)) (𝟙 _)
      (moduleFamilyProj k) (𝟙 (reductionPairs P : SSet.{u + 1})) (family P) where
  comp := by
    rw [family_proj, toPointsFamily_algebras P η, Category.id_comp, pairsBase, Category.comp_id,
      desc_resolvedAlgebras]
  edge e he := isCoCartesianEdge_family P e (isStronglyCocartesian_of_degenerate _ _ he)

end DerivedGeometry.reductionPairs

end
