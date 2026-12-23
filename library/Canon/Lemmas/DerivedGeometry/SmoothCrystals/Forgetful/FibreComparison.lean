import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.Family
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FibrePairs
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.StrictComparison
import Canon.Lemmas.InfinityCat.NerveVerticalIsoHomotopy

/-!
# The crystal family at points of finite type of one scheme

On the chains of tuples of D-modules over one scheme with points of finite type, the crystals at
the chosen lifts of the reduced points are naturally equivalent to those at the strict points.

## Main results

* `DerivedGeometry.reductionPairs.areNaturallyEquivalentOver_family_strict`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet

noncomputable section

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open DeRhamLine (finiteTypeAlgebras)
open SmoothCrystals

/-- Whiskering by a map and composing acts on a pair through its first part. -/
theorem whiskerRight_comp_app {A A' B C D : SSet.{u}} (f : A ⟶ A') (g : A' ⊗ B ⟶ C) (h : C ⟶ D)
    {d : SimplexCategoryᵒᵖ} (x : A.obj d) (y : B.obj d) :
    (f ▷ B ≫ g ≫ h).app d (x, y) = h.app d (g.app d (f.app d x, y)) :=
  rfl

/-- Maps into nerves with equal chains after functors are equal after their nerves. -/
theorem comp_nerveMap_eq {K : SSet.{u + 1}} {C C' E : Type (u + 1)} [Category.{u} C]
    [Category.{u} C']
    [Category.{u} E] (a : K ⟶ nerve C) (b : K ⟶ nerve C') (G : C' ⥤ C) (U : C ⥤ E)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d),
      (show ComposableArrows C d.unop.len from a.app d x) ⋙ U =
        ((show ComposableArrows C' d.unop.len from b.app d x) ⋙ G) ⋙ U) :
    a ≫ nerveMap U = (b ≫ nerveMap G) ≫ nerveMap U :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => h d x

namespace SmoothCrystals.IndexedCrystalPoint

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {T : Type (u + 1)} [Category.{u} T]

/-- The index and the length are read from the tuple and the index. -/
theorem base_eq (S : T ⥤ Q.FullSubcategoryᵒᵖ) :
    base P S = Functor.prod' (toCrystalPoint P S ⋙ CrystalPoint.toTuple P Q)
        (base P S ⋙ CategoryTheory.Prod.fst _ _) ⋙
      Functor.prod' (CategoryTheory.Prod.snd _ _)
        (CategoryTheory.Prod.fst _ _ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.snd _ _) :=
  rfl

end SmoothCrystals.IndexedCrystalPoint

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] (X : P.FullSubcategory)

namespace reductionPairs

variable (P) in
/-- The chain of affine points of a pair, by its parts. -/
theorem toAffinePoint_app_of_eq [CharZero k] {d : SimplexCategoryᵒᵖ}
    (y : (reductionPairs P : SSet.{u + 1}).obj d)
    (σ : ComposableArrows (DModuleTuple P) d.unop.len)
    (t : (diagramMappingSimplex (ReductionPoint.diagram P.ι)).obj d) (h : y.1 = (σ, t))
    (m : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = t.1) :
    (toAffinePoint P).app d y = chainAt σ t.1 m t.2 := by
  obtain ⟨⟨a, b⟩, hy⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

end reductionPairs

omit [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- The chain of strict points of a pair, by its parts. -/
theorem dPointPairs.toDTuplePoint_app_of_eq {d : SimplexCategoryᵒᵖ}
    (y : (dPointPairs P : SSet.{u + 1}).obj d)
    (σ : ComposableArrows (DModuleTuple P) d.unop.len)
    (t : (diagramMappingSimplex (affinePointsDiagram P)).obj d) (h : y.1 = (σ, t))
    (m : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = t.1) :
    (dPointPairs.toDTuplePoint P hP).app d y = dPointPairs.chainAt hP σ t.1 m t.2 := by
  obtain ⟨⟨a, b⟩, hy⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

namespace reductionPairs

variable [CharZero k]

/-- The tuples over one scheme with points of finite type, at the chosen lifts. -/
def liftChains :
    nerve ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        (dModuleOver X : SSet.{u + 1}) ⟶ nerve (AffineCrystalPoint P) :=
  nerveMap (toReductionPoint X.obj) ▷ _ ≫
    pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ toAffinePoint P

/-- The tuples over one scheme with points of finite type, at the strict points. -/
def strictChains :
    nerve ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        (dModuleOver X : SSet.{u + 1}) ⟶ nerve (DTuplePoint hP) :=
  nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷ _ ≫
    pairsAt DModuleTuple.proj (affinePointsDiagram P) X ≫ dPointPairs.toDTuplePoint P hP

variable {d : SimplexCategoryᵒᵖ}
  (s : ComposableArrows
    ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements
      d.unop.len)
  (σ : (dModuleOver X : SSet.{u + 1}).obj d)

omit [CharZero k] [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- A chain over one scheme lies over the constant chain. -/
theorem proj_fibre_chain :
    (show ComposableArrows (DModuleTuple P) d.unop.len from σ.1) ⋙ DModuleTuple.proj ⋙
      CategoryTheory.Prod.fst _ _ = (Functor.const _).obj (op X) := by
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2
  exact hφ.symm.trans rfl

/-- The chains at the chosen lifts. -/
theorem liftChains_app :
    (liftChains X).app d (s, σ) = chainAt
      (show ComposableArrows (DModuleTuple P) d.unop.len from σ.1)
      ((Functor.const _).obj (op X)) (proj_fibre_chain X σ) (s ⋙ toReductionPoint X.obj) :=
  (whiskerRight_comp_app (nerveMap (toReductionPoint X.obj))
      (pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X) (toAffinePoint P) s σ).trans
    (toAffinePoint_app_of_eq P
      ((pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X).app d
        ((nerveMap (toReductionPoint X.obj)).app d s, σ)) σ.1
      ⟨(Functor.const _).obj (op X), s ⋙ toReductionPoint X.obj⟩
      (pairsAt_app DModuleTuple.proj (ReductionPoint.diagram P.ι) X
        ((nerveMap (toReductionPoint X.obj)).app d s) σ) (proj_fibre_chain X σ))

omit [CharZero k] [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] in
/-- The chains at the strict points. -/
theorem strictChains_app :
    (strictChains hP X).app d (s, σ) = dPointPairs.chainAt hP
      (show ComposableArrows (DModuleTuple P) d.unop.len from σ.1) ((Functor.const _).obj (op X))
      (proj_fibre_chain X σ) (s ⋙ elementsBaseMap _ _) :=
  (whiskerRight_comp_app (nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
        ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)))
      (pairsAt DModuleTuple.proj (affinePointsDiagram P) X) (dPointPairs.toDTuplePoint P hP)
      s σ).trans
    (dPointPairs.toDTuplePoint_app_of_eq hP
      ((pairsAt DModuleTuple.proj (affinePointsDiagram P) X).app d
        ((nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
          ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))).app d s, σ)) σ.1
      ⟨(Functor.const _).obj (op X), s ⋙ elementsBaseMap _ _⟩
      (pairsAt_app DModuleTuple.proj (affinePointsDiagram P) X
        ((nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
          ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))).app d s) σ)
      (proj_fibre_chain X σ))

/-- **The crystals at the chosen lifts are those at the strict points**, naturally. -/
theorem areNaturallyEquivalentOver_family_strict :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (toReductionPoint X.obj) ▷ _ ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ family P)
      (strictChains hP X ≫ nerveMap (DTuplePoint.toAffinePoint hP) ≫
        AffineCrystalPoint.family P) := by
  have := (isCoCartesianFibration_moduleFamilyProj (k := k)).1
  have h := areNaturallyEquivalentOver_comp_of_verticalIso
    (U := SmoothCrystals.AffineCrystalPoint.tupleIndex P) (a := liftChains X)
    (b := strictChains hP X ≫ nerveMap (DTuplePoint.toAffinePoint hP))
    (q := moduleFamilyProj k) (Φ := AffineCrystalPoint.family P)
    (β := nerveMap (Functor.prod' (CategoryTheory.Prod.snd _ _)
        (CategoryTheory.Prod.fst _ _ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.snd _ _)) ≫
      (affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}) ?_ ?_ ?_
  · simpa only [liftChains, family, Category.assoc] using h
  · refine comp_nerveMap_eq _ _ _ _ fun d ⟨s, σ⟩ => ?_
    exact (congrArg (fun F : ComposableArrows (AffineCrystalPoint P) d.unop.len =>
        F ⋙ SmoothCrystals.AffineCrystalPoint.tupleIndex P) (liftChains_app X s σ)).trans
      ((chainAt_tupleIndex hP (show ComposableArrows (DModuleTuple P) d.unop.len from σ.1)
        ((Functor.const _).obj (op X)) (proj_fibre_chain X σ) s).trans
        (congrArg (fun F : ComposableArrows (DTuplePoint hP) d.unop.len =>
          (F ⋙ DTuplePoint.toAffinePoint hP) ⋙ SmoothCrystals.AffineCrystalPoint.tupleIndex P)
          (strictChains_app hP X s σ)).symm)
  · rintro d ⟨s, σ⟩ i
    refine SmoothCrystals.AffineCrystalPoint.exists_iso_of_reducedData ?_
    exact (congrArg (fun F : ComposableArrows (AffineCrystalPoint P) d.unop.len =>
        SmoothCrystals.AffineCrystalPoint.reducedData (F.obj i)) (liftChains_app X s σ)).trans
      ((chainAt_reducedData hP (show ComposableArrows (DModuleTuple P) d.unop.len from σ.1)
        ((Functor.const _).obj (op X)) (proj_fibre_chain X σ) s i).trans
        (congrArg (fun F : ComposableArrows (DTuplePoint hP) d.unop.len =>
          SmoothCrystals.AffineCrystalPoint.reducedData
            ((F ⋙ DTuplePoint.toAffinePoint hP).obj i)) (strictChains_app hP X s σ)).symm)
  · rw [AffineCrystalPoint.family_proj, IndexedCrystalPoint.base_eq]
    rfl

end reductionPairs

end DerivedGeometry

end
