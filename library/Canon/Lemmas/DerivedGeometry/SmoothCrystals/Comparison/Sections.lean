import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Resolved
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# The crystal of a complex of modules over the operators

The resolved comparison, read as a family over the classical points, gives for each complex of
modules over the differential operators a coCartesian section of the family of modules over the
models of the classical points, and sends quasi-isomorphisms to invertible morphisms of sections.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.pointAlgebras`;
* `DerivedGeometry.SmoothCrystals.PointModels.crystalSections`;
* `DerivedGeometry.SmoothCrystals.PointModels.crystalSections_eval`;
* `DerivedGeometry.SmoothCrystals.PointModels.isInvertibleEdge_crystalSections`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)

/-- The models of the points, as a map to semifree dg algebras. -/
def pointAlgebras : nerve (ClassicalPoint k R) ⟶ DGAlgebra k :=
  nerveMap (Q.alg ⋙ algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A point and a complex, as a simplex of pairs. -/
def pointPairs : nerve (ClassicalPoint k R) ⊗
      nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
    nerve (ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := rfl

/-- The modules of the comparison are single modules. -/
theorem resolvedComparison_toNFin :
    Q.resolvedComparison ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d x
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact tupleExtension_indexHom _ _

/-- The comparison over algebras and finite sets. -/
theorem pointPairs_resolvedComparison_proj :
    (pointPairs ≫ Q.resolvedComparison) ≫ moduleFamilyProj k =
      (nerve (ClassicalPoint k R)) ◁ SSet.const (NFin.pt.{u + 1} 1) ≫
        Q.pointAlgebras ▷ NFin.{u + 1} := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, Category.assoc,
      whiskerRight_fst, whiskerLeft_fst_assoc, Q.resolvedComparison_toAlgebra]
    rfl
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, Category.assoc,
      whiskerRight_snd, whiskerLeft_snd, Q.resolvedComparison_toNFin, SSet.comp_const,
      SSet.comp_const]

variable [Algebra ℚ k] {Q}

/-- The value of the family on a map of points, at a fixed complex, is a coCartesian edge. -/
theorem isCoCartesianEdge_pointPairs (hQ : Q.IsResolved) (e : (nerve (ClassicalPoint k R)) _⦋1⦌)
    (y : (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((pointPairs ≫ Q.resolvedComparison).app (op ⦋1⦌)
      (e, (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)).σ 0 y)) := by
  let f : ((ComposableArrows.left e, y.left) : ClassicalPoint k R × _) ⟶
      (ComposableArrows.right e, y.left) := Prod.mkHom e.hom (𝟙 y.left)
  have he : pointPairs.app (op ⦋1⦌)
      (e, (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)).σ 0 y) =
        ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact Prod.ext rfl (y.map_id _))
  have : QuasiIso f.2 := inferInstanceAs (QuasiIso (𝟙 _))
  exact Eq.mpr (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
    (congrArg (Q.resolvedComparison.app (op ⦋1⦌)) he))
    (isCoCartesianEdge_resolvedComparison_proj hQ f)

/-- The crystals of complexes as a map to all coCartesian sections, with its family and its
number of positions. -/
theorem exists_crystalTuples (hQ : Q.IsResolved) :
    ∃ h : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
        (coCartesianSections (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}) : SSet.{u + 1}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections (moduleFamilyProj k)
          (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ fst _ _) = pointPairs ≫ Q.resolvedComparison ∧
        h ≫ (coCartesianSections (moduleFamilyProj k)
          (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ snd _ _ = SSet.const (NFin.pt.{u + 1} 1) :=
  exists_hom_coCartesianSections _ _ Q.pointPairs_resolvedComparison_proj
    (isCoCartesianEdge_pointPairs hQ)

/-- The crystal of a complex: a coCartesian section over the classical points. -/
def crystalSections (hQ : Q.IsResolved) :
    nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
      (underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1})) : SSet.{u + 1}) :=
  Subcomplex.lift (exists_crystalTuples hQ).choose
    (range_le_fibre _ _ _ (exists_crystalTuples hQ).choose_spec.2)

/-- The value of the crystal at a point is the resolved comparison there. -/
theorem crystalSections_eval (hQ : Q.IsResolved) (z : (nerve (ClassicalPoint k R)) _⦋0⦌) :
    crystalSections hQ ≫ (underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1}))).ι ≫
      coCartesianSectionsEval (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}) z =
    lift (SSet.const z) (𝟙 _) ≫ pointPairs ≫ Q.resolvedComparison := by
  rw [crystalSections, Subcomplex.lift_ι_assoc, coCartesianSectionsEval, comp_lift_const_assoc,
    ← MonoidalClosed.uncurry_natural_left, (exists_crystalTuples hQ).choose_spec.1]

/-- A quasi-isomorphism of complexes goes to an invertible morphism of crystals. -/
theorem isInvertibleEdge_crystalSections (hQ : Q.IsResolved)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L')
    [QuasiIso u] :
    (underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1})) : SSet.{u + 1}).IsInvertibleEdge
      ((crystalSections hQ).app (op ⦋1⦌) (ComposableArrows.mk₁ u)) := by
  have hq := innerFibration_moduleFamilyProj k
  have hN : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  let c := coCartesianSectionsProj (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
  have : InnerFibration c := innerFibration_familiesProj hq
  let ε := (nerve.edgeMk u).map (crystalSections hQ)
  have hproj : c.app _ ε.edge.1 = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp c (NFin.pt.{u + 1} 1)) _)
      ε.edge).trans (InfinityCat.const_app_one _ _)
  have hinv : (coCartesianSections (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}) :
      SSet.{u + 1}).IsInvertibleEdge (ε.map (underlying c).ι).edge := by
    refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (underlying c).ι) hproj
      fun z => ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalSections_eval hQ z) (op ⦋1⦌))
      (ComposableArrows.mk₁ u)
    refine Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge h) ?_
    refine Eq.mpr (congrArg (moduleFamily k).IsInvertibleEdge
      (congrArg (Q.resolvedComparison.app (op ⦋1⦌)) ?_))
      (isInvertibleEdge_resolvedComparison hQ z.left u)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Prod.ext (z.map_id _) rfl
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
    (isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration c› (SSet.Edge.mk' ε.edge.1) hinv)
  exact ⟨I.ofEq rfl⟩

end DerivedGeometry.SmoothCrystals.PointModels
