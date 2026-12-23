import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Invariance

/-!
# The comparison on all complexes of modules over the operators

Precomposed with the functorial semifree resolution, the comparison sends every map of points
with a quasi-isomorphism of complexes to a coCartesian edge of the family of modules, and a
quasi-isomorphism at one point to an invertible edge.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.resolvedComparison`;
* `DerivedGeometry.SmoothCrystals.PointModels.isCoCartesianEdge_resolvedComparison`;
* `DerivedGeometry.SmoothCrystals.PointModels.isInvertibleEdge_resolvedComparison`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (Q : PointModels k R)

/-- The comparison after the semifree resolution. -/
def resolvedComparison :
    nerve (ClassicalPoint k R ×
        CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ moduleFamily k :=
  nerveMap ((𝟭 (ClassicalPoint k R)).prod
    (CochainComplex.SemifreeResolution.functor (differentialOperators k R))) ≫ Q.comparison

/-- It lies over the models of the points. -/
theorem resolvedComparison_toAlgebra :
    Q.resolvedComparison ≫ moduleFamilyToAlgebra k =
      nerveMap ((CategoryTheory.Prod.fst _ _ ⋙ Q.alg) ⋙ algebraConstantForms k) ≫
        CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) Q.comparison_toAlgebra).trans rfl)

/-- The resolution preserves quasi-isomorphisms. -/
theorem quasiIso_resolution_map {S : Type u} [Ring S] {L L' : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : L ⟶ L') [QuasiIso u] :
    QuasiIso ((CochainComplex.SemifreeResolution.functor S).map u) := by
  let π := CochainComplex.SemifreeResolution.augmentation S
  have : QuasiIso (π.app L') := CochainComplex.SemifreeResolution.quasiIso_augmentation_app S L'
  have : QuasiIso (π.app L) := CochainComplex.SemifreeResolution.quasiIso_augmentation_app S L
  have : QuasiIso ((CochainComplex.SemifreeResolution.functor S).map u ≫ π.app L') := by
    rw [π.naturality u]
    exact inferInstanceAs (QuasiIso (π.app L ≫ u))
  exact quasiIso_of_comp_right _ (π.app L')

variable {Q} [Algebra ℚ k]
  {p q : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}

omit [Algebra ℚ k] in
/-- The value on an edge. -/
theorem resolvedComparison_mk₁ (f : p ⟶ q) :
    Q.resolvedComparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      Q.comparison.app (op ⦋1⦌) (ComposableArrows.mk₁ (((𝟭 (ClassicalPoint k R)).prod
        (CochainComplex.SemifreeResolution.functor (differentialOperators k R))).map f)) :=
  congrArg (Q.comparison.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A map of points with a quasi-isomorphism goes to a coCartesian edge. -/
theorem isCoCartesianEdge_resolvedComparison (hQ : Q.IsResolved) (f : p ⟶ q) [QuasiIso f.2] :
    IsCoCartesianEdge (moduleFamilyToAlgebra k)
      (Q.resolvedComparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let F := (𝟭 (ClassicalPoint k R)).prod
    (CochainComplex.SemifreeResolution.functor (differentialOperators k R))
  have : CochainComplex.IsKProjective (F.obj p).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex p.2
  have : CochainComplex.IsKProjective (F.obj q).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex q.2
  have : QuasiIso (F.map f).2 := quasiIso_resolution_map f.2
  rw [resolvedComparison_mk₁]
  exact isCoCartesianEdge_comparison (F.map f) hQ

/-- A map of points with a quasi-isomorphism goes to a coCartesian edge over semifree algebras times pointed
finite sets. -/
theorem isCoCartesianEdge_resolvedComparison_proj (hQ : Q.IsResolved) (f : p ⟶ q) [QuasiIso f.2] :
    IsCoCartesianEdge (moduleFamilyProj k)
      (Q.resolvedComparison.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let F := (𝟭 (ClassicalPoint k R)).prod
    (CochainComplex.SemifreeResolution.functor (differentialOperators k R))
  have : CochainComplex.IsKProjective (F.obj p).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex p.2
  have : CochainComplex.IsKProjective (F.obj q).2 :=
    CochainComplex.SemifreeResolution.isKProjective_complex q.2
  have : QuasiIso (F.map f).2 := quasiIso_resolution_map f.2
  rw [resolvedComparison_mk₁]
  exact isCoCartesianEdge_comparison_proj (F.map f) hQ

/-- A quasi-isomorphism at one point goes to an invertible edge. -/
theorem isInvertibleEdge_resolvedComparison (hQ : Q.IsResolved) (z : ClassicalPoint k R)
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L')
    [QuasiIso u] :
    (moduleFamily k).IsInvertibleEdge (Q.resolvedComparison.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Prod.mkHom (𝟙 z) u))) := by
  have : CochainComplex.IsKProjective
      ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L) :=
    CochainComplex.SemifreeResolution.isKProjective_complex L
  have : CochainComplex.IsKProjective
      ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L') :=
    CochainComplex.SemifreeResolution.isKProjective_complex L'
  have := quasiIso_resolution_map u
  rw [resolvedComparison_mk₁]
  exact isInvertibleEdge_comparison hQ z
    ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).map u)

end DerivedGeometry.SmoothCrystals.PointModels
