import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent

/-!
# The cohomology of a twisted sheaf in one degree

## Main results

* `AlgebraicGeometry.GradedRingDiagram.nonempty_homology_twist_single_iso`,
  `AlgebraicGeometry.GradedRingDiagram.isZero_homology_twist_single`.
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

open DerivedCategory

/-- The cohomology of a twist of a sheaf in degree `n` in that degree. -/
theorem nonempty_homology_twist_single_iso (M : X.Modules) (m n : ℤ) :
    Nonempty ((homologyFunctor X.Modules n).obj
        ((X.derivedTwist m).obj ((singleFunctor X.Modules n).obj M)) ≅ (X.twist m).obj M) :=
  ⟨(nonempty_homology_mapDerivedCategory_iso (X.twist m) _ n).some ≪≫
    (X.twist m).mapIso ((nonempty_homology_singleFunctor_iso M n n).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ n M)⟩

/-- It is zero in the other degrees. -/
theorem isZero_homology_twist_single (M : X.Modules) (m : ℤ) {n i : ℤ} (h : i ≠ n) :
    IsZero ((homologyFunctor X.Modules i).obj
      ((X.derivedTwist m).obj ((singleFunctor X.Modules n).obj M))) :=
  ((Functor.map_isZero (X.twist m)
    (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (HomologicalComplex.exactAt_single_obj _ _ _ _ h)).of_iso
        (nonempty_homology_singleFunctor_iso M n i).some)).of_iso
    (nonempty_homology_mapDerivedCategory_iso (X.twist m) _ i).some)

end AlgebraicGeometry.GradedRingDiagram

end
