import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.AffineHypercohomology
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FieldChart

/-!
# De Rham cohomology on a smooth affine curve

For a local system on a smooth affine curve over a field the de Rham cohomology of an associated
bundle is the kernel and the cokernel of the covariant derivative on global sections.

## Main results

* `LocalSystemCohomology.nonempty_deRhamCohomology_one_equiv`: degree one.
* `LocalSystemCohomology.subsingleton_deRhamCohomology`: nothing outside degrees zero and one.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

namespace LocalSystemCohomology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- On a smooth curve over a field both terms of the de Rham complex split on affine opens. -/
theorem splitsOnAffines_deRhamTerms {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (V : FDComod.{u, u} k H) :
    SplitsOnAffines (𝟙 _) (TwoChart.underlying ((ConnectionAlongFst.scalars (X := X)
        (A := CommRingCat.of K) (𝟙 _)).obj (P.associatedBundle V))) ∧
      SplitsOnAffines (𝟙 _) (TwoChart.underlying
        (ConnectionAlongFst.oneForms P (A := CommRingCat.of K) (𝟙 _) V)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have : (P.associatedBundle V).IsQuasicoherent :=
    P.isTorsorAction.isQuasicoherent_associatedBundle V
  have := ConnectionAlongFst.isQuasicoherent_formsModule V.dualEvalPairing V.pairTensor_dual
    (ConnectionAlongFst.hasFormFrames _ P V)
  have hM : SplitsOnAffines (𝟙 _) (TwoChart.underlying ((ConnectionAlongFst.scalars (X := X)
      (A := CommRingCat.of K) (𝟙 _)).obj (ConnectionAlongFst.formsModule P V))) :=
    splitsOnAffines_of_isQuasicoherent _
  exact ⟨splitsOnAffines_of_isQuasicoherent (P.associatedBundle V),
    hM.of_iso ((toAbelianSheaf _ _).mapIso (ConnectionAlongFst.formsIso P _ V))⟩

variable [IsAffine X.left]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (hA : IsField A.toBunPoint.algebra) (V : FDComod.{u, u} k H)

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The product of an affine curve with an affine scheme is affine. -/
theorem isAffine_tensor (R : CommAlgCat.{u} k) :
    IsAffine (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left :=
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op R)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  inferInstanceAs (IsAffine (pullback X.hom ((algSpec (CommRingCat.of k)).obj (op R)).hom))

/-- The one-forms with values in an associated bundle of a local system. -/
abbrev formSections : ModuleCat.{u} A.toBunPoint.algebra :=
  (globalSections A.toBunPoint.algebra A.space).obj
    (ConnectionAlongFst.oneForms A.toBunPoint.torsor
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V)

/-- The covariant derivative on global sections. -/
abbrev sectionDerivative : A.bundleSections V →ₗ[A.toBunPoint.algebra] formSections A V :=
  ((globalSections A.toBunPoint.algebra A.space).map (A.covariantDerivative V)).hom

omit [IsAffine X.left] in
/-- The de Rham complex starts in degree zero. -/
theorem isStrictlyGE_double : CochainComplex.IsStrictlyGE (HomologicalComplex.double
    (A.covariantDerivative V) (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi =>
    HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)

include hA

/-- **On an affine curve the first de Rham cohomology is the cokernel of the covariant
derivative.** -/
theorem nonempty_deRhamCohomology_one_equiv :
    Nonempty (A.deRhamCohomology V 1 ≃ₗ[A.toBunPoint.algebra]
      formSections A V ⧸ LinearMap.range (sectionDerivative A V)) :=
  have := isAffine_tensor (X := X) A.toBunPoint.algebra
  have hs := splitsOnAffines_deRhamTerms hA A.toBunPoint.torsor V
  nonempty_hypercohomology_one_equiv (A.covariantDerivative V) hs.1 hs.2
    (isStrictlyGE_double A V)

/-- **On an affine curve there is no de Rham cohomology outside degrees zero and one.** -/
theorem subsingleton_deRhamCohomology {n : ℤ} (hn : n < 0 ∨ 1 < n) :
    Subsingleton (A.deRhamCohomology V n) :=
  have := isAffine_tensor (X := X) A.toBunPoint.algebra
  have hs := splitsOnAffines_deRhamTerms hA A.toBunPoint.torsor V
  subsingleton_hypercohomology (A.covariantDerivative V) hs.1 hs.2
    (isStrictlyGE_double A V) hn

end LocalSystemCohomology
