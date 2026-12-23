import Canon.LanglandsStatement.SatakeTorus.Statements
import Canon.Lemmas.LanglandsSatake.GradedRepresentations
import Canon.Lemmas.LanglandsSatake.Torus.PointDivisorClause
import Canon.Lemmas.LanglandsStatement.SatakeTorus.ReducedPoints
import Canon.Lemmas.LanglandsStatement.Torus.GradedVecEquivalence
import Canon.Lemmas.RefinedNotions.SatakeTorus.Comparison

/-!
# Proof of the geometric Satake equivalence for a torus
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

open scoped Classical
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake.Torus RefinedNotions
open StatementNotions.SatakeTorus

/-- Geometric Satake for a torus.

Route: the published proof only remarks that the reduced Grassmannian is discrete and that the
rest is easy to see; it cites no result.  Discreteness at a reduced algebra is
`existsUnique_isCocharacterValued`, from the degrees of units of Laurent series and fppf descent
for cosets.  The D-modules on the functor of points are identified with stalks through their
values at the rational points (`dModuleEquivalence`), by splitting the value of a crystal along
the degree of a point and by descent from a field; convolution is carried over from the tensor
products of stalks, which are direct images of the twisted external products
(`RefinedNotions.SatakeTorus.exists_products`).  The equivalence with graded vector spaces takes the
stalks at the points `t^λ` as the parts of degree `λ` (`TorusSatakeCat.toGradedVec`).  Departures,
supplying what the source leaves out: the constraint of fusion is shown to be the exchange of the
factors, as the exchange respects the sections of fusion products and cohomology is faithful
(`TorusDModule.braiding_eq_fusionConstraint`); graded spaces are compared with representations by
`gradedRepEquivalence`; the fibres are compared with divisors by `pointDivisor_clause`, through
torsors with products of powers of local equations as frames. -/
theorem satake_for_a_torus_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    (∀ R : CommAlgCat.{u} k, IsReduced R →
      (∀ y : TorusGrassmannianAt k M R, ∃! l, IsCocharacterValued y l) ∧
        ∀ l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ),
          ∃! y : TorusGrassmannianAt k M R, IsCocharacterValued y l) ∧
    (letI := TorusDModule.convolutionMonoidal k M;
      (∀ A B : TorusDModule k M, Nonempty (ConvolutionProduct A B (A ⊗ B))) ∧
      ∃ _ : SymmetricCategory (TorusDModule k M),
        (∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
          [IsSeparated X.hom] [ConnectedSpace X.left] (A B : TorusDModule k M),
          β_ A B = TorusDModule.fusionConstraint X A B) ∧
        ∃ e : TorusDModule k M ≌ FinGradedVec k (M →+ ℤ),
          Nonempty e.functor.Braided ∧
          (∀ lam : M →+ ℤ, Nonempty
            (e.functor.obj (TorusDModule.delta (cocharacterPoint k lam)) ≅
              FinGradedVec.character lam)) ∧
          Nonempty (TorusDModule.deRhamCohomology k M ≅
            e.functor ⋙ FinGradedVec.forgetGrading (k := k) (Λ := M →+ ℤ))) ∧
    (∃ g : FinGradedVec k (M →+ ℤ) ≌ FDComod k (AddMonoidAlgebra k (M →+ ℤ)),
      Nonempty g.functor.Braided ∧
      (∀ lam : M →+ ℤ, Nonempty
        (g.functor.obj (FinGradedVec.character lam) ≅ FDComod.character k lam)) ∧
      Nonempty (FinGradedVec.forgetGrading (k := k) (Λ := M →+ ℤ) ≅
        g.functor ⋙ FDComod.forgetModule)) ∧
    ∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
      [IsSeparated X.hom] [ConnectedSpace X.left] (I : Type u) [Finite I]
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I),
      haveI := isIntegral_of_smoothCurve X
      haveI := isLocallyNoetherian_of_smoothCurve X
      (∀ a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
          ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
        (∃! D, IsPointDivisor a.1 D) ∧ ∀ D, IsPointDivisor a.1 D → D ∈ entryDivisors M x) ∧
      ∀ D ∈ entryDivisors M x,
        ∃! a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) //
            ((proj X (torusScheme k M) I).app (CommAlgCat.of k k) a).down = toUnit _ ≫ x},
          IsPointDivisor a.1 D := by
  refine ⟨fun R _ => existsUnique_isCocharacterValued, ?_,
    ⟨LanglandsSatake.gradedRepEquivalence, ⟨LanglandsSatake.gradedRepBraided⟩,
      fun lam => ⟨LanglandsSatake.gradedRepCharacterIso lam⟩, ⟨LanglandsSatake.gradedRepForgetIso⟩⟩,
    fun X _ _ _ I _ x => ?_⟩
  · let := TorusDModule.convolutionMonoidal k M
    let := TorusDModule.symmetricConvolution k M
    let := convolutionMonoidal k M
    let := plainConvolutionSymmetric k M
    let := TorusDModule.stalksBraided k M
    let := toGradedVecConvolutionBraided k M
    exact ⟨fun A B => ⟨(TorusDModule.convolution k M).product A B⟩,
      TorusDModule.symmetricConvolution k M,
      fun X _ _ _ A B => TorusDModule.braiding_eq_fusionConstraint X A B,
      (dModuleEquivalence k M).trans TorusSatakeCat.toGradedVec.asEquivalence,
      ⟨(inferInstance : ((dModuleEquivalence k M).functor ⋙ TorusSatakeCat.toGradedVec).Braided)⟩,
      fun lam => ⟨TorusSatakeCat.toGradedVec.mapIso (TorusDModule.stalksDeltaIso _) ≪≫
        TorusSatakeCat.toGradedVecDeltaIso lam⟩,
      ⟨TorusDModule.deRhamStalksIso k M ≪≫
        Functor.isoWhiskerLeft (dModuleEquivalence k M).functor TorusSatakeCat.deRhamIso ≪≫
          (Functor.associator _ _ _).symm⟩⟩
  · have := isIntegral_of_smoothCurve X
    have := isLocallyNoetherian_of_smoothCurve X
    exact LanglandsSatake.pointDivisor_clause x

end LanglandsStatement

end
