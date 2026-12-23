import Canon.ClassicalLanglands.DModule.StarPullback
import Canon.ClassicalLanglands.DModule.InverseImage.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.LineProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Tests for the inverse image conjugated by duality

Along an identity `f^*` fixes every bounded complex with holonomic cohomology, and it composes. On
these complexes it is left adjoint to the direct image, which determines it up to isomorphism. Along
the projection of the line to the point it takes `D` to a complex with cohomology in degree one and
in no other: the extraordinary inverse image lives in degree minus one there and `Lf^*` in degree
zero.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry

namespace ClassicalLanglands.StarPullbackTests

/-- Homology of a shifted object. -/
theorem nonempty_homology_shift_iso {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory C) (a n m : ℤ) (h : a + n = m) :
    Nonempty ((DerivedCategory.homologyFunctor C n).obj (K⟦a⟧) ≅
      (DerivedCategory.homologyFunctor C m).obj K) :=
  ⟨((DerivedCategory.homologyFunctor C 0).shiftIso a n m h).app K⟩

/-- Along an identity `f^*` is the identity on bounded complexes with holonomic cohomology. -/
theorem nonempty_starPullback_id {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : holonomicComplexes X A) : Nonempty ((starPullback (𝟙 X)).obj A ≅ A) := by
  have hD := holonomicComplexes_duality X A hA
  have := isIso_biduality_app X A ⟨hA.1, fun i => (hA.2 i).1⟩
  exact ⟨(duality X).mapIso ((shriekPullbackIdIso X).app ⟨_, hD.1⟩).symm.op ≪≫
    (asIso ((biduality X).app A)).symm⟩

section Adjunction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- On bounded complexes with holonomic cohomology `f^*` is left adjoint to the direct image. -/
theorem exists_starPullback_adjunction {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] (f : X ⟶ Y) :
    ∃ (hstar : ∀ N, holonomicComplexes Y N → holonomicComplexes X ((starPullback f).obj N))
      (hpush : ∀ M, holonomicComplexes X M → holonomicComplexes Y ((directImage f).obj M)),
      Nonempty ((holonomicComplexes X).lift ((holonomicComplexes Y).ι ⋙ starPullback f)
            (fun N => hstar N.obj N.property) ⊣
          (holonomicComplexes Y).lift ((holonomicComplexes X).ι ⋙ directImage f)
            (fun M => hpush M.obj M.property)) := by
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs
    (LanglandsSatake.holonomicPreservation.{w} (k := k))
  obtain ⟨hpush, -, -, hstar, -, h⟩ := I.exists_preservation_adjunctions f
  exact ⟨hstar, hpush, h⟩

/-- On bounded complexes with holonomic cohomology `f^* g^*` is the inverse image along the
composition. -/
theorem nonempty_starPullback_comp {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Z.hom]
    [IsSeparated Z.hom] [QuasiCompact Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)))
    (hA : holonomicComplexes Z A) :
    Nonempty ((starPullback f).obj ((starPullback g).obj A) ≅ (starPullback (f ≫ g)).obj A) := by
  have hD := holonomicComplexes_duality Z A hA
  have hP := LanglandsSatake.holonomicComplexes_shriekPullback
    (X := ⟨Y, ‹_›, ‹_›, ‹_›⟩) (Y := ⟨Z, ‹_›, ‹_›, ‹_›⟩) (ObjectProperty.homMk g) _ hD
  let B := (shriekPullback g).obj ((duality Z).obj (op A))
  have := isIso_biduality_app Y B ⟨hP.1, fun i => (hP.2 i).1⟩
  exact ⟨(duality X).mapIso (((shriekPullbackCompIso f g).app ⟨_, hD.1⟩).symm ≪≫
    (shriekPullback f).mapIso (asIso ((biduality Y).app B))).op⟩

end Adjunction

section Line

open RationalPoint

attribute [local instance] HasDerivedCategory.standard

/-- Along the projection of the line, `f^* D` is the dual of `Lf^* D`, one degree up. -/
theorem exists_holonomic_iso_starPullback :
    ∃ M : SheafOfModules.{0} (differentialOperatorSheaf rationalLine),
      IsHolonomicDModule M ∧ ¬ IsZero M ∧
        Nonempty ((starPullback rationalProjection).obj
            (RationalPoint.operatorsComplex rationalPoint) ≅
          ((duality rationalLine).obj
            (op ((DerivedCategory.singleFunctor _ 0).obj M)))⟦(-1 : ℤ)⟧) := by
  have := subsingleton_rationalPoint
  obtain ⟨M, hM, hM0, ⟨e⟩⟩ := exists_holonomic_iso_derivedInverseImage
  obtain ⟨a⟩ := nonempty_duality_unit_iso algebraMap_surjective_rationalPoint
    dimensionLocus_rationalPoint
  obtain ⟨s⟩ := InverseImageTests.shriekPullback_of_dimension rationalProjection 1 0
    dimensionLocus_rationalLine dimensionLocus_rationalPoint
  exact ⟨M, hM, hM0, ⟨(duality rationalLine).mapIso
      ((shriekPullback rationalProjection).mapIso a ≪≫ s.app _ ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso e).op.symm ≪≫
    (dualityShiftIso rationalLine 1).app (op ((DerivedCategory.singleFunctor _ 0).obj M))⟩⟩

/-- Along the projection of the line, `f^* D` is not zero in degree one. -/
theorem not_isZero_homology_starPullback_projection :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ 1).obj
      ((starPullback rationalProjection).obj (RationalPoint.operatorsComplex rationalPoint))) := by
  intro h
  obtain ⟨M, hM, hM0, ⟨e⟩⟩ := exists_holonomic_iso_starPullback
  let K := (duality rationalLine).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))
  obtain ⟨i0⟩ := nonempty_homology_shift_iso K (-1) 1 0 (by omega)
  have h0 : IsZero ((DerivedCategory.homologyFunctor _ 0).obj K) :=
    (h.of_iso ((DerivedCategory.homologyFunctor _ 1).mapIso e.symm)).of_iso i0.symm
  have hK : IsZero K := by
    have hall : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · exact h0
      · exact isZero_homology_duality_single hM hi
    have : K.IsLE 0 := (DerivedCategory.isLE_iff K 0).2 fun i _ => hall i
    have : K.IsGE 1 := (DerivedCategory.isGE_iff K 1).2 fun i _ => hall i
    exact DerivedCategory.TStructure.t.isZero K 0 1 (by omega)
  have := isIso_biduality_app_single rationalLine hM.1 0
  have hz : IsZero ((DerivedCategory.singleFunctor _ 0).obj M) := by
    refine IsZero.of_iso ?_ (asIso ((biduality rationalLine).app
      ((DerivedCategory.singleFunctor _ 0).obj M)))
    exact (duality rationalLine).map_isZero hK.op
  exact hM0 (((DerivedCategory.homologyFunctor _ 0).map_isZero hz).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm)

/-- Along the projection of the line, `f^* D` is zero outside degree one. -/
theorem isZero_homology_starPullback_projection {n : ℤ} (hn : n ≠ 1) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((starPullback rationalProjection).obj (RationalPoint.operatorsComplex rationalPoint))) := by
  obtain ⟨M, hM, -, ⟨e⟩⟩ := exists_holonomic_iso_starPullback
  obtain ⟨i⟩ := nonempty_homology_shift_iso
    ((duality rationalLine).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))) (-1) n (n - 1)
    (by omega)
  exact ((isZero_homology_duality_single hM (show n - 1 ≠ 0 by omega)).of_iso i).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e)

end Line

end ClassicalLanglands.StarPullbackTests

end
