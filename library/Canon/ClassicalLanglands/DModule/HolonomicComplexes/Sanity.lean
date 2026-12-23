import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.Holonomic.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityHolonomic
import Canon.Lemmas.LanglandsSatake.DirectImagePreservesHolonomic

/-!
# Tests for bounded complexes with holonomic cohomology

A module placed in one degree is such a complex exactly when it is holonomic: `O` of a smooth scheme
in any degree is one, `D` of affine space of positive dimension in no degree. Shifts, cones, direct
images and duals of such complexes are such complexes.

The complex with `O` of a point in every degree and zero differential has holonomic cohomology but
is not bounded.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite Pretriangulated

namespace ClassicalLanglands.HolonomicComplexesTests

open HolonomicTests

/-- The complex with a given object in every degree and zero differential. -/
def constantComplex {C : Type*} [Category C] [HasZeroMorphisms C] (M : C) : CochainComplex C ℤ where
  X _ := M
  d _ _ := 0

section General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A module in degree `n` has holonomic cohomology exactly when it is holonomic. -/
theorem holonomicComplexes_single_iff (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (n : ℤ) : holonomicComplexes X ((DerivedCategory.singleFunctor _ n).obj M) ↔
      IsHolonomicDModule M := by
  refine ⟨fun h => ?_, fun h => ⟨⟨⟨n, inferInstance⟩, n, inferInstance⟩, fun i => ?_⟩⟩
  · exact (IsHolonomicDModule (X := X)).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app M) (h.2 n)
  · rcases lt_trichotomy i n with hi | rfl | hi
    · exact isHolonomicDModule_of_isZero (DerivedCategory.isZero_of_isGE _ n i hi)
    · exact (IsHolonomicDModule (X := X)).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app M).symm h
    · exact isHolonomicDModule_of_isZero (DerivedCategory.isZero_of_isLE _ n i hi)

/-- **The functions on a smooth scheme** in any degree are an object of `Hol`. -/
theorem holonomicComplexes_structureModule (n : ℤ) :
    holonomicComplexes X ((DerivedCategory.singleFunctor _ n).obj (structureModule X)) :=
  (holonomicComplexes_single_iff _ n).2 isHolonomicDModule_structureModule

theorem isTriangulated_holonomicComplexes : (holonomicComplexes X).IsTriangulated :=
  inferInstanceAs (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsTriangulated

theorem isClosedUnderIsomorphisms_holonomicComplexes :
    (holonomicComplexes X).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).IsClosedUnderIsomorphisms

/-- A shift is an object of `Hol` exactly when the complex is. -/
theorem holonomicComplexes_shift_iff
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (n : ℤ) :
    holonomicComplexes X (K⟦n⟧) ↔ holonomicComplexes X K := by
  have := isTriangulated_holonomicComplexes (X := X)
  have := isClosedUnderIsomorphisms_holonomicComplexes (X := X)
  refine ⟨fun h => ?_, fun h => (holonomicComplexes X).le_shift n _ h⟩
  exact (holonomicComplexes X).prop_of_iso ((shiftFunctorCompIsoId _ n (-n) (by omega)).app K)
    ((holonomicComplexes X).le_shift (-n) _ h)

/-- The cone of a map in `Hol` is an object of `Hol`. -/
theorem holonomicComplexes_cone
    {T : Triangle (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hT : T ∈ distTriang _) (h₁ : holonomicComplexes X T.obj₁) (h₂ : holonomicComplexes X T.obj₂) :
    holonomicComplexes X T.obj₃ := by
  have := isTriangulated_holonomicComplexes (X := X)
  have := isClosedUnderIsomorphisms_holonomicComplexes (X := X)
  exact (holonomicComplexes X).ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- **Direct images of objects of `Hol`** are objects of `Hol`. -/
theorem holonomicComplexes_directImage [QuasiCompact X.hom] {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] [Y.left.IsSeparated]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (f : X ⟶ Y)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) : holonomicComplexes Y ((directImage f).obj K) :=
  LanglandsSatake.holonomicComplexes_directImage f K hK

/-- **The dual of an object of `Hol`** is an object of `Hol`. -/
theorem holonomicComplexes_duality
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) : holonomicComplexes X ((duality X).obj (op K)) :=
  ClassicalLanglands.holonomicComplexes_duality X K hK

omit [CharZero k] [Smooth X.hom] in
/-- Its cohomology in every degree is the module. -/
theorem nonempty_homology_constantComplex
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (differentialOperatorSheaf X)) i).obj
      (DerivedCategory.Q.obj (constantComplex M)) ≅ M) :=
  ⟨(DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫
    (ShortComplex.HomologyData.ofZeros ((constantComplex M).sc i) rfl rfl).left.homologyIso⟩

omit [CharZero k] [Smooth X.hom] in
/-- Unless the module is zero the complex is not bounded. -/
theorem not_holonomicComplexes_constantComplex
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (hM : ¬ IsZero M) :
    ¬ holonomicComplexes X (DerivedCategory.Q.obj (constantComplex M)) := by
  rintro ⟨⟨-, b, hb⟩, -⟩
  obtain ⟨e⟩ := nonempty_homology_constantComplex M (b + 1)
  have : (DerivedCategory.Q.obj (constantComplex M)).IsLE b := hb
  exact hM ((DerivedCategory.isZero_of_isLE _ b (b + 1) (lt_add_one b)).of_iso e.symm)

end General

section Values

attribute [local instance] HasDerivedCategory.standard

/-- `Spec k` over itself. -/
abbrev pointScheme (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The affine line over `k`. -/
abbrev affineLine (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

variable (k : Type u) [Field k] [CharZero k]

instance smooth_point : Smooth (pointScheme k).hom :=
  inferInstanceAs (Smooth (𝟙 _))

instance smooth_affineSpace : Smooth (affineLine k).hom := by
  have : SmoothOfRelativeDimension 1 (affineLine k).hom := by
    change SmoothOfRelativeDimension 1 (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin 1)
  exact SmoothOfRelativeDimension.smooth 1 _

/-- `O` of a point in any degree is an object of `Hol`. -/
theorem holonomicComplexes_structureModule_point (n : ℤ) :
    holonomicComplexes (pointScheme k) ((DerivedCategory.singleFunctor _ n).obj
      (structureModule (pointScheme k))) :=
  (holonomicComplexes_single_iff (X := pointScheme k) (structureModule (pointScheme k)) n).2
    (isHolonomic_structureModule_point k)

/-- `D` of the affine line in degree `n` is no object of `Hol`. -/
theorem not_holonomicComplexes_operators (n : ℤ) :
    ¬ holonomicComplexes (affineLine k) ((DerivedCategory.singleFunctor _ n).obj
      (SheafOfModules.unit (differentialOperatorSheaf (affineLine k)))) := by
  intro h
  exact not_isHolonomic_operators k 1 one_ne_zero
    ((IsHolonomicDModule (X := affineSpace k 1)).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app _) (h.2 n))

omit [CharZero k] in
/-- `O` of a point in every degree is no object of `Hol`, though all its cohomology is
holonomic. -/
theorem not_holonomicComplexes_constant_point :
    ¬ holonomicComplexes (pointScheme k)
      (DerivedCategory.Q.obj (constantComplex (structureModule (pointScheme k)))) := by
  refine not_holonomicComplexes_constantComplex (X := pointScheme k)
    (structureModule (pointScheme k)) fun h => ?_
  have hne : Nonempty (⊤ : (pointScheme k).left.Opens) := ⟨⟨(default : PrimeSpectrum k), trivial⟩⟩
  have h1 := congrArg (fun f : structureModule (pointScheme k) ⟶ structureModule (pointScheme k) =>
    f.val.app (.op ⊤) (1 : Γ((pointScheme k).left, ⊤))) ((IsZero.iff_id_eq_zero _).1 h)
  exact one_ne_zero (α := Γ((pointScheme k).left, ⊤)) h1

end Values

section Rational

attribute [local instance] HasDerivedCategory.standard

/-- `O` of the point over `ℚ` in every degree is no object of `Hol`. -/
theorem not_holonomicComplexes_constant_rat :
    ¬ holonomicComplexes (pointScheme ℚ)
      (DerivedCategory.Q.obj (constantComplex (structureModule (pointScheme ℚ)))) :=
  not_holonomicComplexes_constant_point ℚ

/-- `D` of the affine line over `ℚ` in degree zero or one is no object of `Hol`. -/
theorem not_holonomicComplexes_operators_rat :
    ¬ holonomicComplexes (affineLine ℚ) ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (differentialOperatorSheaf (affineLine ℚ)))) ∧
      ¬ holonomicComplexes (affineLine ℚ) ((DerivedCategory.singleFunctor _ 1).obj
        (SheafOfModules.unit (differentialOperatorSheaf (affineLine ℚ)))) :=
  ⟨not_holonomicComplexes_operators ℚ 0, not_holonomicComplexes_operators ℚ 1⟩

end Rational

end ClassicalLanglands.HolonomicComplexesTests

end
