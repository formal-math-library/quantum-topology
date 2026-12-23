import Canon.ClassicalLanglands.QuasiCoherentDerived
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Localized

/-!
# The derived functors of quasi-coherent sheaves

The localisation of the tuples of K-flat complexes relative to the base is a family of derived
categories of quasi-coherent sheaves.  The derived functors are then the functors between its
values that coCartesian transport gives.

## Main definitions and results

* `AlgebraicGeometry.Scheme.isDerivedQCohFamily_qcohFamily`: the localisation is a family.
* `AlgebraicGeometry.Scheme.isDerivedPullback_iff`, `isDerivedPushforward_iff`,
  `isDerivedTensor_iff`, `isExternalTensor_iff`, `isIntegralFunctor_iff`, `isSheafInDegree_iff`,
  `hasBoundedCoherentCohomology_iff`, `isShiftFunctor_iff`, `isBaseLinear_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

namespace AlgebraicGeometry.Scheme

section

variable (S : Scheme.{u}) [S.IsSeparated] [CompactSpace S]

/-- The family of derived categories is an inner fibration. -/
instance innerFibration_qcohFamily : InnerFibration (qcohFamily S) :=
  ⟨(relativeLocalizationData _ _).hp⟩

/-- The total space of the family of derived categories is a quasicategory. -/
instance quasicategory_qcohTotal : Quasicategory (qcohTotal S) :=
  quasicategory_of_innerFibration (qcohFamily S)

/-- **The localisation of the tuples of K-flat complexes relative to the base is a family of derived
categories of quasi-coherent sheaves.** -/
theorem isDerivedQCohFamily_qcohFamily :
    IsDerivedQCohFamily (quasicompactSeparated S) (qcohLocalization S) (qcohFamily S) :=
  isDerivedQCohFamily_relativeLocalization _

end

variable {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  {X Y Z : (quasicompactSeparated S).FullSubcategory}

/-- Derived pullbacks are the pullbacks of the family. -/
theorem isDerivedPullback_iff {f : Y ⟶ X}
    {F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y} :
    IsDerivedPullback q f F ↔ IsFamilyPullback (qcohFamily S) f F :=
  Iff.rfl

/-- Derived pushforwards are the pushforwards of the family. -/
theorem isDerivedPushforward_iff {f : Y ⟶ X}
    {R : (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q X} :
    IsDerivedPushforward q f R ↔ IsFamilyPushforward (qcohFamily S) f R :=
  Iff.rfl

/-- Derived tensor products are the tensor products of the family. -/
theorem isDerivedTensor_iff
    {T : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X} :
    IsDerivedTensor q X T ↔ IsFamilyTensor (qcohFamily S) X T :=
  and_iff_right ((isDerivedQCohFamily_qcohFamily S).isSymmetricMonoidal_schemeFibreProj X)

/-- Tensoring with an object is tensoring with it in the family. -/
theorem isTensorWith_iff {c : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌}
    {F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X} :
    IsTensorWith q c F ↔ IsTensoringWith (qcohFamily S) c F :=
  exists_congr fun _ => and_congr_left' isDerivedTensor_iff

/-- Sheaves in a degree are those of the family. -/
theorem isSheafInDegree_iff {M : X.obj.left.Modules} {n : ℤ}
    {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} :
    IsSheafInDegree q L M n x ↔ IsPlacedSheaf (qcohFamily S) (qcohLocalization S) M n x :=
  Iff.rfl

/-- Bounded coherent cohomology is a bounded coherent model in the family. -/
theorem hasBoundedCoherentCohomology_iff {x : (derivedQCoh q X : SSet.{u + 1}) _⦋0⦌} :
    HasBoundedCoherentCohomology q L x ↔
      HasBoundedCoherentModel (qcohFamily S) (qcohLocalization S) x :=
  Iff.rfl

/-- Shifts are those of the family. -/
theorem isShiftFunctor_iff {n : ℤ} {F : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X} :
    IsShiftFunctor q L n F ↔ IsFamilyShift (qcohFamily S) (qcohLocalization S) n F :=
  exists_congr fun _ => and_congr isSheafInDegree_iff isTensorWith_iff

/-- External tensor products are those of the family for the projections of a product. -/
theorem isExternalTensor_iff {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (sq : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom)
    {G : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q Z} :
    IsExternalTensor q p₁ p₂ G ↔ IsFamilyExternalTensor (qcohFamily S) p₁ p₂ G :=
  (and_iff_right sq).trans (exists₃_congr fun _ _ _ => and_congr_right' (and_congr_right'
    (and_congr_left' isDerivedTensor_iff)))

/-- Integral functors are those of the family for the projections of a product. -/
theorem isIntegralFunctor_iff {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (sq : IsPullback p₁.hom.left p₂.hom.left X.obj.hom Y.obj.hom)
    {c : (derivedQCoh q Z : SSet.{u + 1}) _⦋0⦌}
    {Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y} :
    IsIntegralFunctor q p₁ p₂ c Φ ↔ IsFamilyIntegral (qcohFamily S) p₁ p₂ c Φ :=
  (and_iff_right sq).trans (exists₃_congr fun _ _ _ => and_congr_right' (and_congr_left'
    isTensorWith_iff))

/-- Functors linear over a base are those of the family. -/
theorem isBaseLinear_iff {a : X ⟶ Z} {b : Y ⟶ Z}
    {Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y} :
    IsBaseLinear q a b Φ ↔ IsFamilyLinear (qcohFamily S) a b Φ := by
  have h := isDerivedQCohFamily_qcohFamily S
  constructor
  · rintro ⟨Fa, Fb, ha, hb, G, hG, U, V, -, -, hcl⟩
    exact ⟨Fa, Fb, ha, hb, G, hG, U, V, hcl⟩
  · rintro ⟨Fa, Fb, ha, hb, G, hG, U, V, hU, hV, hcl⟩
    exact ⟨Fa, Fb, ha, hb, G, hG, U, V, h.isEquivalence_underlying ha.1 hU,
      h.isEquivalence_underlying hb.1 hV, hU, hV, hcl⟩

end AlgebraicGeometry.Scheme
