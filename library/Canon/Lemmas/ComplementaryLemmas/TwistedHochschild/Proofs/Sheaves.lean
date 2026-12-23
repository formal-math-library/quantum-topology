import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.CategoryTheory.Presentable.DGCategory.Trace
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps

/-!
# The twisted Hochschild category of sheaves on a perfect stack

For an endomorphism `φ` of a perfect stack `X` the Hochschild category of the sheaves on `X`,
twisted by `φ^*`, consists of the sheaves on the stack `X^φ` of fixed points, the intersection in
`X × X` of the diagonal with the graph of `φ`.  For the identity this is the loop stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.1.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SSet.SymmetricMonoidalDGCat

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- The symmetric monoidal infinity-category of sheaves on a prestack. -/
noncomputable abbrev sheaves (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) Y

/-- Sheaves on a perfect stack are presentable and stable. -/
theorem isPresentablyStableSymmetricMonoidal_sheaves (hX : IsPerfectQC X) :
    (sheaves X).IsPresentablyStableSymmetricMonoidal.{u} :=
  ⟨isPresentablySymmetricMonoidal_qc _
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj hX.compact.1,
    (qc_stable_cocomplete (isCoCartesianFamily_simplicialModuleFamilyProj k) X).1⟩

/-- Pullback of sheaves is a continuous tensor functor. -/
theorem isContinuousTensorFunctor_qcPullback (f : X ⟶ Y) :
    IsContinuousTensorFunctor.{u} (sheaves Y) (sheaves X) (qcPullback f) :=
  ⟨isSymmetricMonoidalFunctor_qcPullback _ f, preservesSmallColimits_qcPullback_of_commRing f⟩

/-- Pullback along the identity is the identity. -/
theorem qcPullback_id (Y : Prestack k) : qcPullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (QCTensor Y).ι, qcPullback_ι, simplicialPointsMap_id, MonoidalClosed.pre_id,
    NatTrans.id_app, MonoidalCategory.id_whiskerRight]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The point is a perfect stack. -/
theorem isPerfect_point (k : Type u) [CommRing k] :
    IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
  ⟨point.isDerivedStack k, point.isPerfectQC k
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩

/-- **Sheaves on the square of a perfect stack are the tensor square of the sheaves on it.** -/
noncomputable def sheafSquare (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    RelativeTensorSquare.{u} (V := sheaves (point k)) (A := sheaves X)
      (qcPullback (toPoint X)) where
  cat := sheaves (fibreProduct (toPoint X) (toPoint X))
  inl := qcPullback (fibreProduct.fst _ _)
  inr := qcPullback (fibreProduct.snd _ _)
  mult := qcPullback (diagonalOverGround X)
  presentable_base := isPresentablyStableSymmetricMonoidal_sheaves (isPerfect_point k).2
  presentable := isPresentablyStableSymmetricMonoidal_sheaves hX.2
  presentable_cat := isPresentablyStableSymmetricMonoidal_sheaves
    (isPerfectQC_fibreProduct hX.2 (isPerfect_point k).2 hX.2 _ _)
  continuous_base := isContinuousTensorFunctor_qcPullback _
  continuous_inl := isContinuousTensorFunctor_qcPullback _
  continuous_inr := isContinuousTensorFunctor_qcPullback _
  continuous_mult := isContinuousTensorFunctor_qcPullback _
  inl_mult := by rw [← qcPullback_comp, diagonalOverGround_fst, qcPullback_id]
  inr_mult := by rw [← qcPullback_comp, diagonalOverGround_snd, qcPullback_id]
  isEnvelopingAlgebra := by
    obtain ⟨⟨-, he⟩, ⟨P, hP⟩, hall⟩ := qc_fibreProduct_relativeTensor_proved hX
      (isPerfect_point k) hX (toPoint X) (toPoint X)
    exact isEnvelopingAlgebra_of_stableRelativeTensor
      (isCoCartesianFamily_simplicialModuleFamilyProj k) X he hP (hall P hP)

/-- The endomorphism `(x, y) ↦ (x, φ y)` of the square of `X`. -/
noncomputable def squareTwist (φ : X ⟶ X) : fibreProduct (toPoint X) (toPoint X) ⟶
    fibreProduct (toPoint X) (toPoint X) :=
  fibreProduct.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _ ≫ φ) (hom_ext_point _ _)

/-- **Sheaves on the fixed points of an endomorphism `φ` of a perfect stack `X` are the Hochschild
category of the sheaves on `X`, twisted by `φ^*`.** -/
theorem exists_twistedHochschild_sheaves (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (φ : X ⟶ X) :
    ∃ H : TwistedHochschild.{u} (V := sheaves (point k)) (A := sheaves X) (qcPullback (toPoint X))
        (qcPullback φ), H.square = sheafSquare hX ∧
      H.cat = deltaUnderlying 1 (associativeMonoidal (qcProj
        (fibreProduct (diagonalOverGround X) (diagonalOverGround X ≫ squareTwist φ)))) := by
  have hXX : IsDerivedStack (fibreProduct (toPoint X) (toPoint X)).obj ∧
      IsPerfectQC (fibreProduct (toPoint X) (toPoint X)) :=
    ⟨isDerivedStack_fibreProduct _ _ hX.1 hX.1 (isPerfect_point k).1,
      isPerfectQC_fibreProduct hX.2 (isPerfect_point k).2 hX.2 _ _⟩
  obtain ⟨⟨-, he⟩, ⟨P, hP⟩, hall⟩ := qc_fibreProduct_relativeTensor_proved hX hXX hX
    (diagonalOverGround X) (diagonalOverGround X ≫ squareTwist φ)
  obtain ⟨P', -, -, hP', -⟩ := exists_stableRelativeTensor_of_pathReplacement
    (isCoCartesianFamily_simplicialModuleFamilyProj k) _ _ he hP (hall P hP)
  have hc : qcMonoidalPullback (diagonalOverGround X ≫ squareTwist φ) =
      qcMonoidalPullback (squareTwist φ) ≫ qcMonoidalPullback (diagonalOverGround X) :=
    qcMonoidalPullback_comp _ _
  obtain ⟨P'', hP''⟩ : ∃ P : functorBar (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj X)) (qcMonoidalPullback (diagonalOverGround X))
        (qcMonoidalPullback (squareTwist φ) ≫ qcMonoidalPullback (diagonalOverGround X)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj
          (fibreProduct (diagonalOverGround X) (diagonalOverGround X ≫ squareTwist φ)))) :
          SSet.{u + 1}),
      IsStableRelativeTensor.{u}
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (rightModuleOfFunctor.toAlgebra _ _) (leftModuleOfFunctor.toAlgebra _ _) P := by
    rw [← hc]
    exact ⟨P', hP'⟩
  exact ⟨⟨sheafSquare hX, qcPullback (squareTwist φ), isContinuousTensorFunctor_qcPullback _,
    (qcPullback_comp _ _).symm.trans (congrArg qcPullback (fibreProduct.lift_fst _ _ _)),
    (qcPullback_comp _ _).symm.trans ((congrArg qcPullback (fibreProduct.lift_snd _ _ _)).trans
      (qcPullback_comp _ _)), _, P'', hP''⟩, rfl, rfl⟩

end ComplementaryLemmas
