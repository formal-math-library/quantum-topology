import Canon.CategoryTheory.Presentable.DGCategory.Trace
import Canon.Lemmas.FurtherTheory.ZeroTensor
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Tests of twisted Hochschild categories

* `exists_isEquivalence`: the tensor square and the twist determine the infinity-category.
* `exists_twistedHochschild_zero`: the zero category is the Hochschild category of itself.

For sheaves on a perfect stack with an endomorphism the Hochschild category consists of the sheaves
on the fixed points: see `Canon.Lemmas.ComplementaryLemmas.TwistedHochschild.Proofs.Sheaves`.
-/

namespace ComplementaryLemmas.TwistedHochschildSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat SSet.SymmetricMonoidalDGCat
  FurtherTheory.ZeroTensor

/-- **The tensor square and the twist determine the infinity-category**: every other universal
functor out of the same bar construction ends in an equivalent one. -/
theorem exists_isEquivalence {V A : SymmetricMonoidalInfinityCategory.{u}} {i : V.total ⟶ A.total}
    {F : A.total ⟶ A.total} (H : TwistedHochschild.{w} i F) {T : SSet.{u}}
    {P : functorBar (associativeMonoidal A.proj) (associativeMonoidal A.proj)
      H.square.continuous_mult.assoc
      (H.continuous_idTensor.assoc ≫ H.square.continuous_mult.assoc) ⟶ T}
    (hP : IsStableRelativeTensor.{w} (associativeMonoidal H.square.cat.proj)
      (rightModuleOfFunctor.toAlgebra _ _) (leftModuleOfFunctor.toAlgebra _ _) P) :
    ∃ φ : H.cat ⟶ T, PreservesSmallColimits.{w} φ ∧ InfinityCat.IsEquivalence φ ∧
      AreNaturallyEquivalent (H.pair ≫ φ) P :=
  H.isStableRelativeTensor.exists_isEquivalence hP

/-- The zero category, with its only tensor product. -/
abbrev zero : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, 𝟙 NFin.{u}, inferInstance⟩

/-- The identity of the zero category is a continuous tensor functor. -/
theorem isContinuousTensorFunctor_zero :
    IsContinuousTensorFunctor.{w} zero.{u} zero (𝟙 _) where
  isSymmetricMonoidal := ⟨Category.id_comp _, fun _ h => h⟩
  preservesSmallColimits := preservesSmallColimits_of_isTerminal (isTerminalFibre _ _) _

/-- The underlying monoidal functor of the identity of the zero category. -/
theorem isMonoidalFunctor_zero :
    IsMonoidalFunctor (associativeMonoidal (𝟙 NFin.{u})) (associativeMonoidal (𝟙 _))
      isContinuousTensorFunctor_zero.{w, u}.assoc ∧
    isContinuousTensorFunctor_zero.{w, u}.assoc = 𝟙 _ := by
  have := isIso_associativeMonoidal_id.{u}
  have h : isContinuousTensorFunctor_zero.{w, u}.assoc = 𝟙 _ :=
    Limits.pullback.hom_ext (by simp [FurtherTheory.associativeFunctor])
      (by simp [FurtherTheory.associativeFunctor])
  exact ⟨isMonoidalFunctor_of_isIso _ (by rw [h, Category.id_comp]), h⟩

/-- The exterior product of the zero category with itself over itself. -/
theorem exists_exteriorProduct_zero {f : associativeMonoidalTotal (𝟙 NFin.{u}) ⟶ _}
    (hf : IsMonoidalFunctor (associativeMonoidal (𝟙 NFin.{u})) (associativeMonoidal (𝟙 _)) f) :
    ∃ P : functorBar (associativeMonoidal (𝟙 NFin.{u})) (associativeMonoidal (𝟙 NFin.{u})) f f ⟶
        (deltaUnderlying 1 (associativeMonoidal (𝟙 NFin.{u})) : SSet.{u}),
      InfinityCat.IsExteriorProduct _ _ (associativeMonoidal (𝟙 _)) f f f f
        (associativeMonoidal (𝟙 _)) P ∧
        IsStableRelativeTensor.{w} (associativeMonoidal (𝟙 _))
          (rightModuleOfFunctor.toAlgebra _ f) (leftModuleOfFunctor.toAlgebra _ f) P := by
  have := isIso_associativeMonoidal_id.{u}
  exact exists_isStableRelativeTensor _
    (isDeltaMonoidal_associativeMonoidal _).isCoCartesianFibration
    (fun z => (isZeroVertex_of_isTerminal (isTerminalFibre _ _) z).1) hf hf hf

/-- The zero category is its own tensor square. -/
def zeroSquare : RelativeTensorSquare.{w} (V := zero.{u}) (A := zero) (𝟙 _) where
  cat := zero
  inl := 𝟙 _
  inr := 𝟙 _
  mult := 𝟙 _
  presentable_base := isPresentablyStableSymmetricMonoidal_id
  presentable := isPresentablyStableSymmetricMonoidal_id
  presentable_cat := isPresentablyStableSymmetricMonoidal_id
  continuous_base := isContinuousTensorFunctor_zero
  continuous_inl := isContinuousTensorFunctor_zero
  continuous_inr := isContinuousTensorFunctor_zero
  continuous_mult := isContinuousTensorFunctor_zero
  inl_mult := Category.id_comp _
  inr_mult := Category.id_comp _
  isEnvelopingAlgebra := by
    obtain ⟨h, h1⟩ := isMonoidalFunctor_zero.{w, u}
    exact ⟨isDeltaMonoidal_associativeMonoidal _, h, by rw [h1, Category.id_comp],
      by rw [h1, Category.id_comp], exists_exteriorProduct_zero h⟩

/-- **The Hochschild category of the zero category is zero.** -/
theorem exists_twistedHochschild_zero :
    ∃ H : TwistedHochschild.{w} (V := zero.{u}) (A := zero) (𝟙 _) (𝟙 _),
      Nonempty (Limits.IsTerminal H.cat) := by
  have := isIso_associativeMonoidal_id.{u}
  obtain ⟨h, h1⟩ := isMonoidalFunctor_zero.{w, u}
  obtain ⟨P, -, hP⟩ := exists_exteriorProduct_zero.{w} h
  have key : ∀ g, g = isContinuousTensorFunctor_zero.{w, u}.assoc →
      ∃ P : functorBar (associativeMonoidal (𝟙 NFin.{u})) (associativeMonoidal (𝟙 NFin.{u}))
          isContinuousTensorFunctor_zero.{w, u}.assoc g ⟶
          (deltaUnderlying 1 (associativeMonoidal (𝟙 NFin.{u})) : SSet.{u}),
        IsStableRelativeTensor.{w} (associativeMonoidal (𝟙 _))
          (rightModuleOfFunctor.toAlgebra _ _) (leftModuleOfFunctor.toAlgebra _ g) P := by
    rintro _ rfl
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := key (isContinuousTensorFunctor_zero.{w, u}.assoc ≫
    isContinuousTensorFunctor_zero.{w, u}.assoc) (by rw [h1, Category.id_comp])
  exact ⟨⟨zeroSquare, 𝟙 _, isContinuousTensorFunctor_zero, rfl, rfl, _, P, hP⟩,
    ⟨isTerminalFibre _ _⟩⟩

end ComplementaryLemmas.TwistedHochschildSanity
