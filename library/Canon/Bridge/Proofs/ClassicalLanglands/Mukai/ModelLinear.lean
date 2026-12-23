import Canon.Bridge.Proofs.ClassicalLanglands.Mukai.LinearPushforward
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleComparison
import Canon.Lemmas.InfinityCat.LinearPrecomposition

/-!
# Integral functors are linear over the base

Let `q` be a coCartesian family of monoidal derived categories of quasi-coherent sheaves and let
`p₁ : Z ⟶ X` and `p₂ : Z ⟶ Y` agree over `B`.  Pullback along `p₁` and tensoring with a kernel
are linear over `D(B)`, and so is pushforward along `p₂` under the projection formula, so the
integral functor with that kernel is linear over `D(B)`.

## Main results

* `AlgebraicGeometry.Scheme.isBaseLinear_of_projectionFormula`: composites
  `Rp₂_* (Lp₁^* x ⊗ c)` are linear.
* `AlgebraicGeometry.Scheme.isBaseLinear_of_isIntegralFunctor`: integral functors are linear.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.leftModuleOfFunctor

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P}

variable {B X Y Z : P.FullSubcategory} {a : X ⟶ B} {b : Y ⟶ B} {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}

/-- **Composites `Rp₂_* (Lp₁^* x ⊗ c)` are linear over the base.** -/
theorem isBaseLinear_of_projectionFormula (hq : IsCoCartesianFibration q)
    (hB : IsDeltaMonoidal 1 (monoidalQCoh.proj q B))
    (hX : IsDeltaMonoidal 1 (monoidalQCoh.proj q X))
    (hY : IsDeltaMonoidal 1 (monoidalQCoh.proj q Y))
    (hZ : IsDeltaMonoidal 1 (monoidalQCoh.proj q Z))
    (w : p₁ ≫ a = p₂ ≫ b) (hproj : SatisfiesProjectionFormula q p₂)
    {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Z}
    {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌}
    {T : (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Z}
    {R : (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Y}
    (hF : IsFamilyPullback q p₁ F) (hT : IsTensoringWith q c T)
    (hR : IsFamilyPushforward q p₂ R)
    (hΦ : InfinityCat.AreNaturallyEquivalent Φ (F ≫ T ≫ R)) :
    IsFamilyLinear q a b Φ := by
  have := quasicategory_nDelta_one.{u + 1}
  have := hq.1
  have : Quasicategory (familyValue q Y : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (familyValue q Z : SSet.{u + 1}) := quasicategory_fibre _ _
  have hp := hB.isCoCartesianFibration
  have hXc := hX.isCoCartesianFibration
  have hYc := hY.isCoCartesianFibration
  have hZc := hZ.isCoCartesianFibration
  obtain ⟨Fa, hFa⟩ := exists_isMonoidalPullback hq a
  obtain ⟨Fb, hFb⟩ := exists_isMonoidalPullback hq b
  obtain ⟨F₁, hF₁⟩ := exists_isMonoidalPullback hq p₁
  obtain ⟨F₂, hF₂⟩ := exists_isMonoidalPullback hq p₂
  have mA := hFa.isMonoidalFunctor hq
  have mB := hFb.isMonoidalFunctor hq
  have mG := ((hFa.comp hq rfl hF₁).isMonoidalFunctor hq)
  obtain ⟨H, H₀, H₁, hH, hHi⟩ := (hFa.comp hq rfl hF₁).exists_invertibleTransformation hq
    (hFb.comp hq w.symm hF₂)
  obtain ⟨ψ, hψ, hψu⟩ := mG.exists_linearComparison hp hZc (g' := Fb ≫ F₂)
    (hFb.comp hq w.symm hF₂).1 H₀ H₁ hH hHi
  obtain ⟨jX, hjX⟩ := exists_deltaUnderlyingIso q X
  obtain ⟨jY, hjY⟩ := exists_deltaUnderlyingIso q Y
  obtain ⟨jZ, hjZ⟩ := exists_deltaUnderlyingIso q Z
  -- the identifications with the derived categories
  have hU : ∀ {W : P.FullSubcategory}
      {j : (deltaUnderlying 1 (monoidalQCoh.proj q W) : SSet.{u + 1}) ≅
        (familyValue q W : SSet.{u + 1})}
      (_ : j.hom ≫ (familyValue q W).ι =
        (deltaUnderlying 1 (monoidalQCoh.proj q W)).ι ≫ monoidalQCoh.incl q W)
      {G : monoidalQCoh q B ⟶ monoidalQCoh q W}
      (hG : G ≫ monoidalQCoh.proj q W = monoidalQCoh.proj q B),
      (fibreSource hG 0 ≫ j.hom) ≫ (familyValue q W).ι =
        (tensoredUnderlying (monoidalQCoh.proj q B) (toAlgebra (monoidalQCoh.proj q W) G)).ι ≫
          source (monoidalQCoh.proj q W) G ≫ monoidalQCoh.incl q W := by
    intro W j hj G hG
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hj)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ monoidalQCoh.incl q W)
      (fibreMapTo_ι _ _ _)).trans (Category.assoc _ _ _))
  obtain ⟨R', hR', hR'u⟩ := hproj.exists_linearPushforward hq hB hY hZ mB hF₂
    (hFb.comp hq w.symm hF₂).1 hR (hU hjY hFb.1) (hU hjZ (hFb.comp hq w.symm hF₂).1)
  -- tensoring the pullback with the kernel
  obtain ⟨T', hT', hTT⟩ := hT
  let c' := jZ.inv.app _ c
  have hP := hT'.isMonoidalProduct hq hjZ hZ
  obtain ⟨t, ht, hts⟩ := transformData.exists_outputs (qB := monoidalQCoh.proj q X)
    (qE := monoidalQCoh.proj q Z) (rfl : Fa ≫ F₁ = _)
  obtain ⟨T₁, H', hT₁, hTK, H₀', H₁', hH', hHi'⟩ := transformData.exists_linearFamily hp hXc hZ
    mA (hF₁.isMonoidalFunctor hq) t ht hts
  let U := (tensoredUnderlying (monoidalQCoh.proj q B)
    (toAlgebra (monoidalQCoh.proj q X) Fa) : SSet.{u + 1})
  let j := (tensoredUnderlying (monoidalQCoh.proj q B) (toAlgebra (monoidalQCoh.proj q X) Fa)).ι ▷
    (deltaUnderlying 1 (monoidalQCoh.proj q Z) : SSet.{u + 1})
  let T₀ : U ⊗ (deltaUnderlying 1 (monoidalQCoh.proj q Z) : SSet.{u + 1}) ⟶
      tensoredUnderlying (monoidalQCoh.proj q B) (toAlgebra (monoidalQCoh.proj q Z) (Fa ≫ F₁)) :=
    Subcomplex.lift (j ≫ T₁) (range_le_fibre _ _ _ (by
      rw [Category.assoc, reassoc_of% hT₁, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hT₀ : T₀ ≫ (tensoredUnderlying (monoidalQCoh.proj q B)
      (toAlgebra (monoidalQCoh.proj q Z) (Fa ≫ F₁))).ι = j ≫ T₁ := Subcomplex.lift_ι _ _
  have := hXc.1
  have := hZc.1
  have : Quasicategory (deltaUnderlying 1 (monoidalQCoh.proj q Z) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hval := areNaturallyEquivalent_of_areEquivalentMaps
    ((transformData.areEquivalentMaps_family hp mA (hF₁.isMonoidalFunctor hq) mG.1 hP ht hts H₀'
      H₁' hH' hHi' hT₀).precomp (lift (𝟙 U) (SSet.const c')))
  -- the linear functor
  refine ⟨Fa, Fb, hFa, hFb, (lift (𝟙 _) (SSet.const c') ≫ T₁) ≫ ψ ≫ R',
    (hTK c').comp (hψ.comp hR'), fibreSource hFa.1 0 ≫ jX.hom, fibreSource hFb.1 0 ≫ jY.hom,
    hU hjX hFa.1, hU hjY hFb.1, ?_⟩
  rw [IsLinearFunctor.underlying_comp (hTK c') (hψ.comp hR'),
    IsLinearFunctor.underlying_comp hψ hR']
  have e₀ : (hTK c').underlying = lift (𝟙 U) (SSet.const c') ≫ T₀ := by
    rw [← cancel_mono (tensoredUnderlying (monoidalQCoh.proj q B)
      (toAlgebra (monoidalQCoh.proj q Z) (Fa ≫ F₁))).ι, Category.assoc, hT₀,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    simp only [j, ← Category.assoc]
    refine congrArg (· ≫ T₁) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [U]
  -- pushforward and comparison
  have s₁ : AreNaturallyEquivalent
      (((hTK c').underlying ≫ hψ.underlying ≫ hR'.underlying) ≫ fibreSource hFb.1 0 ≫ jY.hom)
      ((hTK c').underlying ≫ fibreSource mG.1 0 ≫ jZ.hom ≫ R) := by
    have h₁ := (hR'u.comp_left ((hTK c').underlying ≫ hψ.underlying))
    have h₂ := ((hψu.symm).comp_left (hTK c').underlying).comp_right (jZ.hom ≫ R)
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  -- the value of the tensor product
  have s₂ : AreNaturallyEquivalent ((hTK c').underlying ≫ fibreSource mG.1 0 ≫ jZ.hom ≫ R)
      ((fibreSource hFa.1 0 ≫ jX.hom) ≫ F ≫ T ≫ R) := by
    have h₁ := hval.comp_right (jZ.hom ≫ R)
    have e₁ : (lift (𝟙 U) (SSet.const c') ≫ (fibreSource hFa.1 0 ≫
          fibreMap F₁ hF₁.1 (NDelta.corolla 1)) ▷ _ ≫ (jZ.hom ⊗ₘ jZ.hom) ≫ T' ≫ jZ.inv) ≫
            jZ.hom ≫ R =
        (fibreSource hFa.1 0 ≫ jX.hom) ≫ (jX.inv ≫ fibreMap F₁ hF₁.1 (NDelta.corolla 1) ≫
          jZ.hom) ≫ (lift (𝟙 _) (SSet.const c) ≫ T') ≫ R := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ T' ≫ R) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [lift_whiskerRight, Category.id_comp, lift_map, lift_fst, Category.assoc,
          comp_lift, Category.comp_id]
        exact (Category.assoc _ _ _).trans ((congrArg (fibreSource hFa.1 0 ≫ ·)
          (Iso.hom_inv_id_assoc jX _).symm).trans (Category.assoc _ _ _).symm)
      · simp [c']
    rw [e₀]
    simp only [Category.assoc] at h₁ e₁ ⊢
    refine (e₁ ▸ h₁).trans ?_
    have hFF : AreNaturallyEquivalent
        (jX.inv ≫ fibreMap F₁ hF₁.1 (NDelta.corolla 1) ≫ jZ.hom) F :=
      IsAssociatedFunctor.areNaturallyEquivalent hq rfl (hF₁.isDerivedPullback hjX hjZ) hF
    have h₂ := ((hFF.comp_left (fibreSource hFa.1 0 ≫ jX.hom)).comp_right
      (lift (𝟙 _) (SSet.const c) ≫ T' ≫ R))
    have h₃ := ((hTT.symm.comp_left ((fibreSource hFa.1 0 ≫ jX.hom) ≫ F)).comp_right R)
    simp only [Category.assoc] at h₂ h₃ ⊢
    exact h₂.trans h₃
  exact s₁.trans (s₂.trans (hΦ.symm.comp_left _))

/-- **Integral functors are linear over the base.** -/
theorem isBaseLinear_of_isIntegralFunctor (hq : IsCoCartesianFibration q)
    (hS : ∀ W, IsDeltaMonoidal 1 (monoidalQCoh.proj q W)) (w : p₁ ≫ a = p₂ ≫ b)
    (hproj : SatisfiesProjectionFormula q p₂) {c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌}
    {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y}
    (hΦ : IsFamilyIntegral q p₁ p₂ c Φ) : IsFamilyLinear q a b Φ := by
  obtain ⟨F, T, R, hF, hT, hR, hΦ⟩ := hΦ
  exact isBaseLinear_of_projectionFormula hq (hS B) (hS X) (hS Y) (hS Z) w hproj hF hT hR hΦ

end AlgebraicGeometry.Scheme
