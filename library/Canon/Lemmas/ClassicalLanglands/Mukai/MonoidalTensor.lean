import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalPullback
import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.SegalInverse
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The monoidal derived category and derived functors

The underlying infinity-category of `D(X)^⊗` is `D(X)`, and through this identification a
monoidal pullback gives a derived pullback and a derived tensor product gives the product of
`D(X)^⊗`.

## Main results

* `AlgebraicGeometry.Scheme.exists_deltaUnderlyingIso`: the identification.
* `AlgebraicGeometry.Scheme.IsMonoidalPullback.isDerivedPullback`: derived pullbacks.
* `AlgebraicGeometry.Scheme.IsFamilyTensor.isMonoidalProduct`: derived tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Limits

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  (q : E ⟶ operatorBase P)

/-- **`D(X)` underlies `D(X)^⊗`.** -/
theorem exists_deltaUnderlyingIso (X : P.FullSubcategory) :
    ∃ j : (deltaUnderlying 1 (monoidalQCoh.proj q X) : SSet.{u + 1}) ≅
        (familyValue q X : SSet.{u + 1}),
      j.hom ≫ (familyValue q X).ι =
        (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι ≫ monoidalQCoh.incl q X :=
  exists_fibre_iso_of_isPullback (isPullback_monoidalQCoh q X) (operatorBase.ofScheme_corolla X)

variable {q} (hq : IsCoCartesianFibration q) {X Y : P.FullSubcategory}
  {j : (deltaUnderlying 1 (monoidalQCoh.proj q X) : SSet.{u + 1}) ≅
    (familyValue q X : SSet.{u + 1})}
  (hj : j.hom ≫ (familyValue q X).ι =
    (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι ≫ monoidalQCoh.incl q X)

include hj

/-- A monoidal pullback restricts to a derived pullback. -/
theorem IsMonoidalPullback.isDerivedPullback
    {j' : (deltaUnderlying 1 (monoidalQCoh.proj q Y) : SSet.{u + 1}) ≅
      (familyValue q Y : SSet.{u + 1})}
    (hj' : j'.hom ≫ (familyValue q Y).ι =
      (deltaUnderlying 1 (monoidalQCoh.proj q Y)).ι ≫ monoidalQCoh.incl q Y)
    {f : Y ⟶ X} {F : monoidalQCoh q X ⟶ monoidalQCoh q Y} (hF : IsMonoidalPullback q f F) :
    IsFamilyPullback q f (j.inv ≫ fibreMap F hF.1 (NDelta.corolla 1) ≫ j'.hom) := by
  obtain ⟨h, h₀, h₁, hh, hc⟩ := hF.exists_transformation
  let g := j.inv ≫ (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι
  have hg : g ≫ monoidalQCoh.incl q X = (familyValue q X).ι := by
    rw [Category.assoc, ← hj, Iso.inv_hom_id_assoc]
  refine ⟨g ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hh]
    refine operatorBase.hom_ext ?_ ?_
    · have : SSet.yonedaEquiv.symm (operatorBase.edge f (𝟙 (FinPtd.of 1))).edge ≫
          operatorBase.toSchemes = SSet.yonedaEquiv.symm
            (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      simp only [monoidalQCoh.pullbackBase, Category.assoc, operatorBase.pair_toSchemes,
        whiskerRight_snd_assoc, this]
    · simp only [monoidalQCoh.pullbackBase, Category.assoc, operatorBase.pair_toFinPointed,
        whiskerRight_fst_assoc, g]
      rw [← Category.assoc (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι, fibre_ι_comp, const_comp]
      have : SSet.yonedaEquiv.symm (operatorBase.edge f (𝟙 (FinPtd.of 1))).edge ≫
          operatorBase.toFinPointed = (SSet.const (NFin.pt 1) : Δ[1] ⟶ NFin.{u + 1}) := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const_edge]
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [this]
      exact (comp_const _ _).trans ((congrArg SSet.const cut_corolla).trans (comp_const _ _).symm)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀, hg]
  · rw [ι₁_comp_assoc, h₁, Category.assoc j.inv, Category.assoc, Category.assoc, hj']
    refine congrArg (j.inv ≫ ·) ?_
    rw [← Category.assoc (fibreMap F hF.1 _), fibreMap, Subcomplex.lift_ι, Category.assoc]

include hq in
/-- **A derived tensor product is the product of `D(X)^⊗`.** -/
theorem IsFamilyTensor.isMonoidalProduct (hX : IsDeltaMonoidal 1 (monoidalQCoh.proj q X))
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) :
    IsMonoidalProduct (monoidalQCoh.proj q X) ((j.hom ⊗ₘ j.hom) ≫ T ≫ j.inv) := by
  obtain ⟨A, G₂, hA, hG, hAG⟩ := hT
  have := hq.1
  have := hX.isCoCartesianFibration.1
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  have := fun m => quasicategory_fibre q (operatorBase.pt X m)
  have := fun t => quasicategory_fibre (monoidalQCoh.proj q X) t
  have sq := isPullback_monoidalQCoh q X
  obtain ⟨F₀, F₁, D, G, h₀, h₁, hD, hη, hε⟩ :=
    hX.exists_segal_inverse (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (1 : Fin 3)))
  have hv₂ : (operatorBase.ofScheme X).app _ (NDelta.pt fun _ : Fin 1 => ⦋2⦌) =
      operatorBase.pt X 2 := ComposableArrows.ext₀ rfl
  have hv₁ := operatorBase.ofScheme_corolla X
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hv₂
  have key : ∀ {F : (fibre (monoidalQCoh.proj q X) (NDelta.pt fun _ : Fin 1 => ⦋2⦌) :
      SSet.{u + 1}) ⟶ fibre (monoidalQCoh.proj q X) (NDelta.corolla 1)}
      (f : Edge (NDelta.pt.{u + 1} fun _ : Fin 1 => ⦋2⦌) (NDelta.corolla 1))
      (α : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1),
      (NDelta.cut 1).app _ f.edge = ComposableArrows.mk₁ α →
      IsAssociatedFunctor (monoidalQCoh.proj q X) f F →
        IsAssociatedFunctor q (operatorBase.edge (𝟙 X) α) (e₂.inv ≫ F ≫ j.hom) := by
    intro F f α hα hF
    refine exists_isAssociatedFunctor_app_of_isPullback sq hq f (operatorBase.edge (𝟙 X) α) ?_
      e₂ he₂ j hj hv₂ hv₁ hF
    refine (congrArg (fun z => Functor.prod'
      ((SSet.const (nerveEquiv.symm (op X)) : _ ⟶ nerve P.FullSubcategoryᵒᵖ).app _ f.edge) z)
        hα).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have k₀ := key _ (FinPtd.rho 2 0) (by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext i
    fin_cases i <;> rfl) h₀
  have k₁ := key _ (FinPtd.rho 2 1) (by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext i
    fin_cases i <;> rfl) h₁
  have kD := key _ (FinPtd.fold 2) (by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext i
    fin_cases i <;> rfl) hD
  refine ⟨hX, F₀, F₁, D, G, h₀, h₁, hD, hη, hε, ?_⟩
  -- the three functors are those of the family
  have i₀ := (IsAssociatedFunctor.areNaturallyEquivalent hq rfl (hG 0) k₀).comp_left e₂.hom
  have i₁ := (IsAssociatedFunctor.areNaturallyEquivalent hq rfl (hG 1) k₁).comp_left e₂.hom
  have iD := (IsAssociatedFunctor.areNaturallyEquivalent hq rfl kD hA).comp_left e₂.hom
  simp only [Iso.hom_inv_id_assoc] at i₀ i₁ iD
  have key : AreNaturallyEquivalent (D ≫ j.hom) (lift F₀ F₁ ≫ (j.hom ⊗ₘ j.hom) ≫ T) := by
    refine iD.trans ((hAG.comp_left e₂.hom).trans ?_)
    rw [lift_map_assoc, ← Category.assoc, comp_lift]
    exact (Operators.areNaturallyEquivalent_lift i₀ i₁).comp_right T
  have key' := (key.comp_left G).trans (by
    have := hε.comp_right ((j.hom ⊗ₘ j.hom) ≫ T)
    rwa [Category.id_comp, Category.assoc] at this)
  have := key'.comp_right j.inv
  rwa [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at this

end AlgebraicGeometry.Scheme
