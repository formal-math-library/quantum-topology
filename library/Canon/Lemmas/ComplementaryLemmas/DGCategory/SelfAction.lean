import Canon.Lemmas.FurtherTheory.LinearFunctors.FreeModule
import Canon.Lemmas.FurtherTheory.ProductTensor.Transport
import Canon.Lemmas.InfinityCat.FunctorModule.LeftAction
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.Supplements.InvertibleObjects.MonoidalFunctors

/-!
# Endofunctors that commute with the tensor product

A presentably symmetric monoidal infinity-category acts on itself.  An endofunctor that is linear
for the action of all objects is tensoring with its value at the unit, so it preserves small
colimits, and every object occurs as such a value.  Exact functors that do not preserve infinite
sums, such as infinite products, can only be linear for the action of fewer objects.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.1 for the unit algebra.

## Main results

* `ComplementaryLemmas.DGCategory.preservesSmallColimits_of_selfAction`
* `ComplementaryLemmas.DGCategory.exists_isLinearFunctor_selfAction`
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.leftModuleOfFunctor FurtherTheory FurtherTheory.UnitValue

namespace ComplementaryLemmas.DGCategory

variable {C : SymmetricMonoidalInfinityCategory.{u}}

variable (C) in
/-- A symmetric monoidal infinity-category acting on itself, as a left action. -/
noncomputable abbrev selfAction : commutativeModuleRestriction (selfModule.toBase C.proj) ⟶
    associativeMonoidalTotal C.proj :=
  commutativeModuleRestrictionToMonoidal C.proj (selfModule.toBase C.proj)
    (selfModule.toAlgebra C.proj) (selfModule.toAlgebra_comp C.proj)

/-- The action of a symmetric monoidal infinity-category on itself is that of the monoidal
infinity-category below it. -/
theorem exists_iso_selfAction :
    ∃ e : leftModuleOfFunctor (associativeMonoidal C.proj) (𝟙 _) ≅
        commutativeModuleRestriction (selfModule.toBase C.proj),
      e.hom ≫ selfAction C = toAlgebra (associativeMonoidal C.proj) (𝟙 _) := by
  obtain ⟨e, he⟩ := selfTensored.exists_iso_toOperad C.isSymmetricMonoidal.isCoCartesianFibration
  refine ⟨asIso (pullback.snd _ _) ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he, asIso_hom, ← pullback.condition, Category.comp_id]
  rfl

/-- Monoidal products of a presentably symmetric monoidal infinity-category preserve small colimits
in each variable. -/
theorem preservesColimitsInEachVariable_of_isMonoidalProduct
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    {T : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⊗
      (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⟶
        (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})}
    (hT : IsMonoidalProduct (associativeMonoidal C.proj) T) :
    PreservesColimitsInEachVariable.{w} T := by
  have := C.isSymmetricMonoidal
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct C
  have := isIso_associativeUnderlying C.proj
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hS := isEquivalence_of_isIso (associativeUnderlying C.proj)
  have e := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT
    hT₀.isMonoidalProduct).comp_right (associativeUnderlying C.proj)
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at e
  have := hS.2.1
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hS hS.preservesSmallColimits
    hS.preservesSmallColimits (hC.2 T₀ hT₀) e

/-- The functor underlying an isomorphism over `A` is an isomorphism. -/
theorem underlying_of_iso_comp {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A}
    (e : M' ≅ M) (he : e.hom ≫ r = r') (he' : e.symm.hom ≫ r' = r) :
    (isLinearFunctor_of_iso (p := p) e he).underlying ≫
      (isLinearFunctor_of_iso (p := p) e.symm he').underlying = 𝟙 _ :=
  (cancel_mono (tensoredUnderlying p r').ι).1
    (congrArg ((tensoredUnderlying p r').ι ≫ ·) e.hom_inv_id)

/-- An isomorphism over `A` gives the linear functors that preserve small colimits the same ones. -/
theorem preservesSmallColimits_underlying_of_iso_comp {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {r' : M' ⟶ A} (e : M' ≅ M) (he : e.hom ≫ r = r') {G : M ⟶ M}
    (hG : IsLinearFunctor p r r G)
    (h : ∀ hG' : IsLinearFunctor p r' r' (e.hom ≫ G ≫ e.inv),
      SSet.PreservesSmallColimits.{w} hG'.underlying) :
    SSet.PreservesSmallColimits.{w} hG.underlying := by
  have he' : e.symm.hom ≫ r' = r := by rw [← he, Iso.symm_hom, e.inv_hom_id_assoc]
  have h₁ := isLinearFunctor_of_iso (p := p) e he
  have h₂ := isLinearFunctor_of_iso (p := p) e.symm he'
  have h₃ := h (h₁.comp (hG.comp h₂))
  have h₄ := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlying_of_iso e.symm he')
    (PresentableObj.preservesSmallColimits_comp h₃ (preservesSmallColimits_underlying_of_iso e he))
  rw [← IsLinearFunctor.underlying_comp _ h₁, ← IsLinearFunctor.underlying_comp h₂] at h₄
  have key : ∀ {G' : M ⟶ M} (h' : IsLinearFunctor p r r G'), G' = G →
      h'.underlying = hG.underlying := by
    rintro _ _ rfl
    rfl
  rwa [key _ (by simp)] at h₄

/-- **Linear functors preserve colimits**: an endofunctor of a presentably symmetric monoidal
infinity-category that commutes with the tensor product preserves small colimits. -/
theorem preservesSmallColimits_of_selfAction (hC : C.IsPresentablySymmetricMonoidal.{w})
    {G : commutativeModuleRestriction (selfModule.toBase C.proj) ⟶
      commutativeModuleRestriction (selfModule.toBase C.proj)}
    (hG : IsLinearFunctor (associativeMonoidal C.proj) (selfAction C) (selfAction C) G) :
    SSet.PreservesSmallColimits.{w} hG.underlying := by
  have := C.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal C.proj
  obtain ⟨e, he⟩ := exists_iso_selfAction (C := C)
  obtain ⟨u, hu⟩ := exists_unit hp
  refine preservesSmallColimits_underlying_of_iso_comp e he hG fun hG' => ?_
  refine preservesSmallColimits_underlying_of_unit.{w} hp hp (isMonoidalFunctor_id _) hu
    (fun T hT => preservesColimitsInEachVariable_of_isMonoidalProduct hC hT) ?_ hG'
  have e₁ : fibreMap (𝟙 _) (isMonoidalFunctor_id (associativeMonoidal C.proj)).1
      (NDelta.corolla 1) = 𝟙 _ :=
    (cancel_mono (deltaUnderlying 1 (associativeMonoidal C.proj)).ι).1
      ((Subcomplex.lift_ι _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  rw [e₁]
  exact fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

/-- **Every object is the value at the unit** of an endofunctor that commutes with the tensor
product. -/
theorem exists_isLinearFunctor_selfAction :
    ∃ (S : (tensoredUnderlying (associativeMonoidal C.proj) (selfAction C) : SSet.{u}) ⟶
        underlying C.proj)
      (u : (tensoredUnderlying (associativeMonoidal C.proj) (selfAction C) : SSet.{u}) _⦋0⦌),
      InfinityCat.IsEquivalence S ∧ C.IsUnitObject (S.app _ u) ∧
        ∀ x, ∃ (G : commutativeModuleRestriction (selfModule.toBase C.proj) ⟶
            commutativeModuleRestriction (selfModule.toBase C.proj))
          (hG : IsLinearFunctor (associativeMonoidal C.proj) (selfAction C) (selfAction C) G)
          (e : Edge (hG.underlying.app _ u) x), IsInvertibleEdge e := by
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have hp := isDeltaMonoidal_associativeMonoidal C.proj
  have hA := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id _)
  obtain ⟨e, he⟩ := exists_iso_selfAction (C := C)
  have he' : e.symm.hom ≫ toAlgebra (associativeMonoidal C.proj) (𝟙 _) = selfAction C := by
    rw [← he, Iso.symm_hom, e.inv_hom_id_assoc]
  have h₁ := isLinearFunctor_of_iso (p := associativeMonoidal C.proj) e he
  have h₂ := isLinearFunctor_of_iso (p := associativeMonoidal C.proj) e.symm he'
  obtain ⟨u, hu⟩ := exists_unit hp
  obtain ⟨E⟩ := nonempty_tensors hA
  have hE := isEquivalence_unit_left hp hp (isMonoidalFunctor_id _) hu E
  have e₁ : h₁.underlying ≫ h₂.underlying = 𝟙 _ := underlying_of_iso_comp e he he'
  have e₂ : h₂.underlying ≫ h₁.underlying = 𝟙 _ := underlying_of_iso_comp e.symm he' he
  have e₁' : ∀ y, h₂.underlying.app _ (h₁.underlying.app _ y) = y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (Opposite.op ⦋0⦌)) y
  have e₂' : ∀ y, h₁.underlying.app _ (h₂.underlying.app _ y) = y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (Opposite.op ⦋0⦌)) y
  refine ⟨h₂.underlying ≫ source₀ _ ≫ associativeUnderlying C.proj, h₁.underlying.app _ u, ?_, ?_,
    fun x => ?_⟩
  · have : IsIso h₂.underlying := ⟨h₁.underlying, e₂, e₁⟩
    have hS := isEquivalence_source₀ hp
    have := hS.1
    have := hS.2.1
    have := quasicategory_of_iso (asIso h₂.underlying).symm
    exact (isEquivalence_of_isIso _).comp (hS.comp (isEquivalence_of_isIso _))
  · refine (congrArg (fun y => C.IsUnitObject ((associativeUnderlying C.proj).app _
      ((source₀ (associativeMonoidal C.proj)).app _ y))) (e₁' u)).mpr ?_
    exact Supplements.InvertibleObjects.isMonoidalUnit_iff_isUnitObject.1 hu
  · obtain ⟨_, _, K, -, hK⟩ := id hE
    obtain ⟨f, hf⟩ := hK.exists_edge (h₂.underlying.app _ x)
    let m := K.app _ (h₂.underlying.app _ x)
    have hm := E.isLinearFunctor hA m
    have e₃ : (h₂.comp (hm.comp h₁)).underlying = h₂.underlying ≫ (lift (𝟙 _) (SSet.const m) ≫
        E.value₀) ≫ h₁.underlying := by
      rw [IsLinearFunctor.underlying_comp h₂ (hm.comp h₁), IsLinearFunctor.underlying_comp hm h₁,
        E.underlying_eq hm]
    have e₄ : (h₂.comp (hm.comp h₁)).underlying.app _ (h₁.underlying.app _ u) =
        h₁.underlying.app _ ((lift (SSet.const u) (𝟙 _) ≫ E.value₀).app _ m) := by
      have e₅ : (lift (𝟙 _) (SSet.const m) ≫ E.value₀).app _ u =
          (lift (SSet.const u) (𝟙 _) ≫ E.value₀).app _ m :=
        congrArg (E.value₀.app _) (Prod.ext (SSet.const_app_vertex u m).symm
          (SSet.const_app_vertex m u))
      rw [e₃]
      refine Eq.trans ?_ (congrArg (h₁.underlying.app _) e₅)
      exact congrArg (fun y => h₁.underlying.app _ ((lift (𝟙 _) (SSet.const m) ≫ E.value₀).app _ y))
        (e₁' u)
    refine ⟨_, h₂.comp (hm.comp h₁), ?_⟩
    rw [e₄]
    have key : ∀ z, h₁.underlying.app _ (h₂.underlying.app _ x) = z →
        ∃ e : Edge (h₁.underlying.app _ ((lift (SSet.const u) (𝟙 _) ≫ E.value₀).app _ m)) z,
          IsInvertibleEdge e := by
      rintro _ rfl
      exact ⟨f.map h₁.underlying, hf.map h₁.underlying⟩
    exact key x (e₂' x)

end ComplementaryLemmas.DGCategory
