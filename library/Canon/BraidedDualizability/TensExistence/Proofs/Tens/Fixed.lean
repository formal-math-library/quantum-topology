/-
The chosen units and counits at points and copoints.
-/
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ChosenPairs
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Exchange
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Invertible
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.UnitComparison
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.UnitSections
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# The zigzags fix a point and a copoint

A point of a tensor category is the bimodule category of a monoidal functor from vector spaces,
a copoint the one read backwards. The unit and the counit carry each to the other up to mutually
inverse scalars, so both zigzags fix them.

* `BraidedDualizability.TensBridge.LabelData.exists_fixed`.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k]

attribute [local instance] sectLMonoidal sectRMonoidal

variable {H : Type w} [Category.{v} H] [MonoidalCategory H]

/-- An isomorphism with the section at the unit, read over the opposites. -/
theorem exists_sectR_reverse {A B E : TensCat k} (P : TensCat.Product A B E)
    {G : B.mulOpposite.carrier ⥤ E.mulOpposite.carrier} [G.Monoidal]
    (hG : IsCocontinuousLinear k G)
    (j : Prod.sectR (𝟙_ A.mulOpposite.carrier) B.mulOpposite.carrier ⋙
      (reverseProduct P).functor ≅ G) [NatTrans.IsMonoidal j.hom] :
    ∃ (G' : B.carrier ⥤ E.carrier) (_ : G'.Monoidal) (hG' : IsCocontinuousLinear k G')
      (j' : Prod.sectR (𝟙_ A.carrier) B.carrier ⋙ P.functor ≅ G'),
      NatTrans.IsMonoidal j'.hom ∧
        reverse (restrictRight G' hG' (BimodCatB.regular E)) =
          restrictLeft G hG (BimodCatB.regular E.mulOpposite) := by
  let j' : Prod.sectR (𝟙_ A.carrier) B.carrier ⋙ P.functor ≅ reverseFunctor G := j
  refine ⟨reverseFunctor G, reverseMonoidal G, hG, j', ?_, rfl⟩
  refine @NatTrans.IsMonoidal.mk B.carrier (_) (_) E.carrier (_) (_) (_) (_) (_) (_) (_) ?_ ?_
  · exact NatTrans.IsMonoidal.unit (τ := j.hom)
  · intro x y
    refine Eq.trans ?_ (NatTrans.IsMonoidal.tensor (τ := j.hom) y x)
    change (Functor.LaxMonoidal.μ P.functor (𝟙_ A.carrier, x) (𝟙_ A.carrier, y) ≫
        P.functor.map (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (x ⊗ y)))) ≫ j.hom.app _ =
      (Functor.LaxMonoidal.μ P.functor (𝟙_ A.carrier, x) (𝟙_ A.carrier, y) ≫
        P.functor.map (Prod.mkHom (ρ_ (𝟙_ A.carrier)).hom (𝟙 (x ⊗ y)))) ≫ j.hom.app _
    rw [unitors_equal]

/-- An isomorphism with the section at the unit, read over the opposites. -/
theorem exists_sectL_reverse {A B E : TensCat k} (P : TensCat.Product A B E)
    {G : A.mulOpposite.carrier ⥤ E.mulOpposite.carrier} [G.Monoidal]
    (hG : IsCocontinuousLinear k G)
    (j : Prod.sectL A.mulOpposite.carrier (𝟙_ B.mulOpposite.carrier) ⋙
      (reverseProduct P).functor ≅ G) [NatTrans.IsMonoidal j.hom] :
    ∃ (G' : A.carrier ⥤ E.carrier) (_ : G'.Monoidal) (hG' : IsCocontinuousLinear k G')
      (j' : Prod.sectL A.carrier (𝟙_ B.carrier) ⋙ P.functor ≅ G'),
      NatTrans.IsMonoidal j'.hom ∧
        reverse (restrictRight G' hG' (BimodCatB.regular E)) =
          restrictLeft G hG (BimodCatB.regular E.mulOpposite) := by
  let j' : Prod.sectL A.carrier (𝟙_ B.carrier) ⋙ P.functor ≅ reverseFunctor G := j
  refine ⟨reverseFunctor G, reverseMonoidal G, hG, j', ?_, rfl⟩
  refine @NatTrans.IsMonoidal.mk A.carrier (_) (_) E.carrier (_) (_) (_) (_) (_) (_) (_) ?_ ?_
  · exact NatTrans.IsMonoidal.unit (τ := j.hom)
  · intro x y
    refine Eq.trans ?_ (NatTrans.IsMonoidal.tensor (τ := j.hom) y x)
    change (Functor.LaxMonoidal.μ P.functor (x, 𝟙_ B.carrier) (y, 𝟙_ B.carrier) ≫
        P.functor.map (Prod.mkHom (𝟙 (x ⊗ y)) (λ_ (𝟙_ B.carrier)).hom)) ≫ j.hom.app _ =
      (Functor.LaxMonoidal.μ P.functor (x, 𝟙_ B.carrier) (y, 𝟙_ B.carrier) ≫
        P.functor.map (Prod.mkHom (𝟙 (x ⊗ y)) (ρ_ (𝟙_ B.carrier)).hom)) ≫ j.hom.app _
    rw [unitors_equal]

namespace LabelData

variable (L : LabelData k H) {C E : TensCat k}

/-- The reversed point of a tensor category, followed by the identification of vector spaces with
their opposite, is a copoint of the opposite. -/
theorem hom_reverse_point_comp_vectReversal {A : TensCat k}
    {u : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier}
    [u.Monoidal] (hu : IsCocontinuousLinear k u)
    {u' : (BrTensCat.vect k).toTensCat.carrier ⥤ A.mulOpposite.carrier}
    [u'.Monoidal] (hu' : IsCocontinuousLinear k u') :
    L.hom (reverse (restrictLeft u hu (BimodCatB.regular A))) ≫ L.hom (vectReversal k) =
      L.cofunctorHom u' hu' := by
  have hv := isCocontinuousLinear_vectToReverse k
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular (vectToReverse k) hv
    (reverse (restrictLeft u hu (BimodCatB.regular A)))
  let ru : (BrTensCat.vect k).toTensCat.mulOpposite.carrier ⥤ A.mulOpposite.carrier :=
    reverseFunctor u
  let hru : ru.Monoidal := reverseMonoidal u
  let u₁ : (BrTensCat.vect k).toTensCat.carrier ⥤ A.mulOpposite.carrier :=
    vectToReverse k ⋙ ru
  let hu₁ : u₁.Monoidal := inferInstanceAs (vectToReverse k ⋙ ru).Monoidal
  obtain ⟨φ₀, hφ⟩ := @exists_iso_isMonoidal_of_vect k _ A.mulOpposite u' u₁ ‹u'.Monoidal› hu₁
    hu' (hv.comp k hu)
  let φ : u' ≅ u₁ := φ₀
  have : NatTrans.IsMonoidal φ.hom := hφ
  have r := nonempty_equivalence_restrictRight (M := BimodCatB.regular A.mulOpposite)
    (N := BimodCatB.regular A.mulOpposite) (F := u') (F' := u₁) (hF := hu')
    (hF' := hv.comp k hu) φ ⟨Bicategory.Equivalence.id _⟩
  have s := nonempty_equivalence_restrictRight_restrictRight
    (M := BimodCatB.regular A.mulOpposite) (F := ru) (G := vectToReverse k)
    (hF := hu) (hG := hv) (hGF := hv.comp k hu)
  exact (L.hom_composite c).symm.trans
    (((L.hom_eq_iff _ _).2 r).trans ((L.hom_eq_iff _ _).2 s)).symm

/-- The unit followed by the copoint of the opposite is a point up to a scalar. -/
theorem unitHom_fixed_left (P : TensCat.Product (TensDual.mop C) C E)
    {UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {u : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [u.Monoidal]
    (hu : IsCocontinuousLinear k u)
    {u' : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier}
    [u'.Monoidal]
    (hu' : IsCocontinuousLinear k u') :
    L.unitHom (TensDual.leftMopProduct P) (TensDual.coevaluation P) ≫
        (L.cofunctorHom u' hu' ≫ L.unitIso.inv) ▷ L.obj C ≫ (λ_ (L.obj C)).hom =
      (L.unitIso.hom ≫ (L.leftUnitComparison UV).inv ≫ L.unitIso.inv) ≫
        L.unitIso.hom ≫ L.functorHom u hu := by
  let PC := TensDual.leftMopProduct P
  obtain ⟨U, hU⟩ := exists_leftUnitProduct C
  obtain ⟨G, _, i, hG, _⟩ := exists_productFunctor U PC u' hu' (𝟭 C.carrier)
    (isCocontinuousLinear_id k)
  obtain ⟨e⟩ := nonempty_externalProduct_restrictRight (BimodCatB.ExternalProduct.regular PC) U
    hu' (isCocontinuousLinear_id k) hG i
  obtain ⟨j, _⟩ := exists_iso_sectR_of_isLeftUnitProduct u' PC.functor hU i
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular G hG (TensDual.coevaluation P)
  have h : L.hom (TensDual.coevaluation P) ≫ L.hom (restrictRight G hG (BimodCatB.regular E)) =
      L.hom (restrictLeft u hu (BimodCatB.regular C)) :=
    (L.hom_composite c).symm.trans ((L.hom_eq_iff _ _).2
      (nonempty_equivalence_coevaluation_sectR P hG j hu)).symm
  rw [L.unitHom_leftSection ((L.hom_restrictRight_id _ _).trans (L.hom_regular C)) e h]
  have hn : L.functorHom u hu ≫ (L.leftUnitComparison U).inv =
      (L.leftUnitComparison UV).inv ≫ L.functorHom u hu := by
    rw [Iso.comp_inv_eq, Category.assoc, ← L.leftUnitComparison_restrictLeft u hu UV U,
      Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg _ hn

/-- The counit after a point is the copoint of the opposite up to the inverse scalar. -/
theorem counitHom_fixed_left (P : TensCat.Product (TensDual.mop C) C E)
    {UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {u : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [u.Monoidal]
    (hu : IsCocontinuousLinear k u)
    {u' : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier}
    [u'.Monoidal]
    (hu' : IsCocontinuousLinear k u') :
    (λ_ (L.obj C.mulOpposite)).inv ≫ (L.unitIso.hom ≫ L.functorHom u hu) ▷ L.obj C.mulOpposite ≫
        L.counitHom (TensDual.leftMopProduct P) (TensDual.coevaluation P) (vectReversal k) =
      (L.cofunctorHom u' hu' ≫ L.unitIso.inv) ≫
        L.unitIso.hom ≫ (L.leftUnitComparison UV).hom ≫ L.unitIso.inv := by
  let PC := TensDual.leftMopProduct P
  let K := TensDual.coevaluation P
  obtain ⟨U, hU⟩ := exists_leftUnitProduct C.mulOpposite
  let w : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.mulOpposite.carrier := u
  let hw : w.Monoidal := ‹u.Monoidal›
  obtain ⟨G, _, i, hG, _⟩ := exists_productFunctor U (reverseProduct PC) w hu
    (𝟭 C.mulOpposite.carrier) (isCocontinuousLinear_id k)
  obtain ⟨e⟩ := nonempty_externalProduct_restrictLeft
    (BimodCatB.ExternalProduct.regular (reverseProduct PC)) U (F₁ := w) hu
    (isCocontinuousLinear_id k) hG i
  obtain ⟨j, _⟩ := exists_iso_sectR_of_isLeftUnitProduct w (reverseProduct PC).functor hU i
  obtain ⟨G', _, hG', j', _, hS⟩ := exists_sectR_reverse PC hG j
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular G' hG' K
  have h₁ : L.hom K ≫ L.hom (restrictRight G' hG' (BimodCatB.regular E)) =
      L.hom (restrictLeft u hu (BimodCatB.regular C)) ≫ L.hom (BimodCatB.regular C) := by
    rw [L.hom_regular, Category.comp_id]
    exact (L.hom_composite c).symm.trans ((L.hom_eq_iff _ _).2
      (nonempty_equivalence_coevaluation_sectR P hG' j' hu)).symm
  have h₂ := L.hom_reverse_comp h₁
  have hr : L.hom (reverse (BimodCatB.regular C)) = 𝟙 (L.obj C.mulOpposite) :=
    L.hom_regular C.mulOpposite
  rw [hr, Category.id_comp, hS] at h₂
  have h : L.hom (restrictLeft G hG (BimodCatB.regular E.mulOpposite)) ≫ L.hom (reverse K) ≫
      L.hom (vectReversal k) = L.hom (restrictRight u' hu' (BimodCatB.regular C.mulOpposite)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (L.hom_reverse_point_comp_vectReversal hu hu'))
  refine (L.counitHom_leftSection ((L.hom_restrictLeft_id _ _).trans (L.hom_regular _)) e
    h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (L.leftUnitComparison_restrictRight u' hu' UV U)).trans ?_)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The unit followed by a copoint is the point of the opposite up to a scalar. -/
theorem unitHom_fixed_right (P : TensCat.Product (TensDual.mop C) C E)
    {UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {u : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [u.Monoidal]
    (hu : IsCocontinuousLinear k u)
    {u' : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier}
    [u'.Monoidal]
    (hu' : IsCocontinuousLinear k u') :
    L.unitHom (TensDual.leftMopProduct P) (TensDual.coevaluation P) ≫
        L.obj C.mulOpposite ◁ (L.cofunctorHom u hu ≫ L.unitIso.inv) ≫
        (ρ_ (L.obj C.mulOpposite)).hom =
      (L.unitIso.hom ≫ (L.rightUnitComparison UV).inv ≫ L.unitIso.inv) ≫
        L.unitIso.hom ≫ L.functorHom u' hu' := by
  let PC := TensDual.leftMopProduct P
  obtain ⟨U, hU⟩ := exists_rightUnitProduct C.mulOpposite
  obtain ⟨G, _, i, hG, _⟩ := exists_productFunctor U PC (𝟭 C.mulOpposite.carrier)
    (isCocontinuousLinear_id k) u hu
  obtain ⟨e⟩ := nonempty_externalProduct_restrictRight (BimodCatB.ExternalProduct.regular PC) U
    (isCocontinuousLinear_id k) hu hG i
  obtain ⟨j, _⟩ := exists_iso_sectL_of_isRightUnitProduct PC.functor u hU i
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular G hG (TensDual.coevaluation P)
  have h : L.hom (TensDual.coevaluation P) ≫ L.hom (restrictRight G hG (BimodCatB.regular E)) =
      L.hom (restrictLeft u' hu' (BimodCatB.regular C.mulOpposite)) :=
    (L.hom_composite c).symm.trans ((L.hom_eq_iff _ _).2
      (nonempty_equivalence_coevaluation_sectL P hG j hu')).symm
  rw [L.unitHom_rightSection ((L.hom_restrictRight_id _ _).trans (L.hom_regular _)) e h]
  have hn : L.functorHom u' hu' ≫ (L.rightUnitComparison U).inv =
      (L.rightUnitComparison UV).inv ≫ L.functorHom u' hu' := by
    rw [Iso.comp_inv_eq, Category.assoc, ← L.rightUnitComparison_restrictLeft u' hu' UV U,
      Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg _ hn

/-- The counit after the point of the opposite is a copoint up to the inverse scalar. -/
theorem counitHom_fixed_right (P : TensCat.Product (TensDual.mop C) C E)
    {UV : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {u : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [u.Monoidal]
    (hu : IsCocontinuousLinear k u)
    {u' : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier}
    [u'.Monoidal]
    (hu' : IsCocontinuousLinear k u') :
    (ρ_ (L.obj C)).inv ≫ L.obj C ◁ (L.unitIso.hom ≫ L.functorHom u' hu') ≫
        L.counitHom (TensDual.leftMopProduct P) (TensDual.coevaluation P) (vectReversal k) =
      (L.cofunctorHom u hu ≫ L.unitIso.inv) ≫
        L.unitIso.hom ≫ (L.rightUnitComparison UV).hom ≫ L.unitIso.inv := by
  let PC := TensDual.leftMopProduct P
  let K := TensDual.coevaluation P
  obtain ⟨U, hU⟩ := exists_rightUnitProduct C.mulOpposite.mulOpposite
  obtain ⟨G, _, i, hG, _⟩ := exists_productFunctor U (reverseProduct PC)
    (𝟭 C.mulOpposite.mulOpposite.carrier) (isCocontinuousLinear_id k) u' hu'
  obtain ⟨e⟩ := nonempty_externalProduct_restrictLeft
    (BimodCatB.ExternalProduct.regular (reverseProduct PC)) U
    (isCocontinuousLinear_id k) (F₂ := u') hu' hG i
  obtain ⟨j, _⟩ := exists_iso_sectL_of_isRightUnitProduct (reverseProduct PC).functor u' hU i
  obtain ⟨G', _, hG', j', _, hS⟩ := exists_sectL_reverse PC hG j
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular G' hG' K
  have h₁ : L.hom K ≫ L.hom (restrictRight G' hG' (BimodCatB.regular E)) =
      L.hom (restrictLeft u' hu' (BimodCatB.regular C.mulOpposite)) ≫
        L.hom (BimodCatB.regular C.mulOpposite) := by
    rw [L.hom_regular, Category.comp_id]
    exact (L.hom_composite c).symm.trans ((L.hom_eq_iff _ _).2
      (nonempty_equivalence_coevaluation_sectL P hG' j' hu')).symm
  have h₂ := L.hom_reverse_comp h₁
  have hr : L.hom (reverse (BimodCatB.regular C.mulOpposite)) = 𝟙 (L.obj C) :=
    L.hom_regular C
  rw [hr] at h₂
  rw [hS] at h₂
  replace h₂ := h₂.trans (Category.id_comp _)
  let w : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.mulOpposite.carrier := u
  let hw : w.Monoidal := ‹u.Monoidal›
  have h : L.hom (restrictLeft G hG (BimodCatB.regular E.mulOpposite)) ≫ L.hom (reverse K) ≫
      L.hom (vectReversal k) =
        L.hom (restrictRight w hu (BimodCatB.regular C.mulOpposite.mulOpposite)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (L.hom_reverse_point_comp_vectReversal hu' (u' := w) hu))
  refine (L.counitHom_rightSection ((L.hom_restrictLeft_id _ _).trans (L.hom_regular _)) e
    h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (L.rightUnitComparison_restrictRight w hu UV U)).trans ?_)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Every tensor category admits a monoidal functor from vector spaces. -/
theorem _root_.BraidedDualizability.TensBridge.exists_monoidal_vectFunctor (A : TensCat k) :
    ∃ (u : (BrTensCat.vect k).toTensCat.carrier ⥤ A.carrier) (_ : u.Monoidal),
      IsCocontinuousLinear k u := by
  have h := A.isPrTensor
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A.carrier)
    (self := h.locallyPresentable)
  have : Limits.HasCoproducts.{u} A.carrier := fun J => inferInstance
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := h.preservesColimits_tensorRight
  let u := PrTensorLemmas.unitFunctor k A.carrier
  have hu : IsCocontinuousLinear k u := ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨u, PrTensorLemmas.unitFunctorMonoidal k A.carrier, hu⟩

/-- The zigzags of the chosen unit and counit fix a point and a copoint on each side. -/
theorem exists_fixed (C : TensCat k) :
    ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F) (A' : TensCat k) (F' : A'.carrier ⥤ C.mulOpposite.carrier)
      (_ : F'.Monoidal) (hF' : IsCocontinuousLinear k F'),
      L.functorHom F hF ≫ rightSnake (L.coev C) (L.ev C) = L.functorHom F hF ∧
        rightSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F hF = L.cofunctorHom F hF ∧
        L.functorHom F' hF' ≫ leftSnake (L.coev C) (L.ev C) = L.functorHom F' hF' ∧
        leftSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F' hF' = L.cofunctorHom F' hF' := by
  obtain ⟨u, _, hu⟩ := exists_monoidal_vectFunctor C
  obtain ⟨u', _, hu'⟩ := exists_monoidal_vectFunctor C.mulOpposite
  obtain ⟨U, -⟩ := exists_leftUnitProduct (BrTensCat.vect k).toTensCat
  obtain ⟨U', -⟩ := exists_rightUnitProduct (BrTensCat.vect k).toTensCat
  have g₁ := L.unitHom_fixed_left (pairProduct C) (UV := U) hu hu'
  have g₂ := L.unitHom_fixed_right (pairProduct C) (UV := U') hu hu'
  have e₁ := L.counitHom_fixed_left (pairProduct C) (UV := U) hu hu'
  have e₂ := L.counitHom_fixed_right (pairProduct C) (UV := U') hu hu'
  refine ⟨_, u, ‹_›, hu, _, u', ‹_›, hu', ?_, ?_, ?_, ?_⟩
  · rw [← cancel_epi L.unitIso.hom, ← Category.assoc]
    exact comp_rightSnake_eq e₁ g₁ (by simp)
  · rw [← cancel_mono L.unitIso.inv, Category.assoc]
    exact rightSnake_comp_eq e₂ g₂ (by simp)
  · rw [← cancel_epi L.unitIso.hom, ← Category.assoc]
    exact comp_leftSnake_eq e₂ g₂ (by simp)
  · rw [← cancel_mono L.unitIso.inv, Category.assoc]
    exact leftSnake_comp_eq e₁ g₁ (by simp)

end LabelData

end BraidedDualizability.TensBridge
