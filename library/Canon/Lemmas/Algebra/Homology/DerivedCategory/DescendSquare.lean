import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.CategoryTheory.Triangulated.EquivalenceFromSquare
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Equivalences of derived categories from squares of functors of complexes

Let `l₀ ⊣ r₀` and `l₁ ⊣ r₁` be adjunctions between exact functors of abelian categories, `M` and
`T` functors of complexes and `e : r₀ ⋙ M ⟶ T ⋙ r₁` a natural map. If `M` induces an equivalence
of derived categories, `e` and its mate are quasi-isomorphisms at the complexes `l₀ K` and the
images of `l₀` and `l₁` generate, then `T` induces an equivalence of derived categories.

## Main results

* `CochainComplex.isEquivalence_descend_of_square`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits DerivedCategory

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} C']
  [HasDerivedCategory.{w₄} D']
  {l₀ : C ⥤ D} {r₀ : D ⥤ C} [l₀.Additive] [PreservesFiniteLimits l₀] [PreservesFiniteColimits l₀]
  [r₀.Additive] [PreservesFiniteLimits r₀] [PreservesFiniteColimits r₀]
  {l₁ : C' ⥤ D'} {r₁ : D' ⥤ C'} [l₁.Additive] [PreservesFiniteLimits l₁]
  [PreservesFiniteColimits l₁] [r₁.Additive] [PreservesFiniteLimits r₁] [PreservesFiniteColimits r₁]
  (adj₀ : l₀ ⊣ r₀) (adj₁ : l₁ ⊣ r₁)
  {M : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} [MapsQuasiIsos M]
  {T : CochainComplex D ℤ ⥤ CochainComplex D' ℤ} [MapsQuasiIsos T]
  (e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
    T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ))

/-- The derived functor of a composite with an exact functor. -/
@[implicit_reducible]
private def leftLifting : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    ((r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M) ⋙ DerivedCategory.Q)
    (r₀.mapDerivedCategory ⋙ descend M) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight r₀.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (descendFactors M) ≪≫ (Functor.associator _ _ _).symm⟩

/-- The derived functor of a composite followed by an exact functor. -/
@[implicit_reducible]
private def rightLifting : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    ((T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
    (descend T ⋙ r₁.mapDerivedCategory) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (descendFactors T) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ r₁.mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm⟩

/-- The transformation of derived functors induced by the square. -/
def descendSquare : r₀.mapDerivedCategory ⋙ descend M ⟶ descend T ⋙ r₁.mapDerivedCategory :=
  letI := leftLifting (r₀ := r₀) (M := M)
  letI := rightLifting (r₁ := r₁) (T := T)
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    ((r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M) ⋙ DerivedCategory.Q)
    ((T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight e _)

/-- The induced transformation on the class of a complex. -/
theorem descendSquare_app (K : CochainComplex D ℤ) :
    (descendSquare e).app (Q.obj K) =
      ((descend M).map (r₀.mapDerivedCategoryFactors.hom.app K) ≫
        (descendFactors M).hom.app _) ≫ Q.map (e.app K) ≫
          r₁.mapDerivedCategoryFactors.inv.app (T.obj K) ≫
            r₁.mapDerivedCategory.map ((descendFactors T).inv.app K) := by
  simp [descendSquare, Localization.liftNatTrans_app, Localization.Lifting.iso, leftLifting,
    rightLifting]

omit [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] in
/-- The adjunct of a map of complexes on derived categories. -/
private theorem homEquiv_symm_Q_map {A : CochainComplex C' ℤ} {B : CochainComplex D' ℤ}
    (g : A ⟶ (r₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) :
    (adj₁.mapDerived.homEquiv _ _).symm (Q.map g ≫ r₁.mapDerivedCategoryFactors.inv.app B) =
      l₁.mapDerivedCategoryFactors.hom.app A ≫
        Q.map ((adj₁.mapComplexes.homEquiv _ _).symm g) := by
  let : CatCommSq (l₁.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q l₁.mapDerivedCategory :=
    ⟨l₁.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (r₁.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q r₁.mapDerivedCategory :=
    ⟨r₁.mapDerivedCategoryFactors.symm⟩
  have h : adj₁.mapDerived.counit.app (Q.obj B) =
      l₁.mapDerivedCategory.map (r₁.mapDerivedCategoryFactors.hom.app B) ≫
        l₁.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (adj₁.mapComplexes.counit.app B) :=
    Adjunction.localization_counit_app adj₁.mapComplexes Q _ Q _ _ _ B
  have hn := l₁.mapDerivedCategoryFactors.hom.naturality g
  simp only [Functor.comp_map] at hn
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h, Functor.map_comp, Category.assoc,
    ← Functor.map_comp_assoc _ (r₁.mapDerivedCategoryFactors.inv.app B), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Q.map_comp, reassoc_of% hn]

/-- The mate of the induced transformation is induced by the mate. -/
theorem squareMate_descendSquare (K : CochainComplex C ℤ) :
    adj₀.mapDerived.squareMate adj₁.mapDerived (descendSquare e) (Q.obj K) =
      (l₁.mapDerivedCategory.map ((descendFactors M).hom.app K) ≫
        l₁.mapDerivedCategoryFactors.hom.app (M.obj K)) ≫
        Q.map ((adj₁.mapComplexes.homEquiv _ _).symm
          (M.map (adj₀.mapComplexes.unit.app K) ≫ e.app _)) ≫
          (descendFactors T).inv.app _ ≫
            (descend T).map (l₀.mapDerivedCategoryFactors.inv.app K) := by
  let : CatCommSq (l₀.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q l₀.mapDerivedCategory :=
    ⟨l₀.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (r₀.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q r₀.mapDerivedCategory :=
    ⟨r₀.mapDerivedCategoryFactors.symm⟩
  have h : adj₀.mapDerived.unit.app (Q.obj K) = Q.map (adj₀.mapComplexes.unit.app K) ≫
      r₀.mapDerivedCategoryFactors.inv.app _ ≫
        r₀.mapDerivedCategory.map (l₀.mapDerivedCategoryFactors.inv.app K) :=
    Adjunction.localization_unit_app adj₀.mapComplexes Q _ Q _ _ _ K
  have hτ := (descendSquare e).naturality (l₀.mapDerivedCategoryFactors.inv.app K)
  have hM := (descendFactors M).hom.naturality (adj₀.mapComplexes.unit.app K)
  simp only [Functor.comp_map] at hτ hM
  let L₀ := l₀.mapHomologicalComplex (ComplexShape.up ℤ)
  let g := M.map (adj₀.mapComplexes.unit.app K) ≫ e.app (L₀.obj K)
  have key : (descend M).map (adj₀.mapDerived.unit.app (Q.obj K)) ≫
      (descendSquare e).app (l₀.mapDerivedCategory.obj (Q.obj K)) =
      (descendFactors M).hom.app K ≫
        (Q.map g ≫ r₁.mapDerivedCategoryFactors.inv.app (T.obj (L₀.obj K))) ≫
          r₁.mapDerivedCategory.map ((descendFactors T).inv.app (L₀.obj K) ≫
            (descend T).map (l₀.mapDerivedCategoryFactors.inv.app K)) := by
    rw [h]
    simp only [Functor.comp_obj, Functor.id_obj, Functor.map_comp, Category.assoc] at hτ hM ⊢
    rw [hτ, descendSquare_app]
    simp only [Category.assoc, g, L₀, Functor.map_comp]
    rw [← Functor.map_comp_assoc (descend M) (r₀.mapDerivedCategoryFactors.inv.app _),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [reassoc_of% hM]
  rw [Adjunction.squareMate, key]
  erw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_Q_map]
  simp only [Category.assoc]
  rfl

include adj₀ adj₁ in
/-- **A square of functors of complexes makes the derived functor an equivalence.** -/
theorem isEquivalence_descend_of_square [T.CommShift ℤ] [MapsConeTriangles T]
    [(descend M).IsEquivalence]
    (hmate : ∀ K, QuasiIso ((adj₁.mapComplexes.homEquiv _ _).symm
      (M.map (adj₀.mapComplexes.unit.app K) ≫ e.app _)))
    (he : ∀ K, QuasiIso (e.app ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    (hl₀ : ObjectProperty.TriangulatedGenerates l₀.mapDerivedCategory.essImage)
    (hl₁ : ObjectProperty.TriangulatedGenerates l₁.mapDerivedCategory.essImage) :
    (descend T).IsEquivalence := by
  refine Functor.isEquivalence_of_square adj₀.mapDerived adj₁.mapDerived (descendSquare e)
    (fun X => ?_) (fun X => ?_) hl₀ hl₁
  · let K := DerivedCategory.Q.objPreimage X
    let τ : l₁.mapDerivedCategory.obj ((descend M).obj (Q.obj K)) ⟶ _ :=
      adj₀.mapDerived.squareMate adj₁.mapDerived (descendSquare e) (Q.obj K)
    have : IsIso τ := by
      have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (hmate K)
      dsimp only [τ]
      rw [squareMate_descendSquare]
      exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)
    let i : Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
    have h := adj₀.mapDerived.squareMate_naturality adj₁.mapDerived (descendSquare e) i.hom
    exact IsIso.of_isIso_fac_left (h := τ ≫ (descend T).map (l₀.mapDerivedCategory.map i.hom)) h
  · let K := DerivedCategory.Q.objPreimage X
    let i : Q.obj ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
        l₀.mapDerivedCategory.obj X :=
      (l₀.mapDerivedCategoryFactors.app K).symm ≪≫
        l₀.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso X)
    refine (NatTrans.isIso_app_iff_of_iso (descendSquare e) i).1 ?_
    have := he K
    rw [descendSquare_app]
    infer_instance

end CochainComplex
