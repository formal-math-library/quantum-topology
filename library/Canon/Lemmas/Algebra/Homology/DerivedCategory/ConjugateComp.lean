import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedComp
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Compositions of derived functors are conjugate

Let `G₁`, `G₂` and `G` be exact functors with right adjoints `F₁`, `F₂` and `F`. Let an isomorphism
`G₁ ⋙ G₂ ≅ G` be conjugate to an isomorphism `F₂ ⋙ F₁ ≅ F`. We show that the isomorphism that the
first one induces on bounded below derived categories is conjugate to the one of right derived
functors that the second one induces.

## Main results

* `StatementNotions.WebsterWilliamson.derivedPlusCompIso_app_Qh`: compositions of exact functors on
  the class of a complex.
* `StatementNotions.WebsterWilliamson.conjugateIsoEquiv_derivedPlusCompIso`
-/

open CategoryTheory Limits DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

/-- Let transformations `c : g₁ ⋙ g₂ ⟶ g` and `e : f₂ ⋙ f₁ ⟶ f` be compatible with transformations
`f₁ ⋙ g₁ ⟶ 𝟭 _`, `f₂ ⋙ g₂ ⟶ 𝟭 _` and `f ⋙ g ⟶ 𝟭 _`. Then so are their extensions. -/
theorem ComparisonTheorems.GeometricCanonicalBasis.IsCompExtension.counit {C₁ C₂ C₃ D₁ D₂ D₃ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃] [Category* D₁] [Category* D₂] [Category* D₃]
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {g₁ : C₁ ⥤ C₂} {f₁ : C₂ ⥤ C₁} {g₂ : C₂ ⥤ C₃}
    {f₂ : C₃ ⥤ C₂} {g : C₁ ⥤ C₃} {f : C₃ ⥤ C₁} {G₁ : D₁ ⥤ D₂} {F₁ : D₂ ⥤ D₁} {G₂ : D₂ ⥤ D₃}
    {F₂ : D₃ ⥤ D₂} {G : D₁ ⥤ D₃} {F : D₃ ⥤ D₁} {ε₁ : f₁ ⋙ g₁ ⟶ 𝟭 C₂} {ε₂ : f₂ ⋙ g₂ ⟶ 𝟭 C₃}
    {ε : f ⋙ g ⟶ 𝟭 C₃} {ε₁' : F₁ ⋙ G₁ ⟶ 𝟭 D₂} {ε₂' : F₂ ⋙ G₂ ⟶ 𝟭 D₃} {ε' : F ⋙ G ⟶ 𝟭 D₃}
    {φ₁ : L₁ ⋙ G₁ ⟶ g₁ ⋙ L₂} {φ₂ : L₂ ⋙ G₂ ⟶ g₂ ⋙ L₃} {φ : L₁ ⋙ G ⟶ g ⋙ L₃}
    {u₁ : f₁ ⋙ L₁ ⟶ L₂ ⋙ F₁} {u₂ : f₂ ⋙ L₂ ⟶ L₃ ⋙ F₂} {u : f ⋙ L₁ ⟶ L₃ ⋙ F}
    (h₁ : ∀ K, G₁.map (u₁.app K) ≫ ε₁'.app (L₂.obj K) = φ₁.app (f₁.obj K) ≫ L₂.map (ε₁.app K))
    (h₂ : ∀ K, G₂.map (u₂.app K) ≫ ε₂'.app (L₃.obj K) = φ₂.app (f₂.obj K) ≫ L₃.map (ε₂.app K))
    (h₃ : ∀ K, G.map (u.app K) ≫ ε'.app (L₃.obj K) = φ.app (f.obj K) ≫ L₃.map (ε.app K))
    {c : g₁ ⋙ g₂ ⟶ g} {e : f₂ ⋙ f₁ ⟶ f} {c' : G₁ ⋙ G₂ ⟶ G} {e' : F₂ ⋙ F₁ ⟶ F}
    (hc : ∀ K, c'.app (L₁.obj K) ≫ φ.app K =
      G₂.map (φ₁.app K) ≫ φ₂.app (g₁.obj K) ≫ L₃.map (c.app K))
    (he : IsCompExtension u₂ u₁ u e e')
    (h : ∀ K, g₂.map (ε₁.app (f₂.obj K)) ≫ ε₂.app K =
      c.app (f₁.obj (f₂.obj K)) ≫ g.map (e.app K) ≫ ε.app K)
    (hL : ∀ X, ∃ K, Nonempty (L₃.obj K ≅ X) ∧
      Epi (G₂.map (G₁.map (u₁.app (f₂.obj K) ≫ F₁.map (u₂.app K))))) (X : D₃) :
    G₂.map (ε₁'.app (F₂.obj X)) ≫ ε₂'.app X =
      c'.app (F₁.obj (F₂.obj X)) ≫ G.map (e'.app X) ≫ ε'.app X := by
  obtain ⟨K, ⟨i⟩, hK⟩ := hL X
  have key : G₂.map (ε₁'.app (F₂.obj (L₃.obj K))) ≫ ε₂'.app (L₃.obj K) =
      c'.app (F₁.obj (F₂.obj (L₃.obj K))) ≫ G.map (e'.app (L₃.obj K)) ≫ ε'.app (L₃.obj K) := by
    rw [← cancel_epi (G₂.map (G₁.map (u₁.app (f₂.obj K) ≫ F₁.map (u₂.app K))))]
    have n₁ := congrArg G₂.map (ε₁'.naturality (u₂.app K))
    have n₂ := φ₂.naturality (ε₁.app (f₂.obj K))
    have n₃ := φ.naturality (e.app K)
    have n₄ := c'.naturality (u₁.app (f₂.obj K) ≫ F₁.map (u₂.app K))
    have n₅ := congrArg G.map (he K)
    have n₆ := congrArg L₃.map (h K)
    have n₇ := congrArg G₂.map (h₁ (f₂.obj K))
    have n₈ := h₂ K
    have n₉ := h₃ K
    have n₀ := hc (f₁.obj (f₂.obj K))
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      Functor.map_comp, Category.assoc] at *
    rw [reassoc_of% n₁, reassoc_of% n₇, n₈, reassoc_of% n₂, n₆, ← reassoc_of% n₀,
      ← reassoc_of% n₃, ← n₉, ← reassoc_of% n₅, ← reassoc_of% n₄]
  have n₁ := congrArg G₂.map (ε₁'.naturality (F₂.map i.hom))
  have n₂ := ε₂'.naturality i.hom
  have n₃ := c'.naturality (F₁.map (F₂.map i.hom))
  have n₄ := congrArg G.map (e'.naturality i.hom)
  have n₅ := ε'.naturality i.hom
  rw [← cancel_epi (G₂.map (G₁.map (F₁.map (F₂.map i.hom))))]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.map_comp] at *
  rw [reassoc_of% n₁, n₂, reassoc_of% key, reassoc_of% n₃, reassoc_of% n₄, n₅]

/-- The counit of the derived adjunction is `Adjunction.derivedPlusCounit`. -/
theorem CategoryTheory.Adjunction.derivedPlus_counit_app {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives B]
    {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : G ⊣ F) (X : DerivedCategory.Plus B) :
    adj.derivedPlus.counit.app X = adj.derivedPlusCounit.app X :=
  (congrArg (· ≫ adj.derivedPlusCounit.app X) (G.mapDerivedPlus.map_id _)).trans
    (Category.id_comp _)

namespace StatementNotions.WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] {G₁ : A ⥤ B}
  {G₂ : B ⥤ C} {G : A ⥤ C} [G₁.Additive] [G₂.Additive] [G.Additive] [PreservesFiniteLimits G₁]
  [PreservesFiniteColimits G₁] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] {c : G₁ ⋙ G₂ ≅ G}

variable (c) in
/-- The composition of derived functors on the class of a complex. -/
theorem derivedPlusCompIso_app_Qh (K : HomotopyCategory.Plus A) :
    (derivedPlusCompIso c).hom.app (Plus.Qh.obj K) ≫ G.mapDerivedPlusFactors.hom.app K =
      G₂.mapDerivedPlus.map (G₁.mapDerivedPlusFactors.hom.app K) ≫
        G₂.mapDerivedPlusFactors.hom.app (G₁.mapHomotopyCategoryPlus.obj K) ≫
          Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c).hom.app K) := by
  have : PreservesFiniteLimits (G₁ ⋙ G₂) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (G₁ ⋙ G₂) := comp_preservesFiniteColimits _ _
  have h : (WebsterWilliamson.homotopyMap c.hom).app K =
      (Functor.mapHomotopyCategoryPlusCompIso c).hom.app K :=
    ObjectProperty.hom_ext _ (congrArg (HomotopyCategory.quotient C (.up ℤ)).map
      (HomologicalComplex.hom_ext _ _ fun _ ↦ rfl))
  have key {X Y Z W T U : DerivedCategory.Plus C} {a : X ⟶ Y} {b : Y ⟶ Z} {φ : Z ⟶ W} {ψ : Y ⟶ T}
      {q : T ⟶ W} {g : X ⟶ U} {g' : U ⟶ T} (h₁ : a ≫ ψ = g ≫ g') (h₂ : b ≫ φ = ψ ≫ q) :
      (a ≫ b) ≫ φ = g ≫ g' ≫ q := by
    rw [Category.assoc, h₂, reassoc_of% h₁]
  exact key (mapDerivedPlusComp_app_Qh G₁ G₂ K)
    ((WebsterWilliamson.mapDerivedPlus_app_Qh c.hom K).trans (congrArg (_ ≫ Plus.Qh.map ·) h))

variable [EnoughInjectives B] [EnoughInjectives C] {F₁ : B ⥤ A} {F₂ : C ⥤ B} {F : C ⥤ A}
  [F₁.Additive] [F₂.Additive] [F.Additive] [F₂.PreservesInjectiveObjects] {adj₁ : G₁ ⊣ F₁}
  {adj₂ : G₂ ⊣ F₂} {adj : G ⊣ F} {e : F₂ ⋙ F₁ ≅ F}

/-- If a composition of exact functors is conjugate to a composition of their right adjoints, then
so are the compositions of the derived functors. -/
theorem conjugateIsoEquiv_derivedPlusCompIso
    (h : conjugateIsoEquiv (adj₁.comp adj₂) adj c.symm = e) :
    conjugateIsoEquiv (adj₁.derivedPlus.comp adj₂.derivedPlus) adj.derivedPlus
      (derivedPlusCompIso c).symm = rightDerivedFunctorPlusComp e := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ (adj.derivedPlus.homEquiv _ _).symm.injective ?_))
  rw [conjugateIsoEquiv_apply_hom, Iso.symm_hom, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, conjugateEquiv_counit,
    ← cancel_epi ((derivedPlusCompIso c).hom.app _), Iso.hom_inv_id_app_assoc,
    Adjunction.comp_counit_app, Adjunction.derivedPlus_counit_app,
    Adjunction.derivedPlus_counit_app, Adjunction.derivedPlus_counit_app]
  refine IsCompExtension.counit
    (map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj₁)
    (map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj₂)
    (map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj)
    (derivedPlusCompIso_app_Qh c) (isCompExtension_rightDerivedFunctorPlusComp e)
    (fun K ↦ ?_) (fun X ↦ ?_) X
  · have h₁ (M : C) : G₂.map (adj₁.counit.app (F₂.obj M)) ≫ adj₂.counit.app M =
        c.hom.app _ ≫ G.map (e.hom.app M) ≫ adj.counit.app M := by
      rw [← h, conjugateIsoEquiv_apply_hom, Iso.symm_hom, conjugateEquiv_counit,
        Iso.hom_inv_id_app_assoc, Adjunction.comp_counit_app]
    have h₂ : (G₂.mapHomologicalComplex (.up ℤ)).map (adj₁.mapComplexes.counit.app
          ((F₂.mapHomologicalComplex (.up ℤ)).obj K.obj.as)) ≫
            adj₂.mapComplexes.counit.app K.obj.as =
        (Functor.mapHomologicalComplexCompIso c (.up ℤ)).hom.app ((F₁.mapHomologicalComplex _).obj
            ((F₂.mapHomologicalComplex _).obj K.obj.as)) ≫
          (G.mapHomologicalComplex _).map
            ((Functor.mapHomologicalComplexCompIso e _).hom.app K.obj.as) ≫
              adj.mapComplexes.counit.app K.obj.as :=
      HomologicalComplex.hom_ext _ _ fun n ↦ h₁ (K.obj.as.X n)
    exact ObjectProperty.hom_ext _ (((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient C (.up ℤ)).map h₂).trans
        (((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _)))))
  · let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj ((injectiveQh C).objPreimage X)
    refine ⟨K, ⟨(injectiveQh C).objObjPreimageIso X⟩, ?_⟩
    have (n : ℤ) : Injective ((F₂.mapHomotopyCategoryPlus.obj K).obj.as.X n) :=
      F₂.injective_obj (K.obj.as.X n)
    have : IsIso (F₁.rightDerivedFunctorPlusUnit.app (F₂.mapHomotopyCategoryPlus.obj K)) :=
      inferInstance
    have : IsIso (F₂.rightDerivedFunctorPlusUnit.app K) := inferInstance
    infer_instance

end StatementNotions.WebsterWilliamson
