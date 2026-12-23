import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.Algebra.Homology.IteratedTotal
import Canon.Lemmas.Algebra.Homology.TotalisationDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Composites of derived totalisations

A transformation from the composite of two complex-valued functors to a third that is a
quasi-isomorphism after totalisation makes the composite of the derived totalisations the third,
compatibly with shifts.

## Main results

* `HomologicalComplex₂.derivedTotalisationCompIso`
* `HomologicalComplex₂.derivedTotalisationExactIso`: when the third functor is an exact functor
  placed in degree `0`, the derived totalisation is the functor it induces.
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂]
  {B : Type u₃} [Category.{v₃} B] [Abelian B]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} A₂] [HasDerivedCategory.{w₃} B]
  {Γ₁ : A ⥤ CochainComplex A₂ ℤ} [Γ₁.Additive] {Γ₂ : A₂ ⥤ CochainComplex B ℤ} [Γ₂.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ₂]
  {Δ : A ⥤ CochainComplex B ℤ} [Δ.Additive]
  (h₁ : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Γ₁ ⋙ DerivedCategory.Q))
  (h₂ : (HomologicalComplex.quasiIso A₂ (up ℤ)).IsInvertedBy (totalisation Γ₂ ⋙ DerivedCategory.Q))
  (h₃ : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Δ ⋙ DerivedCategory.Q))

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B] [HasDerivedCategory.{w₁} A]
  [HasDerivedCategory.{w₂} A₂] in
/-- A functor of complexes inverted on derived categories maps quasi-isomorphisms to such. -/
lemma mapsQuasiIsos_of_isInvertedBy (F : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (F ⋙ DerivedCategory.Q)) :
    CochainComplex.MapsQuasiIsos F :=
  ⟨fun f hf => (DerivedCategory.isIso_Q_map_iff_quasiIso _ (F.map f)).1
    (h f ((HomologicalComplex.mem_quasiIso_iff _).2 hf))⟩

/-- **A composite of derived totalisations is the derived totalisation of a functor related by a
quasi-isomorphism.** -/
def derivedTotalisationCompIso (θ : Γ₁ ⋙ totalisation Γ₂ ⟶ Δ)
    (hθ : ∀ K, QuasiIso ((totalisationMap θ).app K)) :
    derivedTotalisation Γ₁ h₁ ⋙ derivedTotalisation Γ₂ h₂ ≅ derivedTotalisation Δ h₃ :=
  have := mapsQuasiIsos_of_isInvertedBy _ h₁
  have := mapsQuasiIsos_of_isInvertedBy _ h₂
  have := mapsQuasiIsos_of_isInvertedBy _ h₃
  have : CochainComplex.MapsQuasiIsos (totalisation (Γ₁ ⋙ totalisation Γ₂)) := ⟨fun f hf => by
    have := CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalisation Γ₁ ⋙ totalisation Γ₂) f
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      ((totalisationTotalisationIso Γ₁ Γ₂).app _) ((totalisationTotalisationIso Γ₁ Γ₂).app _)
      ((totalisationTotalisationIso Γ₁ Γ₂).hom.naturality f).symm)).1 this⟩
  (CochainComplex.descendComp (totalisation Γ₁) (totalisation Γ₂)).symm ≪≫
    CochainComplex.descendNatIso (totalisationTotalisationIso Γ₁ Γ₂) ≪≫
    CochainComplex.descendIsoOfQuasiIso (totalisationMap θ) hθ

instance (θ : Γ₁ ⋙ totalisation Γ₂ ⟶ Δ) (hθ : ∀ K, QuasiIso ((totalisationMap θ).app K)) :
    NatTrans.CommShift (derivedTotalisationCompIso h₁ h₂ h₃ θ hθ).hom ℤ := by
  have := mapsQuasiIsos_of_isInvertedBy _ h₁
  have := mapsQuasiIsos_of_isInvertedBy _ h₂
  have := mapsQuasiIsos_of_isInvertedBy _ h₃
  have : CochainComplex.MapsQuasiIsos (totalisation (Γ₁ ⋙ totalisation Γ₂)) := ⟨fun f hf => by
    have := CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalisation Γ₁ ⋙ totalisation Γ₂) f
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      ((totalisationTotalisationIso Γ₁ Γ₂).app _) ((totalisationTotalisationIso Γ₁ Γ₂).app _)
      ((totalisationTotalisationIso Γ₁ Γ₂).hom.naturality f).symm)).1 this⟩
  exact inferInstanceAs (NatTrans.CommShift
    ((CochainComplex.descendComp (totalisation Γ₁) (totalisation Γ₂)).inv ≫
      (CochainComplex.descendNatIso (totalisationTotalisationIso Γ₁ Γ₂)).hom ≫
        (CochainComplex.descendIsoOfQuasiIso (totalisationMap θ) hθ).hom) ℤ)

section Exact

variable (G : A ⥤ B) [G.Additive] {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive]

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [HasDerivedCategory.{w₃} B]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B] in
set_option backward.isDefEq.respectTransparency false in
lemma ι_totalOfRowIso_hom_f (L : CochainComplex B ℤ)
    [((ofRow B).obj L).HasTotal (ComplexShape.up ℤ)] (i : ℤ) :
    ((ofRow B).obj L).ιTotal (ComplexShape.up ℤ) i 0 i (show i + 0 = i from add_zero i) ≫
        (totalOfRowIsoX L i).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X i)).hom := by
  refine (HomologicalComplex₂.ι_totalDesc ((ofRow B).obj L) (c₁₂ := up ℤ)
    (fun p q h => ofRowDesc L p q i h) i 0 _).trans ?_
  rw [ofRowDesc_zero]
  exact Category.comp_id _

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B] in
set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.CommShift (totalisationSingleIso G).hom ℤ where
  shift_comm x := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun n => total.hom_ext _ fun p q h => ?_
    change p + q = n at h
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n := by omega
      rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.commShiftIso_comp_hom_app]
      change ((ofRow B).obj ((G.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).ιTotal (up ℤ) p 0 p h ≫
          ((total.map ((((G ⋙ HomologicalComplex.single B (up ℤ) 0).mapHomologicalComplex
            (up ℤ)).commShiftIso x).hom.app K) (up ℤ)).f p ≫
              (totalShift₁Iso ((ofRow B).obj ((G.mapHomologicalComplex (up ℤ)).obj K)) x).hom.f p) ≫
            (totalOfRowIso ((G.mapHomologicalComplex (up ℤ)).obj K)).hom.f (p + x) =
        ((ofRow B).obj ((G.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).ιTotal (up ℤ) p 0 p h ≫
          (totalOfRowIso ((G.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).hom.f p ≫
            𝟙 (G.obj (K.X (p + x)))
      refine ((Category.assoc _ _ _).symm.trans ((eq_whisker ((Category.assoc _ _ _).symm.trans
        ((eq_whisker (ιTotal_map _ _ _ (up ℤ) p 0 p h) _).trans ((Category.assoc _ _ _).trans
          ((Category.id_comp _).trans ((ι_totalShift₁Iso_hom_f
            ((ofRow B).obj ((G.mapHomologicalComplex (up ℤ)).obj K)) x p 0 p h _ rfl _ rfl).trans
            ((Category.id_comp _).trans (Category.comp_id _))))))) _).trans
              (ι_totalOfRowIso_hom_f ((G.mapHomologicalComplex (up ℤ)).obj K) (p + x)))).trans ?_
      exact ((whisker_eq _ (Category.comp_id _)).trans
        (ι_totalOfRowIso_hom_f ((G.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧)) p)).symm
    · exact (isZero_ofRow_X_X ((G.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧)) p q hq).eq_of_src _ _

/-- **A derived totalisation of a functor quasi-isomorphic to an exact functor in degree `0` is
that functor.** -/
def derivedTotalisationExactIso [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))
    (η : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0)
    (hη : ∀ K, QuasiIso ((totalisationMap η).app K)) :
    derivedTotalisation Φ h ≅ G.mapDerivedCategory :=
  have := mapsQuasiIsos_of_isInvertedBy _ h
  let τ : totalisation Φ ⟶ G.mapHomologicalComplex (up ℤ) :=
    totalisationMap η ≫ (totalisationSingleIso G).hom
  have hτ : ∀ K, QuasiIso (τ.app K) := fun K => by
    have := hη K
    exact inferInstanceAs (QuasiIso ((totalisationMap η).app K ≫
      (totalisationSingleIso G).hom.app K))
  CochainComplex.descendIsoOfQuasiIso τ hτ ≪≫
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
      (G.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
      (G.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

end Exact

end HomologicalComplex₂
