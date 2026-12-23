import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.KFlatModel
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# The derived inverse image and its adjunction with the derived direct image

For a morphism `f : X ⟶ Y` to a separated scheme with a finite affine cover, the inverse image of
the K-flat replacement is the left derived functor of the inverse image on derived categories of
quasi-coherent modules; it agrees with the inverse image on K-flat complexes and is left adjoint
to the derived direct image, without flatness of `f`.

## Main definitions and results

* `Scheme.Modules.derivedPullback`, `Scheme.Modules.isLeftDerivedFunctor_derivedPullback`;
* `Scheme.Modules.isIso_derivedPullbackCounit_app`;
* `Scheme.Modules.derivedPullbackPushforwardAdjunction` and its unit formula.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace CategoryTheory.Adjunction

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F) {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) [L₁.IsLocalization W₁]
  [L₂.IsLocalization W₂] {G' : D₁ ⥤ D₂} {F' : D₂ ⥤ D₁} (α : L₁ ⋙ G' ⟶ G ⋙ L₂)
  (β : F ⋙ L₁ ⟶ L₂ ⋙ F') [G'.IsLeftDerivedFunctor α W₁] [F'.IsRightDerivedFunctor β W₂]
  [(G' ⋙ F').IsLeftDerivedFunctor
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α F') W₁]
  [(F' ⋙ G').IsRightDerivedFunctor
    (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂]

/-- The unit of a derived adjunction lifts the unit. -/
lemma unit_app_of_eq_derived {A : G' ⊣ F'} (h : A = adj.derived W₁ W₂ α β) (X : C₁) :
    A.unit.app (L₁.obj X) ≫ F'.map (α.app X) = L₁.map (adj.unit.app X) ≫ β.app (G.obj X) := by
  subst h
  exact adj.derivedη_fac_app W₁ α β X

/-- The counit of a derived adjunction lifts the counit. -/
lemma counit_app_of_eq_derived {A : G' ⊣ F'} (h : A = adj.derived W₁ W₂ α β) (X : C₂) :
    G'.map (β.app X) ≫ A.counit.app (L₂.obj X) = α.app (F.obj X) ≫ L₂.map (adj.counit.app X) := by
  subst h
  exact adj.derivedε_fac_app W₂ α β X

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image of a K-flat complex of quasi-coherent modules is K-flat. -/
lemma qcKFlat_pullback {K : CochainComplex (qcProp Y).FullSubcategory ℤ} (hK : qcKFlat Y K) :
    qcKFlat X (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj K) :=
  isKFlatQuasicoherent_pullback f hK

/-- Inverse image preserves quasi-isomorphisms between K-flat complexes. -/
lemma quasiIso_qcPullback_map {K L : CochainComplex (qcProp Y).FullSubcategory ℤ} (φ : K ⟶ L)
    (hK : qcKFlat Y K) (hL : qcKFlat Y L) [QuasiIso φ] :
    QuasiIso (((qcPullback f).mapHomologicalComplex (.up ℤ)).map φ) :=
  have := (quasiIso_qc_iff φ).1 inferInstance
  (quasiIso_qc_iff _).2
    (quasiIso_pullback f hK hL (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).map φ) :)

variable [Y.IsSeparated] {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)

include hcov in
/-- The inverse image of the map to the Čech complex of sections is a quasi-isomorphism. -/
lemma quasiIso_qcPullback_toSectionsReplacement
    (K : CochainComplex (qcProp Y).FullSubcategory ℤ) :
    QuasiIso (((qcPullback f).mapHomologicalComplex (.up ℤ)).map
      ((toSectionsReplacement hV).app K)) :=
  (quasiIso_qc_iff _).2
    (quasiIso_pullback_toCechSections hV f hcov ((toQuasicoherentTerms Y).obj K) :)

section Derived

variable [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

include hcov in
omit [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory] in
/-- Inverse images of K-flat replacements invert quasi-isomorphisms. -/
lemma isInvertedBy_kFlatReplacement_pullback :
    (HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ)).IsInvertedBy
      (kFlatReplacement hV ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) :=
  fun _ _ φ hφ ↦
    have : QuasiIso φ := hφ
    have := quasiIso_map_kFlatReplacement hV hcov φ
    have := quasiIso_qcPullback_map f ((kFlatReplacement hV).map φ)
      (qcKFlat_kFlatReplacement hV _) (qcKFlat_kFlatReplacement hV _)
    (inferInstance : IsIso (DerivedCategory.Q.map
      (((qcPullback f).mapHomologicalComplex (.up ℤ)).map ((kFlatReplacement hV).map φ))))

/-- The derived inverse image: the functor induced by the inverse image of K-flat replacements. -/
def derivedPullback :
    DerivedCategory (qcProp Y).FullSubcategory ⥤ DerivedCategory (qcProp X).FullSubcategory :=
  Localization.lift _ (isInvertedBy_kFlatReplacement_pullback f hV hcov) DerivedCategory.Q

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ))
    (kFlatReplacement hV ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (derivedPullback f hV hcov) := by
  unfold derivedPullback
  infer_instance

include hcov in
omit [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory] in
/-- The inverse image inverts the maps to the Čech complexes of sections. -/
lemma isIso_qcPullback_toSectionsReplacement (K : CochainComplex (qcProp Y).FullSubcategory ℤ) :
    IsIso (((qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).map
      ((toSectionsReplacement hV).app K)) :=
  have := quasiIso_qcPullback_toSectionsReplacement f hV hcov K
  (inferInstance : IsIso (DerivedCategory.Q.map
    (((qcPullback f).mapHomologicalComplex (.up ℤ)).map ((toSectionsReplacement hV).app K))))

/-- The canonical map from the derived inverse image to the inverse image. -/
def derivedPullbackCounit : DerivedCategory.Q ⋙ derivedPullback f hV hcov ⟶
    (qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  have := isIso_qcPullback_toSectionsReplacement f hV hcov
  Functor.zigzagCounit (HomologicalComplex.quasiIso _ (.up ℤ)) (kFlatReplacementToSections hV)
    (toSectionsReplacement hV) _

/-- The canonical map is invertible on K-flat complexes. -/
lemma isIso_derivedPullbackCounit_app {K : CochainComplex (qcProp Y).FullSubcategory ℤ}
    (hK : qcKFlat Y K) : IsIso ((derivedPullbackCounit f hV hcov).app K) := by
  have := isIso_qcPullback_toSectionsReplacement f hV hcov
  have := quasiIso_kFlatReplacementToSections hV K
  have := quasiIso_qcPullback_map f ((kFlatReplacementToSections hV).app K)
    (qcKFlat_kFlatReplacement hV K) (qcKFlat_sectionsReplacement hV K hK)
  exact Functor.isIso_zigzagCounit_app (L := DerivedCategory.Q)
    (F := (qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (HomologicalComplex.quasiIso _ (.up ℤ)) (kFlatReplacementToSections hV)
    (toSectionsReplacement hV) (derivedPullback f hV hcov) K
    (inferInstance : IsIso (DerivedCategory.Q.map
      (((qcPullback f).mapHomologicalComplex (.up ℤ)).map
        ((kFlatReplacementToSections hV).app K))))

/-- **The derived inverse image** is the left derived functor of the inverse image. -/
theorem isLeftDerivedFunctor_derivedPullback :
    (derivedPullback f hV hcov).IsLeftDerivedFunctor (derivedPullbackCounit f hV hcov)
      (HomologicalComplex.quasiIso _ (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_zigzag _ (kFlatReplacementToSections hV)
    (toSectionsReplacement hV) (quasiIso_kFlatReplacementToSections hV)
    (quasiIso_toSectionsReplacement hV hcov) (isIso_qcPullback_toSectionsReplacement f hV hcov)
    fun K ↦ isIso_derivedPullbackCounit_app f hV hcov (qcKFlat_kFlatReplacement hV K)

/-- It remains a left derived functor after composition with any functor. -/
theorem isLeftDerivedFunctor_derivedPullback_comp {E : Type*} [Category* E]
    (G : DerivedCategory (qcProp X).FullSubcategory ⥤ E) :
    (derivedPullback f hV hcov ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedPullbackCounit f hV hcov) G)
      (HomologicalComplex.quasiIso _ (.up ℤ)) :=
  Functor.isLeftDerivedFunctor_whiskerRight_of_zigzag _ G (kFlatReplacementToSections hV)
    (toSectionsReplacement hV) (quasiIso_kFlatReplacementToSections hV)
    (quasiIso_toSectionsReplacement hV hcov) (isIso_qcPullback_toSectionsReplacement f hV hcov)
    fun K ↦ isIso_derivedPullbackCounit_app f hV hcov (qcKFlat_kFlatReplacement hV K)

variable [QuasiCompact f] [QuasiSeparated f] {ι : Type} [LinearOrder ι] [Fintype ι]
  (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))

/-- **Derived adjunction**: the derived inverse image is left adjoint to the derived direct image,
for every morphism. -/
def derivedPullbackPushforwardAdjunction (hUcov : ⨆ i, U i = ⊤) :
    derivedPullback f hV hcov ⊣ derivedPushforward f U hUf :=
  let W (Z : Scheme.{u}) := HomologicalComplex.quasiIso (qcProp Z).FullSubcategory (.up ℤ)
  let α := derivedPullbackCounit f hV hcov
  let β := derivedPushforwardUnit f U hUf
  have : (derivedPullback f hV hcov).IsLeftDerivedFunctor α (W Y) :=
    isLeftDerivedFunctor_derivedPullback f hV hcov
  have : (derivedPushforward f U hUf).IsRightDerivedFunctor β (W X) :=
    isRightDerivedFunctor_derivedPushforward f U hUf hUcov
  have := isLeftDerivedFunctor_derivedPullback_comp f hV hcov (derivedPushforward f U hUf)
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hUcov (derivedPullback f hV hcov)
  (qcPullbackPushforwardAdjunction f).mapComplexes.derived (W Y) (W X) α β

/-- The unit of the derived adjunction lifts the unit on complexes. -/
theorem derivedPullbackPushforwardAdjunction_unit_app (hUcov : ⨆ i, U i = ⊤)
    (K : CochainComplex (qcProp Y).FullSubcategory ℤ) :
    (derivedPullbackPushforwardAdjunction f hV hcov U hUf hUcov).unit.app
        (DerivedCategory.Q.obj K) ≫
      (derivedPushforward f U hUf).map ((derivedPullbackCounit f hV hcov).app K) =
      DerivedCategory.Q.map ((qcPullbackPushforwardAdjunction f).mapComplexes.unit.app K) ≫
        (derivedPushforwardUnit f U hUf).app
          (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj K) :=
  have := isLeftDerivedFunctor_derivedPullback f hV hcov
  have := isRightDerivedFunctor_derivedPushforward f U hUf hUcov
  have := isLeftDerivedFunctor_derivedPullback_comp f hV hcov (derivedPushforward f U hUf)
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hUcov (derivedPullback f hV hcov)
  Adjunction.unit_app_of_eq_derived (G := (qcPullback f).mapHomologicalComplex (.up ℤ))
    (F := (qcPushforward f).mapHomologicalComplex (.up ℤ))
    (qcPullbackPushforwardAdjunction f).mapComplexes (HomologicalComplex.quasiIso _ (.up ℤ))
    (HomologicalComplex.quasiIso _ (.up ℤ)) (derivedPullbackCounit f hV hcov)
    (derivedPushforwardUnit f U hUf) rfl K

/-- The counit of the derived adjunction lifts the counit on complexes. -/
theorem derivedPullbackPushforwardAdjunction_counit_app (hUcov : ⨆ i, U i = ⊤)
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    (derivedPullback f hV hcov).map ((derivedPushforwardUnit f U hUf).app K) ≫
      (derivedPullbackPushforwardAdjunction f hV hcov U hUf hUcov).counit.app
        (DerivedCategory.Q.obj K) =
      (derivedPullbackCounit f hV hcov).app
          (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app K) :=
  have := isLeftDerivedFunctor_derivedPullback f hV hcov
  have := isRightDerivedFunctor_derivedPushforward f U hUf hUcov
  have := isLeftDerivedFunctor_derivedPullback_comp f hV hcov (derivedPushforward f U hUf)
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hUcov (derivedPullback f hV hcov)
  Adjunction.counit_app_of_eq_derived (G := (qcPullback f).mapHomologicalComplex (.up ℤ))
    (F := (qcPushforward f).mapHomologicalComplex (.up ℤ))
    (qcPullbackPushforwardAdjunction f).mapComplexes (HomologicalComplex.quasiIso _ (.up ℤ))
    (HomologicalComplex.quasiIso _ (.up ℤ)) (derivedPullbackCounit f hV hcov)
    (derivedPushforwardUnit f U hUf) rfl K

end Derived

end AlgebraicGeometry.Scheme.Modules
