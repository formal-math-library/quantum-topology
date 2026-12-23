/-
Alternating Čech complexes exchanged with totalisations.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Totalised
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.HomologyClass
import Canon.Lemmas.Algebra.Homology.TotalisationDerivedComposite
import Canon.Lemmas.Algebra.Homology.TotalisationQuasiIso

/-!
# Alternating Čech complexes exchanged with totalisations

A totalisation followed by the alternating Čech complex of diagrams with exact values preserving
coproducts is a totalisation.  So if `P` resolves every object functorially, a transformation that
is a quasi-isomorphism after totalisation, between the Čech complex of `P` followed by the
totalisation of `Γ` and `Γ'` followed by the Čech complex, exchanges the functors induced on
derived categories.

## Main results

* `CategoryTheory.AlternatingCech.totalisationCompTotalOnIso`
* `CategoryTheory.AlternatingCech.exchangeMap`: such a transformation, from a natural map on
  the values.
* `CategoryTheory.AlternatingCech.exchangeIso`: the exchange on derived categories.
-/

universe w₁ w₂ w₃ w₄ v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace CategoryTheory.AlternatingCech

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {ι : Type} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type u₁} [Category.{v₁} E] [Abelian E] {A : Type u₂} [Category.{v₂} A] [Abelian A]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A]
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

section Totalised

variable (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive]
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)]

omit [∀ J : Type, HasColimitsOfShape (Discrete J) A]
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
instance : (totalOn Φ hU).PreservesMonomorphisms where
  preserves f _ := (shortExact_map_totalOn Φ hU (S := ShortComplex.mk f
    (cokernel.π f) (cokernel.condition f))
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }).mono_f

variable {B : Type u₃} [Category.{v₃} B] [Abelian B] (Γ : B ⥤ CochainComplex E ℤ) [Γ.Additive]

/-- A totalisation followed by an alternating Čech complex is a totalisation. -/
def totalisationCompTotalOnIso :
    totalisation Γ ⋙ totalOn Φ hU ≅ totalisation (Γ ⋙ totalOn Φ hU) :=
  Functor.isoWhiskerLeft _ (totalisationSingleTotalOnIso Φ hU).symm ≪≫
    totalisationTotalisationIso Γ (HomologicalComplex.single _ (up ℤ) 0 ⋙ totalOn Φ hU) ≪≫
    totalisationIso (Functor.isoWhiskerLeft Γ (totalisationSingleTotalOnIso Φ hU))

/-- A totalisation that keeps quasi-isomorphisms keeps them after an alternating Čech complex. -/
theorem mapsQuasiIsos_totalisation_comp_totalOn [CochainComplex.MapsQuasiIsos (totalisation Γ)] :
    CochainComplex.MapsQuasiIsos (totalisation (Γ ⋙ totalOn Φ hU)) :=
  ⟨fun f _ => (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((totalisationCompTotalOnIso hU Φ Γ).app _) ((totalisationCompTotalOnIso hU Φ Γ).app _)
    ((totalisationCompTotalOnIso hU Φ Γ).hom.naturality f).symm)).1
      (CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalisation Γ ⋙ totalOn Φ hU) f)⟩

end Totalised

omit [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- A functor of complexes that is quasi-isomorphic to the identity keeps quasi-isomorphisms. -/
theorem mapsQuasiIsos_of_quasiIso_toId {F : CochainComplex E ℤ ⥤ CochainComplex E ℤ}
    (ε : F ⟶ 𝟭 _) (hε : ∀ L, QuasiIso (ε.app L)) : CochainComplex.MapsQuasiIsos F :=
  ⟨fun {K L} f _ => by
    have := hε K
    have := hε L
    have h : QuasiIso (ε.app K ≫ (𝟭 (CochainComplex E ℤ)).map f) :=
      inferInstanceAs (QuasiIso (ε.app K ≫ f))
    rw [← ε.naturality f] at h
    exact quasiIso_of_comp_right _ (ε.app L)⟩

/-- Composites of quasi-isomorphisms, with the hypotheses explicit. -/
theorem quasiIso_comp_of {V : Type*} [Category V] [Abelian V] {K L M : CochainComplex V ℤ}
    {f : K ⟶ L} {g : L ⟶ M} (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (f ≫ g) :=
  inferInstance

variable {E' : Type u₃} [Category.{v₃} E'] [Abelian E'] {A' : Type u₄} [Category.{v₄} A']
  [Abelian A'] [∀ J : Type, HasColimitsOfShape (Discrete J) A']
  [∀ K : HomologicalComplex₂ E' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A' ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : E' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
  {P : E ⥤ CochainComplex E ℤ} [P.Additive]
  {Γ : A ⥤ CochainComplex A' ℤ} [Γ.Additive] {Γ' : E ⥤ CochainComplex E' ℤ} [Γ'.Additive]

section Map

variable {T : A ⥤ A'} [T.Additive] {T' : E ⥤ E'} [T'.Additive]
  (τ : Γ ⟶ T ⋙ HomologicalComplex.single A' (up ℤ) 0)
  (κ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ⟶ T' ⋙ Φ')
  (e : P ⋙ T'.mapHomologicalComplex (up ℤ) ≅ Γ')

/-- **The exchange on one object**: the totalisation is mapped to the termwise functor, which
commutes with the Čech complex and goes to the other one. -/
def exchangeMap : (P ⋙ totalOn Φ hU) ⋙ totalisation Γ ⟶ Γ' ⋙ totalOn Φ' hU :=
  Functor.whiskerLeft _ (totalisationMap τ ≫ (totalisationSingleIso T).hom) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ ((totalOnPostcompIso Φ hU T).hom ≫ totalOnMap hU κ ≫
      (totalOnPrecompIso Φ' hU T').inv) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom _

omit [∀ J : Type, HasColimitsOfShape (Discrete J) A]
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A']
  [∀ K : HomologicalComplex₂ E' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A' ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [P.Additive] [Γ'.Additive] in
theorem quasiIso_exchangeMap_app (X : E)
    (hτ : QuasiIso ((totalisationMap τ).app ((P ⋙ totalOn Φ hU).obj X)))
    (hκ : QuasiIso ((totalOnMap hU κ).app (P.obj X))) :
    QuasiIso ((exchangeMap hU τ κ e).app X) := by
  rw [exchangeMap]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app]
  exact quasiIso_comp_of (quasiIso_comp_of hτ inferInstance) (quasiIso_comp_of inferInstance
    (quasiIso_comp_of (quasiIso_comp_of inferInstance (quasiIso_comp_of hκ inferInstance))
      (quasiIso_comp_of inferInstance inferInstance)))


section Columns

variable {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → A' ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]

omit [∀ J : Type, HasColimitsOfShape (Discrete J) A]
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A']
  [∀ K : HomologicalComplex₂ E' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A' ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [P.Additive] [Γ'.Additive] in
/-- The exchange is a quasi-isomorphism on an object with bounded Čech complex of the resolution,
at whose terms the comparison is one and at whose resolution the natural map is invertible. -/
theorem quasiIso_exchangeMap_app_of_columns (hG : JointlyReflectIsomorphisms G) (X : E) (b : ℤ)
    (hb : ∀ n, b < n → IsZero (((P ⋙ totalOn Φ hU).obj X).X n))
    (hτ : ∀ n, QuasiIso (τ.app (((P ⋙ totalOn Φ hU).obj X).X n)))
    (hκ : ∀ s ∈ U, ∀ p, IsIso ((κ.app ((P.obj X).X p)).app s)) :
    QuasiIso ((exchangeMap hU τ κ e).app X) := by
  refine quasiIso_exchangeMap_app hU τ κ e X ?_ ?_
  · rw [hG.quasiIso_iff]
    intro i
    refine quasiIso_map_totalMap (G i)
      ((NatTrans.mapHomologicalComplex τ (up ℤ)).app ((P ⋙ totalOn Φ hU).obj X)) ?_
    exact quasiIso_totalMap_of_bounded _ b
      (fun p hp => ((G i).mapHomologicalComplex _).map_isZero (Γ.map_isZero (hb p hp)))
      (fun p hp => ((G i).mapHomologicalComplex _).map_isZero
        ((T ⋙ HomologicalComplex.single A' (up ℤ) 0).map_isZero (hb p hp)))
      fun p => (hG.quasiIso_iff _).1 (hτ p) i
  · refine quasiIso_mapTotal hU ((systemMap κ).app (P.obj X)) fun s hs => ?_
    have := hκ s hs
    have : IsIso (((systemMap κ).app (P.obj X)).app s) :=
      @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ this
    infer_instance

end Columns

end Map

variable [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ]
  [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} A] [HasDerivedCategory.{w₃} E']
  [HasDerivedCategory.{w₄} A']
  (ε : totalisation P ⟶ 𝟭 _) (hε : ∀ L, QuasiIso (ε.app L))
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Γ ⋙ DerivedCategory.Q))
  (h' : (HomologicalComplex.quasiIso E (up ℤ)).IsInvertedBy (totalisation Γ' ⋙ DerivedCategory.Q))

omit [HasDerivedCategory.{w₁} E] in
include hε in
theorem isInvertedBy_totalisation_resolution :
    (HomologicalComplex.quasiIso E (up ℤ)).IsInvertedBy
      (totalisation (P ⋙ totalOn Φ hU) ⋙ DerivedCategory.Q) := fun _ _ f hf =>
  have := mapsQuasiIsos_of_quasiIso_toId ε hε
  have := mapsQuasiIsos_totalisation_comp_totalOn hU Φ P
  have := (HomologicalComplex.mem_quasiIso_iff f).1 hf
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((totalisation (P ⋙ totalOn Φ hU)).map f)).2
    (CochainComplex.MapsQuasiIsos.quasiIso_map f)

/-- On derived categories the alternating Čech complex is computed on resolutions. -/
def descendTotalOnResolutionIso :
    CochainComplex.descend (totalOn Φ hU) ≅
      derivedTotalisation (P ⋙ totalOn Φ hU) (isInvertedBy_totalisation_resolution hU ε hε) :=
  have := mapsQuasiIsos_of_quasiIso_toId ε hε
  have := mapsQuasiIsos_totalisation_comp_totalOn hU Φ P
  (CochainComplex.descendIsoOfQuasiIso (F := totalisation P ⋙ totalOn Φ hU)
    (Functor.whiskerRight ε (totalOn Φ hU) ≫ (Functor.leftUnitor _).hom)
    (fun L => by
      have := hε L
      have := CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalOn Φ hU) (ε.app L)
      rw [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
      exact quasiIso_comp_of this (quasiIso_of_isIso (𝟙 _)))).symm ≪≫
    CochainComplex.descendNatIso (totalisationCompTotalOnIso hU Φ P)

omit [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [HasDerivedCategory.{w₁} E] in
include h' in
theorem isInvertedBy_totalisation_comp :
    (HomologicalComplex.quasiIso E (up ℤ)).IsInvertedBy
      (totalisation (Γ' ⋙ totalOn Φ' hU) ⋙ DerivedCategory.Q) := fun _ _ f hf =>
  have := mapsQuasiIsos_of_isInvertedBy _ h'
  have := mapsQuasiIsos_totalisation_comp_totalOn hU Φ' Γ'
  have := (HomologicalComplex.mem_quasiIso_iff f).1 hf
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((totalisation (Γ' ⋙ totalOn Φ' hU)).map f)).2
    (CochainComplex.MapsQuasiIsos.quasiIso_map f)

/-- **Alternating Čech complexes exchanged with derived totalisations.** -/
def exchangeIso (θ : (P ⋙ totalOn Φ hU) ⋙ totalisation Γ ⟶ Γ' ⋙ totalOn Φ' hU)
    (hθ : ∀ L, QuasiIso ((totalisationMap θ).app L)) :
    CochainComplex.descend (totalOn Φ hU) ⋙ derivedTotalisation Γ h ≅
      derivedTotalisation Γ' h' ⋙ CochainComplex.descend (totalOn Φ' hU) :=
  have := mapsQuasiIsos_of_isInvertedBy _ h'
  have := mapsQuasiIsos_totalisation_comp_totalOn hU Φ' Γ'
  Functor.isoWhiskerRight (descendTotalOnResolutionIso hU ε hε) _ ≪≫
    derivedTotalisationCompIso (isInvertedBy_totalisation_resolution hU ε hε) h
      (isInvertedBy_totalisation_comp hU h') θ hθ ≪≫
    CochainComplex.descendNatIso (totalisationCompTotalOnIso hU Φ' Γ').symm ≪≫
    CochainComplex.descendComp (totalisation Γ') (totalOn Φ' hU)

/-- The exchange from a map that is a quasi-isomorphism at every object, for values detected by
exact functors to modules. -/
def exchangeIsoOfApp {R : Type u} [Ring R]
    [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
    {G : σ → A' ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
    [∀ i, PreservesFiniteColimits (G i)]
    [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
    [P.PreservesMonomorphisms] [(totalisation Γ).PreservesMonomorphisms]
    [Γ'.PreservesMonomorphisms]
    (hG : JointlyReflectIsomorphisms G)
    (θ : (P ⋙ totalOn Φ hU) ⋙ totalisation Γ ⟶ Γ' ⋙ totalOn Φ' hU)
    (hθ : ∀ X, QuasiIso (θ.app X)) :
    CochainComplex.descend (totalOn Φ hU) ⋙ derivedTotalisation Γ h ≅
      derivedTotalisation Γ' h' ⋙ CochainComplex.descend (totalOn Φ' hU) :=
  exchangeIso hU ε hε h h' θ (quasiIso_totalisationMap_app_of_jointlyReflect hG θ hθ)

end CategoryTheory.AlternatingCech

end
