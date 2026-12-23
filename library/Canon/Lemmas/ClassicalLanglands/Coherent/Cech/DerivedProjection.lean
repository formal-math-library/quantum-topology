import Canon.Lemmas.CategoryTheory.DerivedMate
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ProjectionFormula

/-!
# The projection formula for the derived adjunction

Let `G` be a K-flat complex of quasi-coherent modules on `Y` and `f : X ⟶ Y` a quasi-compact
quasi-separated morphism. Tensoring with `G` and with `f^* G` descends to the derived categories.
If `τ` is a transformation `Lf^* (G ⊗ -) ⟶ f^* G ⊗ Lf^* -` that lifts the comparison map of
complexes, its mate `G ⊗ Rf_* - ⟶ Rf_* (f^* G ⊗ -)` is the projection formula map on Čech
resolutions, hence an isomorphism at every object.

## Main definitions and results

* `Scheme.Modules.derivedTensorLeft`: the derived tensor product with a K-flat complex.
* `Scheme.Modules.pullbackTensorHom`: the comparison `f^* (G ⊗ N) ⟶ f^* G ⊗ f^* N`.
* `Scheme.Modules.liftsPullbackTensorHom_of_kFlat`: lifts are recognised on K-flat complexes.
* `Scheme.Modules.isIso_unit_comp_lift_comp_counit`: **the projection formula**.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Tensoring with a K-flat complex preserves quasi-isomorphisms. -/
lemma quasiIso_qcTensorLeft_map {G K L : CochainComplex (qcProp X).FullSubcategory ℤ}
    (hG : qcKFlat X G) (φ : K ⟶ L) [QuasiIso φ] : QuasiIso ((qcTensorLeft G).map φ) :=
  have := (quasiIso_qc_iff φ).1 inferInstance
  (quasiIso_qc_iff _).2 (quasiIso_tensorComplexMap_left hG (fun n ↦ (K.X n).property)
    (fun n ↦ (L.X n).property) (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ) :)

section Tensor

variable [HasDerivedCategory.{w} (qcProp X).FullSubcategory]

/-- Tensoring with a K-flat complex inverts quasi-isomorphisms. -/
lemma isInvertedBy_qcTensorLeft {G : CochainComplex (qcProp X).FullSubcategory ℤ}
    (hG : qcKFlat X G) :
    (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)).IsInvertedBy
      (qcTensorLeft G ⋙ DerivedCategory.Q) :=
  fun _ _ φ hφ ↦
    have : QuasiIso φ := hφ
    have := quasiIso_qcTensorLeft_map hG φ
    (inferInstance : IsIso (DerivedCategory.Q.map ((qcTensorLeft G).map φ)))

/-- The derived tensor product with a K-flat complex. -/
def derivedTensorLeft {G : CochainComplex (qcProp X).FullSubcategory ℤ} (hG : qcKFlat X G) :
    DerivedCategory (qcProp X).FullSubcategory ⥤ DerivedCategory (qcProp X).FullSubcategory :=
  Localization.lift _ (isInvertedBy_qcTensorLeft hG) DerivedCategory.Q

/-- The derived tensor product with a K-flat complex is computed by the tensor product. -/
def derivedTensorLeftFactors {G : CochainComplex (qcProp X).FullSubcategory ℤ}
    (hG : qcKFlat X G) :
    DerivedCategory.Q ⋙ derivedTensorLeft hG ≅ qcTensorLeft G ⋙ DerivedCategory.Q :=
  Localization.fac _ (isInvertedBy_qcTensorLeft hG) DerivedCategory.Q

end Tensor

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (G : CochainComplex (qcProp Y).FullSubcategory ℤ)

/-- The comparison `f^* (G ⊗ N) ⟶ f^* G ⊗ f^* N`, the transpose of the projection formula map. -/
def pullbackTensorHom : qcTensorLeft G ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ) ⟶
    (qcPullback f).mapHomologicalComplex (.up ℤ) ⋙
      qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G) :=
  (qcPullbackPushforwardAdjunction f).mapComplexes.transposeTrans
    (fun L ↦ projectionFormulaComplexHom f G L)
    (fun ψ ↦ projectionFormulaComplexHom_naturality f G ψ)

variable [Y.IsSeparated] {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = ⊤)
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]
  {G} (hG : qcKFlat Y G)

/-- A transformation `Lf^* (G ⊗ -) ⟶ f^* G ⊗ Lf^* -` lifts the comparison of complexes. -/
def LiftsPullbackTensorHom
    (τ : derivedTensorLeft hG ⋙ derivedPullback f hV hVcov ⟶
      derivedPullback f hV hVcov ⋙ derivedTensorLeft (qcKFlat_pullback f hG)) : Prop :=
  ∀ N : CochainComplex (qcProp Y).FullSubcategory ℤ,
    IsDerivedLiftAt (derivedTensorLeftFactors hG) (derivedTensorLeftFactors (qcKFlat_pullback f hG))
      (derivedPullbackCounit f hV hVcov) (pullbackTensorHom f G) τ N

variable {τ : derivedTensorLeft hG ⋙ derivedPullback f hV hVcov ⟶
      derivedPullback f hV hVcov ⋙ derivedTensorLeft (qcKFlat_pullback f hG)}

/-- **Lifts are recognised on K-flat complexes.** -/
theorem liftsPullbackTensorHom_of_kFlat (h : ∀ N, qcKFlat Y N →
    IsDerivedLiftAt (derivedTensorLeftFactors hG) (derivedTensorLeftFactors (qcKFlat_pullback f hG))
      (derivedPullbackCounit f hV hVcov) (pullbackTensorHom f G) τ N) :
    LiftsPullbackTensorHom f hV hVcov hG τ := by
  intro N
  have := quasiIso_kFlatReplacementToSections hV N
  have := quasiIso_toSectionsReplacement hV hVcov N
  have := quasiIso_qcPullback_toSectionsReplacement f hV hVcov N
  have := quasiIso_qcTensorLeft_map (qcKFlat_pullback f hG)
    (((qcPullback f).mapHomologicalComplex (.up ℤ)).map ((toSectionsReplacement hV).app N))
  exact isDerivedLiftAt_of_zigzag (derivedTensorLeftFactors hG)
    (derivedTensorLeftFactors (qcKFlat_pullback f hG)) (derivedPullbackCounit f hV hVcov)
    (pullbackTensorHom f G) τ ((kFlatReplacementToSections hV).app N)
    ((toSectionsReplacement hV).app N) inferInstance inferInstance
    (h _ (qcKFlat_kFlatReplacement hV N))

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  (hU : ⨆ i, U i = ⊤)

include hUi in
omit [Y.IsSeparated] in
/-- The canonical map to the derived direct image is invertible on tensor products with Čech
resolutions. -/
lemma isIso_derivedPushforwardUnit_app_qcTensorLeft_cechFunctor
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    IsIso ((derivedPushforwardUnit f U hUf).app
      ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj
        ((cechFunctor U).obj K))) := by
  have := quasiIso_map_cechUnit_qcTensorLeft_cechFunctor f G U hUi hUf K
  rw [derivedPushforwardUnit, Functor.resolutionUnit_app]
  exact IsIso.comp_isIso' (inferInstance : IsIso (DerivedCategory.Q.map
    (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
      ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj
        ((cechFunctor U).obj K)))))) inferInstance

include hUi in
/-- **The projection formula for derived adjunctions**: the mate of a lift of the comparison is
an isomorphism at every object. -/
theorem isIso_unit_comp_lift_comp_counit (hτ : LiftsPullbackTensorHom f hV hVcov hG τ)
    (A : DerivedCategory (qcProp X).FullSubcategory) :
    IsIso ((derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU).unit.app
          ((derivedTensorLeft hG).obj ((derivedPushforward f U hUf).obj A)) ≫
        (derivedPushforward f U hUf).map (τ.app ((derivedPushforward f U hUf).obj A) ≫
          (derivedTensorLeft (qcKFlat_pullback f hG)).map
            ((derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU).counit.app A))) := by
  have := Localization.essSurj DerivedCategory.Q
    (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ))
  let K := DerivedCategory.Q.objPreimage A
  have := quasiIso_cechUnit_app U hU K
  let e : DerivedCategory.Q.obj ((cechFunctor U).obj K) ≅ A :=
    (asIso (DerivedCategory.Q.map ((cechUnit U).app K))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso A
  have := isIso_derivedPushforwardUnit_app f U hUf K
  have := isIso_derivedPushforwardUnit_app_qcTensorLeft_cechFunctor f (G := G) U hUi hUf K
  have := isIso_projectionFormulaComplexHom_cechFunctor f G U hUi hUf K
  have : IsIso (DerivedCategory.Q.map
      (projectionFormulaComplexHom f G ((cechFunctor U).obj K))) := inferInstance
  exact isIso_unit_comp_lift_comp_counit_of_iso (qcPullbackPushforwardAdjunction f).mapComplexes
    (derivedTensorLeftFactors hG) (derivedTensorLeftFactors (qcKFlat_pullback f hG))
    (derivedPullbackCounit f hV hVcov) τ
    (derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU) (derivedPushforwardUnit f U hUf)
    (fun L ↦ projectionFormulaComplexHom f G L)
    (fun ψ ↦ projectionFormulaComplexHom_naturality f G ψ)
    (derivedPullbackPushforwardAdjunction_unit_app f hV hVcov U hUf hU)
    (derivedPullbackPushforwardAdjunction_counit_app f hV hVcov U hUf hU) hτ e

end AlgebraicGeometry.Scheme.Modules
