import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.QcTensor
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.ZigzagProduct
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.ClassicalLanglands.Mukai.KFlatTensorFunctor

/-!
# The derived tensor product of complexes of quasi-coherent modules

On a quasi-compact separated scheme a functor of two variables on the derived category of
quasi-coherent modules that is the tensor product on K-flat complexes is the total left derived
functor of the tensor product.

## Main results

* `MainEquivalence.DerivedTransport.exists_isLeftDerivedFunctor_qcTensor`
-/

universe w u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace MainEquivalence.DerivedTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [X.IsSeparated] [HasDerivedCategory.{w} (qcProp X).FullSubcategory]

section Cover

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i))

/-- The K-flat replacement of a complex, as a complex of quasi-coherent modules. -/
def toKFlatOfKFlat : toKFlat hU ⋙ ofKFlat X ≅ kFlatReplacement hU :=
  Functor.isoWhiskerLeft ((qcKFlat X).lift (kFlatReplacement hU) (qcKFlat_kFlatReplacement hU))
    (Functor.isoWhiskerRight (qcKFlatEquivalence X).unitIso.symm (qcKFlat X).ι)

/-- The tensor product of K-flat replacements in the derived category. -/
def toKFlatTensorToDerived :
    (toKFlat hU).prod (toKFlat hU) ⋙ kFlatTensor X ⋙ kFlatToDerived X ≅
      (kFlatReplacement hU).prod (kFlatReplacement hU) ⋙ qcTensor X ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft ((toKFlat hU).prod (toKFlat hU))
      (Functor.isoWhiskerLeft (kFlatTensor X) (Iso.refl (ofKFlat X ⋙ DerivedCategory.Q)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ofKFlatTensorIso (X := X)) DerivedCategory.Q ≪≫
        Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod (toKFlatOfKFlat hU) (toKFlatOfKFlat hU))
      (qcTensor X ⋙ DerivedCategory.Q)

end Cover

/-- **A functor that is the tensor product on K-flat complexes is the total left derived functor of
the tensor product.** -/
theorem exists_isLeftDerivedFunctor_qcTensor [CompactSpace X]
    {T : DerivedCategory (qcProp X).FullSubcategory × DerivedCategory (qcProp X).FullSubcategory ⥤
      DerivedCategory (qcProp X).FullSubcategory}
    (b : (kFlatToDerived X).prod (kFlatToDerived X) ⋙ T ≅ kFlatTensor X ⋙ kFlatToDerived X) :
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ T ⟶ qcTensor X ⋙ DerivedCategory.Q,
      T.IsLeftDerivedFunctor α
        ((HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ)).prod
          (HomologicalComplex.quasiIso (qcProp X).FullSubcategory (.up ℤ))) := by
  obtain ⟨n, V, hV, hc⟩ := exists_finite_affine_cover X
  let hU (i : ULift.{u} (Fin n)) : IsAffineOpen (V i.down) := hV i.down
  have hcov : ⨆ i : ULift.{u} (Fin n), V i.down = ⊤ := Equiv.ulift.iSup_comp.trans hc
  refine exists_isLeftDerivedFunctor_prod (kFlatReplacementToSections hU) (toSectionsReplacement hU)
    (quasiIso_kFlatReplacementToSections hU) (quasiIso_toSectionsReplacement hU hcov)
    (fun K K' ↦ ?_) (fun K K' ↦ ?_) ?_
  · exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
      (quasiIso_qcTensor_toSectionsReplacement hU hcov K K')
  · have := quasiIso_kFlatReplacementToSections hU ((kFlatReplacement hU).obj K)
    have := quasiIso_kFlatReplacementToSections hU ((kFlatReplacement hU).obj K')
    have h (K) := qcKFlat_kFlatReplacement hU K
    have h' (K) := qcKFlat_sectionsReplacement hU _ (h K)
    exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
      (quasiIso_qcTensor_map _ ⟨h _, h _⟩ ⟨h' _, h' _⟩)
  · let i := Functor.isoWhiskerRight (toKFlatOfKFlat hU) DerivedCategory.Q
    exact Functor.isoWhiskerRight (NatIso.prod i i).symm T ≪≫
        Functor.isoWhiskerLeft ((toKFlat hU).prod (toKFlat hU)) b ≪≫ toKFlatTensorToDerived hU

end MainEquivalence.DerivedTransport
