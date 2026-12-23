import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.KFlatModel
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.CechTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelProjection

/-!
# The tensor product of complexes of quasi-coherent modules

On a separated scheme with a finite affine cover the tensor product of complexes of quasi-coherent
modules inverts the maps of complexes to the Čech complexes of their sections and the
quasi-isomorphisms between K-flat complexes, so that it has a total left derived functor.

## Main results

* `MainEquivalence.DerivedTransport.quasiIso_qcTensor_toSectionsReplacement`
* `MainEquivalence.DerivedTransport.quasiIso_qcTensor_map`
-/

universe u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace MainEquivalence.DerivedTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- The tensor product of quasi-isomorphisms of K-flat complexes is a quasi-isomorphism. -/
lemma quasiIso_qcTensor_map {K L : CochainComplex (qcProp X).FullSubcategory ℤ ×
      CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L)
    (hK : qcKFlat X K.1 ∧ qcKFlat X K.2) (hL : qcKFlat X L.1 ∧ qcKFlat X L.2)
    [QuasiIso φ.1] [QuasiIso φ.2] : QuasiIso ((qcTensor X).map φ) :=
  have := (quasiIso_qc_iff φ.1).1 inferInstance
  have := (quasiIso_qc_iff φ.2).1 inferInstance
  (quasiIso_qc_iff _).2 (quasiIso_of_comp_hom (map_qcTensorMap φ.1 φ.2)
    (quasiIso_tensorComplexMap hK.1 hL.1 hK.2 hL.2
      (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ.1)
      (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ.2)))

/-- For a cover, the tensor product of the maps to the Čech complexes of sections is a
quasi-isomorphism, whatever the complexes. -/
lemma quasiIso_qcTensor_toSectionsReplacement [X.IsSeparated] {ι : Type u} [LinearOrder ι]
    [Fintype ι] {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (K L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    QuasiIso ((qcTensor X).map (X := (K, L))
      (Y := ((sectionsReplacement hU).obj K, (sectionsReplacement hU).obj L))
      ((toSectionsReplacement hU).app K, (toSectionsReplacement hU).app L)) :=
  (quasiIso_qc_iff _).2 (quasiIso_of_comp_hom
    (map_qcTensorMap ((toSectionsReplacement hU).app K) ((toSectionsReplacement hU).app L))
    (quasiIso_tensor_toCechSections hU hcov
      ((toQuasicoherentTerms X).obj K) ((toQuasicoherentTerms X).obj L)))

end MainEquivalence.DerivedTransport
