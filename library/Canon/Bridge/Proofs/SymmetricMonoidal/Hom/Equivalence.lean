/-
Equivalences of symmetric monoidal bicategories from unbundled comparisons.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.CompData
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Transformation
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.EvaluationEquivalence
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.SymBicatInverse

/-!
# Equivalences of symmetric monoidal bicategories, bundled and unbundled

Composite and identity homomorphism data read unbundled are the composite and the identity of
the unbundled data, so equivalences of unbundled data give those of bundled ones.

## Main results

* `Canon.Bridge.Hom.homData_compData`, `Canon.Bridge.Hom.homData_symId`: composites and
  identities agree.
* `Canon.Bridge.Hom.isEquivalence_ofHom_evaluate`: two models of one presentation whose
  evaluations are biequivalences give an equivalence of symmetric monoidal bicategories.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

section Cells

/-- The associativity cell of the identity, reversed. -/
theorem idAssoc_core {D : Type*} [Bicategory D] {P Q : D} {a : P ⟶ Q} {t : P ⟶ P} {t' : Q ⟶ Q}
    (e : t ≅ 𝟙 P) (e' : t' ≅ 𝟙 Q) :
    ((whiskerRightIso e (𝟙 P ≫ a) ≪≫ λ_ _ ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫
        whiskerLeftIso a (e'.symm ≪≫ (ρ_ t').symm)).symm).hom =
      (whiskerLeftIso a (whiskerRightIso e' (𝟙 Q) ≪≫ λ_ _) ≪≫ ρ_ a ≪≫ (λ_ a).symm ≪≫
        (λ_ _).symm ≪≫ whiskerRightIso e.symm _).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  bicategory

/-- The transpose of the right unit cell of the identity. -/
theorem idRight_core {D : Type*} [Bicategory D] {P Q : D} {r : P ⟶ Q} {r' : Q ⟶ P} {t : P ⟶ P}
    (al al' : r ⊣ r') (hu : al'.unit = al.unit) (e : t ≅ 𝟙 P) :
    PrintedUnitAxiom.transpose al al'
        ((α_ t (𝟙 P) r).hom ≫ (whiskerRightIso e (𝟙 P ≫ r) ≪≫ λ_ _ ≪≫ λ_ r).hom) =
      ((ρ_ r').symm ≪≫ whiskerLeftIso r' ((ρ_ (𝟙 P)).symm ≪≫ whiskerRightIso e.symm _)).inv := by
  have h := al.right_triangle
  rw [rightZigzag] at h
  simp only [PrintedUnitAxiom.transpose, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply,
    hu, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ r' ◁ (t ◁ al.unit ≫ e.hom ▷ (r ≫ r')) ⊗≫ al.counit ▷ r' ⊗≫ 𝟙 r' := by
        bicategory
    _ = 𝟙 _ ⊗≫ r' ◁ (e.hom ▷ 𝟙 P) ⊗≫ (r' ◁ al.unit ⊗≫ al.counit ▷ r') ⊗≫ 𝟙 r' := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The left unit cell of the identity, reversed. -/
theorem idLeft_core {D : Type*} [Bicategory D] {P Q : D} {l : P ⟶ Q} {t : P ⟶ P}
    (e : t ≅ 𝟙 P) :
    ((λ_ l).symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso e.symm (𝟙 P ≫ l)).symm.hom =
      (whiskerRightIso e (𝟙 P ≫ l) ≪≫ λ_ _ ≪≫ λ_ l).hom := by
  simp

end Cells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {L : SymMonBicat.{w₃, v₃, u₃}}

attribute [local instance] symMon

/-- The composite of bundled data, read unbundled, is the composite of the data read unbundled. -/
theorem homData_compData (H : OurData M N) (K : OurData N L) :
    homData (SymBicatComp.compositeData H K) = (homData H).comp (homData K) := by
  refine SymmetricMonoidalHomomorphismData.eq_of_fields rfl
    (heq_of_eq (funext fun a => funext fun b => homData_compData_tensorEquiv H K a b))
    (heq_of_eq (funext fun a => funext fun a' => funext fun b => funext fun b' => funext fun f =>
      funext fun g => homData_compData_nat H K f g))
    (heq_of_eq (homData_compData_unitEquiv H K))
    (heq_of_eq (funext fun a => funext fun b => funext fun c => homData_compData_assoc H K a b c))
    (heq_of_eq (funext fun a => homData_compData_left H K a))
    (heq_of_eq (funext fun a => homData_compData_right H K a))
    (heq_of_eq (funext fun a => funext fun b => homData_compData_braiding H K a b))

/-- The identity data, read unbundled, are the identity of the data read unbundled. -/
theorem homData_symId :
    homData (SymBicatId.symId M.symmetric) =
      Canon.SymmetricMonoidalHomomorphism.idData M.carrier := by
  refine SymmetricMonoidalHomomorphismData.eq_of_fields rfl
    (heq_of_eq (funext fun a => funext fun b => ?_))
    (heq_of_eq (funext fun a => funext fun a' => funext fun b => funext fun b' => funext fun f =>
      funext fun g => ?_))
    (heq_of_eq ?_)
    (heq_of_eq (funext fun a => funext fun b => funext fun c => ?_))
    (heq_of_eq (funext fun a => ?_))
    (heq_of_eq (funext fun a => ?_))
    (heq_of_eq (funext fun a => funext fun b => ?_))
  · refine equivalence_eq ?_
    exact rfl
  · exact Iso.ext rfl
  · rfl
  · refine Iso.ext ?_
    exact idAssoc_core (M.monoidal.tensorIdIso (M.monoidal.tensorObj a b) c)
      (M.monoidal.tensorIdIso a (M.monoidal.tensorObj b c))
  · refine Iso.ext ?_
    exact idLeft_core (M.monoidal.tensorIdIso M.monoidal.tensorUnit.unit a)
  · refine Iso.ext_inv ((MonoidalHomomorphismData.δFig_inv
      (SymBicatId.monoidalId M.monoidal.tensorUnit) a).trans ?_)
    exact idRight_core (M.monoidal.tensorUnit.rAdjunction a)
      ((Pseudofunctor.id M.carrier).mapAdjunction (M.monoidal.tensorUnit.rAdjunction a))
      ((Category.id_comp _).trans (Category.comp_id _))
      (M.monoidal.tensorIdIso a M.monoidal.tensorUnit.unit)
  · exact Iso.ext rfl

/-- A composite homomorphism, read unbundled, is the composite of the two read unbundled. -/
theorem homData_comp (H : Bicategory.SymmetricMonoidalHomomorphism M N)
    (K : Bicategory.SymmetricMonoidalHomomorphism N L) :
    homData (H.comp K).toSyllepticMonoidalHomomorphismData =
      (homData H.toSyllepticMonoidalHomomorphismData).comp
        (homData K.toSyllepticMonoidalHomomorphismData) :=
  homData_compData H.toSyllepticMonoidalHomomorphismData K.toSyllepticMonoidalHomomorphismData

/-- The identity homomorphism, read unbundled, is the identity of the data read unbundled. -/
theorem homData_idHom :
    homData (SymMonBicat.idHom M).toSyllepticMonoidalHomomorphismData =
      Canon.SymmetricMonoidalHomomorphism.idData M.carrier :=
  homData_symId

/-- Homomorphisms whose unbundled data are equivalent are equivalent. -/
theorem isEquivalentTo_of_homData {H K : Bicategory.SymmetricMonoidalHomomorphism M N}
    (h : (homData H.toSyllepticMonoidalHomomorphismData).IsEquivalentTo
      (homData K.toSyllepticMonoidalHomomorphismData)) : H.IsEquivalentTo K := by
  obtain ⟨θ, ⟨h₁, h₂, h₃, h₄⟩, he⟩ := h
  exact ⟨{
      __ := ofTransData θ
      bta1 := (transData_bta1 (ofTransData θ)).2 h₄
      mbta1 := (transData_mbta1 (ofTransData θ)).2 h₁
      mbta2 := (transData_mbta2 (ofTransData θ)).2 h₂
      mbta3 := (transData_mbta3 (ofTransData θ)).2 h₃ },
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence _).2 he⟩

/-- The unbundled data of a bundling are the data that were bundled. -/
theorem homData_ofHom (T : Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier) :
    homData (ofHom T).toSyllepticMonoidalHomomorphismData =
      T.toSymmetricMonoidalHomomorphismData :=
  homData_ofData T.toSymmetricMonoidalHomomorphismData T.sha1

/-- An unbundled homomorphism with an inverse up to equivalence of unbundled data is bundled an
equivalence. -/
theorem isEquivalence_ofHom (T : Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier)
    (S : Canon.SymmetricMonoidalHomomorphism N.carrier M.carrier)
    (h₁ : (T.toSymmetricMonoidalHomomorphismData.comp
      S.toSymmetricMonoidalHomomorphismData).IsEquivalentTo
        (Canon.SymmetricMonoidalHomomorphism.idData M.carrier))
    (h₂ : (S.toSymmetricMonoidalHomomorphismData.comp
      T.toSymmetricMonoidalHomomorphismData).IsEquivalentTo
        (Canon.SymmetricMonoidalHomomorphism.idData N.carrier)) :
    (ofHom T).IsEquivalence := by
  refine ⟨ofHom S, isEquivalentTo_of_homData ?_, isEquivalentTo_of_homData ?_⟩
  · rw [homData_comp, homData_idHom]
    rw [homData_ofHom, homData_ofHom]
    exact h₁
  · rw [homData_comp, homData_idHom]
    rw [homData_ofHom, homData_ofHom]
    exact h₂

open Canon.SymmetricMonoidalPresentation in
/-- If evaluations in models of one presentation in `M` and in `N` are biequivalences, evaluation
in the second after an inverse of evaluation in the first is an equivalence from `M` to `N`. -/
theorem isEquivalence_ofHom_evaluate {P : Canon.SymmetricMonoidalPresentation.{u}}
    {I : P.Model M.carrier} {J : P.Model N.carrier}
    (hI : Canon.IsBiequivalence (Free.evalPseudofunctor I))
    (hJ : Canon.IsBiequivalence (Free.evalPseudofunctor J)) :
    (ofHom (Free.evaluate J (Free.inverseHomomorphism hI))).IsEquivalence :=
  isEquivalence_ofHom _ (Free.evaluate I (Free.inverseHomomorphism hJ))
    (Free.isEquivalentTo_evaluate_comp hI hJ) (Free.isEquivalentTo_evaluate_comp hJ hI)

open Canon.SymmetricMonoidalPresentation in
/-- Symmetric monoidal bicategories with models of one presentation whose evaluations are
biequivalences are equivalent. -/
theorem exists_isEquivalence_of_models {P : Canon.SymmetricMonoidalPresentation.{u}}
    (I : P.Model M.carrier) (J : P.Model N.carrier)
    (hI : Canon.IsBiequivalence (Free.evalPseudofunctor I))
    (hJ : Canon.IsBiequivalence (Free.evalPseudofunctor J)) :
    ∃ H : Bicategory.SymmetricMonoidalHomomorphism M N, H.IsEquivalence :=
  ⟨_, isEquivalence_ofHom_evaluate hI hJ⟩

end Canon.Bridge.Hom
