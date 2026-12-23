/-
Braided fusion categories over super vector spaces in small models.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.SuperModels
import Canon.Lemmas.ShortProofs.HigherFusion.ToricCell
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# Braided fusion categories over super vector spaces in small models

A fusion category over a field `k` is equivalent to one whose objects lie in the universe of `k`.
So super vector spaces and their product with the toric code are braided fusion categories with
Müger centre `sVect` over the fields of every universe, such as the complex numbers.

## Main definitions

* `ComplementaryLemmas.SuperFusion.smallFusion F hF`: the small model of a braided fusion category with
  Müger centre `sVect`.
* `ComplementaryLemmas.SuperFusion.smallSuper k`: super vector spaces.
* `ComplementaryLemmas.SuperFusion.smallToric h2`: their product with the toric code.

## Main results

* `ComplementaryLemmas.SuperFusion.isEmpty_smallSuper_smallToric`: the two are not equivalent.
* `ComplementaryLemmas.SuperFusion.exists_cell_smallToric`: a non-trivial automorphism of the identity of
  the second.
-/

universe u w

noncomputable section

namespace ComplementaryLemmas.SuperFusion

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification ShortProofs.HigherFusion

section Equivalence

variable (C : Type w) [Category.{u} C] [EssentiallySmall.{u} C]

/-- A small full subcategory that meets every class of isomorphic objects. -/
abbrev SmallObjects : Type u := InducedCategory C (equivSmallModel.{u} C).inverse.obj

instance : (inducedFunctor (equivSmallModel.{u} C).inverse.obj).IsEquivalence where
  essSurj := ⟨fun X => ⟨(equivSmallModel.{u} C).functor.obj X,
    ⟨(equivSmallModel.{u} C).unitIso.symm.app X⟩⟩⟩

/-- The equivalence with the small subcategory. -/
def smallEquivalence : C ≌ SmallObjects C :=
  (inducedFunctor (equivSmallModel.{u} C).inverse.obj).asEquivalence.symm

variable [Preadditive C]

instance : (smallEquivalence C).symm.functor.Additive :=
  inferInstanceAs (inducedFunctor (equivSmallModel.{u} C).inverse.obj).Additive

instance : (smallEquivalence C).functor.Additive := (smallEquivalence C).symm.inverse_additive

instance (k : Type*) [Ring k] [Linear k C] : (smallEquivalence C).functor.Linear k :=
  have : (smallEquivalence C).symm.functor.Linear k :=
    inferInstanceAs ((inducedFunctor (equivSmallModel.{u} C).inverse.obj).Linear k)
  (smallEquivalence C).symm.inverseLinear k

end Equivalence

/-- A braided equivalence keeps functors onto the Müger centre. -/
theorem essImage_comp_eq_mugerCenter {B C D : Type*} [Category B] [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] {F : B ⥤ C}
    (hF : F.essImage = mugerCenter C) (G : C ⥤ D) [G.Braided] [G.EssSurj] [G.Faithful] :
    (F ⋙ G).essImage = mugerCenter D := by
  ext X
  constructor
  · rintro ⟨Y, ⟨i⟩⟩
    refine (mugerCenter D).prop_of_iso i (mugerCenter_map_of_essSurj G ?_)
    exact hF ▸ F.obj_mem_essImage Y
  · intro hX
    have h : F.essImage (G.objPreimage X) := by
      rw [hF]
      exact mugerCenter_of_map G ((mugerCenter D).prop_of_iso (G.objObjPreimageIso X).symm hX)
    obtain ⟨Y, ⟨i⟩⟩ := h
    exact ⟨Y, ⟨G.mapIso i ≪≫ G.objObjPreimageIso X⟩⟩

section Fusion

variable {k : Type u} [Field k] {C : Type w} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {F : (SuperVec k).1 ⥤ C} [F.Braided]
  [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

variable (F) in
/-- The small model of a braided fusion category with a braided embedding of `sVect` onto its Müger
centre. -/
def smallFusion (hF : F.essImage = mugerCenter C) : SVectNondegenerate k :=
  haveI : EssentiallySmall.{u} C := essentiallySmall_of_isFiniteAbelian k C
  letI e := smallEquivalence C
  { carrier := SmallObjects C
    monoidal := inferInstanceAs (MonoidalCategory (Monoidal.Transported e))
    braidedCategory := inferInstanceAs (BraidedCategory (Monoidal.Transported e))
    isFusion := isFusion_transport k e
    embedding := F ⋙ e.functor
    braided := inferInstanceAs (F ⋙ (Monoidal.equivalenceTransported e).functor).Braided
    embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    essImage_embedding := by
      exact essImage_comp_eq_mugerCenter hF (Monoidal.equivalenceTransported e).functor }

end Fusion

section Cells

variable {C D : Type*} [Category C] [Category D] (e : C ≌ D) (θ : 𝟭 C ≅ 𝟭 C)

/-- An automorphism of the identity, carried along an equivalence. -/
def conjugate : 𝟭 D ≅ 𝟭 D :=
  e.counitIso.symm ≪≫ Functor.isoWhiskerLeft e.inverse
    (e.functor.leftUnitor.symm ≪≫ Functor.isoWhiskerRight θ e.functor ≪≫ e.functor.leftUnitor) ≪≫
      e.counitIso

theorem conjugate_app (X : C) :
    (conjugate e θ).hom.app (e.functor.obj X) = e.functor.map (θ.hom.app X) := by
  have h := congrArg (fun f => e.functor.map (e.unit.app X ≫ f))
    (θ.hom.naturality (e.unitInv.app X))
  simpa [conjugate, e.counitInv_app_functor, e.counit_app_functor] using h.symm

instance [MonoidalCategory C] [MonoidalCategory D] [e.functor.Monoidal] [e.inverse.Monoidal]
    [NatTrans.IsMonoidal e.counit] [NatTrans.IsMonoidal θ.hom] :
    NatTrans.IsMonoidal (conjugate e θ).hom := by
  dsimp only [conjugate, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

end Cells

section Examples

variable (k : Type u) [Field k]

instance {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    EssentiallySmall.{u} (VecG k ω) :=
  essentiallySmall_of_isFiniteAbelian k _

instance : EssentiallySmall.{u} (SuperVec k).1 :=
  inferInstanceAs (EssentiallySmall.{u} (VecG k _))

/-- Super vector spaces in a small model. -/
def smallSuper : SVectNondegenerate k :=
  superModel (smallEquivalence (SuperVec k).1).functor

instance : (smallSuper k).embedding.EssSurj :=
  inferInstanceAs (smallEquivalence (SuperVec k).1).functor.EssSurj

variable {k}

/-- The product of super vector spaces and the toric code in a small model, identified by the first
factor. -/
def smallToric (h2 : (2 : k) ≠ 0) : SVectNondegenerate k :=
  letI F : (SuperVec k).1 ⥤
      VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecToricCocycle k)) :=
    VecG.pushforward (VecG.sVecToSVecToric k).toCocycleHom
  letI : F.Braided := VecG.pushforward_braided _
  haveI : F.Additive := VecG.pushforward_additive ..
  haveI : F.Linear k := VecG.pushforward_linear ..
  haveI : F.Full := VecG.pushforward_sVecToSVecToric_full k
  haveI : F.Faithful := VecG.pushforward_faithful ..
  smallFusion F (VecG.essImage_sVecToSVecToric k h2)

/-- The two are not equivalent: the toric code has lines that are not transparent. -/
theorem isEmpty_smallSuper_smallToric (h2 : (2 : k) ≠ 0) :
    IsEmpty (smallSuper k ⟶ smallToric h2) := by
  refine ⟨fun f => VecG.not_mugerCenter_sVecToric_single k h2 ?_⟩
  have := (SVectNondegenerate.Hom.equivalence f).2.2
  have h : (smallToric h2).embedding.EssSurj :=
    Functor.essSurj_of_iso (SVectNondegenerate.Hom.iso f)
  rw [← VecG.essImage_sVecToSVecToric k h2]
  obtain ⟨X, ⟨i⟩⟩ := h.mem_essImage ((smallEquivalence _).functor.obj (VecG.single k _ _))
  exact ⟨X, ⟨(smallEquivalence _).functor.preimageIso i⟩⟩

/-- A non-trivial automorphism of the identity that is trivial on super vector spaces. -/
theorem exists_cell_smallToric (h2 : (2 : k) ≠ 0) :
    ∃ θ : 𝟭 (smallToric h2).carrier ≅ 𝟭 (smallToric h2).carrier, NatTrans.IsMonoidal θ.hom ∧
      (∀ e, θ.hom.app ((smallToric h2).embedding.obj e) = 𝟙 _) ∧ θ.hom ≠ 𝟙 _ := by
  obtain ⟨θ, hm, hθ, hne⟩ := exists_cell_toric k h2
  let e := Monoidal.equivalenceTransported (smallEquivalence
    (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecToricCocycle k))))
  refine ⟨conjugate e θ, inferInstanceAs (NatTrans.IsMonoidal (conjugate e θ).hom), fun X => ?_,
    fun h => hne (NatTrans.ext (funext fun X => e.functor.map_injective ?_))⟩
  · exact (conjugate_app e θ _).trans ((congrArg e.functor.map (hθ X)).trans
      (e.functor.map_id _))
  · exact (conjugate_app e θ X).symm.trans
      ((congrArg (fun η => NatTrans.app η (e.functor.obj X)) h).trans (e.functor.map_id X).symm)

end Examples

end ComplementaryLemmas.SuperFusion

end
