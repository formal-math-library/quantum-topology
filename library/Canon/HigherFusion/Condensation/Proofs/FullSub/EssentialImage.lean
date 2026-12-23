import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness
import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.Lemmas.HigherFusion.Condensation.ObjectComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# Essential images of fully faithful functors

A fully faithful map of complete (n+1)-fold Segal spaces is a levelwise weak equivalence onto the
full subobject on its essential image. So it is injective on classes of objects, and a functor
with all objects in the essential image lifts along it up to homotopy.

## Main results

* `HigherFusion.Condensation.exists_comp_fullSubι`
* `HigherFusion.Condensation.exists_corestriction`
* `HigherFusion.Condensation.π₀_mk_eq_of_isFullyFaithful`
* `HigherFusion.Condensation.exists_lift_of_isFullyFaithful`
* `HigherFusion.Condensation.injective_mapπ₀_postcomp_of_isFullyFaithful`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
  (S : Set (SSet.π₀ (X.obj (op (zeroIndex n)))))

/-- Objects of a full subobject are joined as soon as their images are. -/
theorem π₀_mk_fullSub_eq {b b' : (fullSub X S).Obj}
    (h : SSet.π₀.mk (objMap (fullSubι X S) b) = SSet.π₀.mk (objMap (fullSubι X S) b')) :
    SSet.π₀.mk b = SSet.π₀.mk b' := by
  refine (isWeakEquivalence_of_isIso
    ((toFullSubComponents X S).app (op (zeroIndex n)))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact Canon.injective_mapπ₀_componentsSubcomplex_ι _
    ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))

/-- A functor factors through a full subobject when its objects go into it. -/
theorem exists_comp_fullSubι {M : NUpleSimplicialSpace.{u} n} (v : M ⟶ X)
    (h : ∀ m : M.Obj, SSet.π₀.mk (objMap v m) ∈ S) :
    ∃ w : M ⟶ fullSub X S, w ≫ fullSubι X S = v :=
  ⟨{ app := fun K =>
      { app := fun L => ↾fun x => ⟨(v.app K).app L x, fun θ i => by
          refine (congrArg (fun t => SSet.π₀.mk t ∈ S) ?_).mp
            (h ((M.map θ.op ≫ 𝟙 _).app (op ⦋0⦌)
              ((M.obj K).map (SimplexCategory.const ⦋0⦌ L.unop i).op x)))
          change (v.app _).app _ ((M.map θ.op).app _ _) = (X.obj _).map _ ((X.map θ.op).app _ _)
          rw [← NatTrans.comp_app_apply (M.map θ.op) (v.app _), v.naturality,
            NatTrans.comp_app_apply, NatTrans.naturality_apply (v.app K),
            NatTrans.naturality_apply (X.map θ.op)]⟩
        naturality := fun L L' φ => by
          refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
          exact NatTrans.naturality_apply (v.app K) φ x }
     naturality := fun K K' f => by
      ext L x
      exact Subtype.ext (congrArg (fun t => t.app L x) (v.naturality f)) },
    rfl⟩

variable {n : ℕ}

variable {A B : NUpleSimplicialSpace.{u} (n + 1)} (f : A ⟶ B) (hA : IsCompleteNFoldSegal A)
  (hB : IsCompleteNFoldSegal B) (hf : IsFullyFaithful f)

include hA hB hf

/-- **Fully faithful functors are equivalences onto their essential images.** -/
theorem exists_corestriction :
    ∃ f' : A ⟶ fullSub B {c | ∃ a : A.Obj, SSet.π₀.mk (objMap f a) = c},
      f' ≫ fullSubι B _ = f ∧ ∀ K, IsWeakEquivalence (f'.app K) := by
  let S : Set (SSet.π₀ (B.obj (op (zeroIndex (n + 1))))) :=
    {c | ∃ a : A.Obj, SSet.π₀.mk (objMap f a) = c}
  obtain ⟨f', hf'⟩ := exists_comp_fullSubι B S f fun a => ⟨a, rfl⟩
  have hW := isCompleteNFoldSegal_fullSub hB S
  refine ⟨f', hf', IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal
    ⟨fun z => ?_, fun x x' => ?_⟩ hA hW⟩
  · have h : SSet.π₀.mk (objMap (fullSubι B S) z) ∈ S := by
      have h := z.2 (𝟙 _)
      rw [op_id, B.map_id] at h
      exact mem_componentsSubcomplex_zero.1 h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, (isEquivalentObj_iff_of_isCompleteNFoldSegal hW _ _).2
      (π₀_mk_fullSub_eq B S ?_)⟩
    rw [← ha]
    exact congrArg (fun t => SSet.π₀.mk (objMap t a)) hf'
  · have hh : ∀ K, IsWeakEquivalence
        ((homSpaceMap (fullSubι B S) (objMap f' x) (objMap f' x')).app K) :=
      fun K => isWeakEquivalence_of_isIso _
    have hh' : IsDwyerKanEquivalence (homSpaceMap f' x x' ≫
        homSpaceMap (fullSubι B S) (objMap f' x) (objMap f' x')) := by
      rw [← homSpaceMap_comp]
      exact (hf'.symm ▸ hf : IsFullyFaithful (f' ≫ fullSubι B S)) x x'
    exact (isDwyerKanEquivalence_iff_of_levelwise (a := 𝟙 _)
      (b := homSpaceMap (fullSubι B S) (objMap f' x) (objMap f' x')) (Category.id_comp _).symm
      (hA.1.homSpace x x') (hW.1.homSpace _ _) (hA.1.homSpace x x') (hB.1.homSpace _ _)
      (fun K => isWeakEquivalence_id _) hh
      (kanComplex_homSpace_obj hA.1.kanComplex_level _ _)
      (kanComplex_homSpace_obj hW.1.kanComplex_level _ _)
      (kanComplex_homSpace_obj hA.1.kanComplex_level _ _)
      (kanComplex_homSpace_obj hB.1.kanComplex_level _ _)).2 hh'

/-- A fully faithful functor of complete spaces is injective on classes of objects. -/
theorem π₀_mk_eq_of_isFullyFaithful {a a' : A.Obj}
    (h : SSet.π₀.mk (objMap f a) = SSet.π₀.mk (objMap f a')) :
    SSet.π₀.mk a = SSet.π₀.mk a' := by
  obtain ⟨f', hf', hw⟩ := exists_corestriction f hA hB hf
  refine (hw _).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_fullSub_eq B _ ?_
  have e : ∀ b, objMap (fullSubι B _) (objMap f' b) = objMap f b :=
    fun b => congrArg (fun t => objMap t b) hf'
  exact (congrArg SSet.π₀.mk (e a)).trans (h.trans (congrArg SSet.π₀.mk (e a')).symm)

/-- Functors into the source of a fully faithful functor are equivalent as soon as their
composites with it are. -/
theorem injective_mapπ₀_postcomp_of_isFullyFaithful (M : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Injective (SSet.mapπ₀ (coherentNat.postcomp M f)) := by
  obtain ⟨f', hf', hw⟩ := exists_corestriction f hA hB hf
  intro a b h
  rw [← hf', coherentNat.postcomp_comp, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply] at h
  refine (Bridge.isWeakEquivalence_postcomp M hw (fun K => hA.2.1 K.unop)
    (kanComplex_fullSub (fun K => hB.2.1 K.unop) _)).bijective_mapπ₀.1 ?_
  refine (isWeakEquivalence_of_isIso (toObjectComponents M B
    {c | ∃ a : A.Obj, SSet.π₀.mk (objMap f a) = c})).bijective_mapπ₀.1 ?_
  refine Canon.injective_mapπ₀_componentsSubcomplex_ι _ ?_
  exact ((SSet.mapπ₀_comp_apply (f := toObjectComponents M B _) (g := Subfunctor.ι _)
    (x := SSet.mapπ₀ (coherentNat.postcomp M f') a)).symm.trans h).trans
      (SSet.mapπ₀_comp_apply (f := toObjectComponents M B _) (g := Subfunctor.ι _)
        (x := SSet.mapπ₀ (coherentNat.postcomp M f') b))

/-- **Lifting along fully faithful functors.** A functor all of whose objects lie in the essential
image lifts, up to homotopy. -/
theorem exists_lift_of_isFullyFaithful {M : NUpleSimplicialSpace.{u} (n + 1)}
    (φ : (coherentNat M B) _⦋0⦌)
    (h : ∀ m : M.Obj, ∃ a : A.Obj, SSet.π₀.mk (objMap f a) =
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1))) m).app (op ⦋0⦌) φ)) :
    ∃ ψ : (coherentNat M A) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.postcomp M f).app (op ⦋0⦌) ψ) = SSet.π₀.mk φ := by
  obtain ⟨f', hf', hw⟩ := exists_corestriction f hA hB hf
  have hφ : φ ∈ (componentsSubcomplex _ (objectComponents M B
      {c | ∃ a : A.Obj, SSet.π₀.mk (objMap f a) = c})).obj (op ⦋0⦌) :=
    mem_componentsSubcomplex_zero.2 fun m => by
      rw [SSet.mapπ₀_mk]
      exact h m
  obtain ⟨χ, hχ⟩ := exists_postcomp_fullSubι_eq φ hφ
  have kA : ∀ K, SSet.KanComplex (A.obj K) := fun K => hA.2.1 K.unop
  have kW := kanComplex_fullSub (fun K => hB.2.1 K.unop)
    {c | ∃ a : A.Obj, SSet.π₀.mk (objMap f a) = c}
  obtain ⟨q, hq⟩ :=
    (Bridge.isWeakEquivalence_postcomp M hw kA kW).bijective_mapπ₀.2 (SSet.π₀.mk χ)
  obtain ⟨ψ, rfl⟩ := SSet.π₀.mk_surjective q
  refine ⟨ψ, ?_⟩
  rw [SSet.mapπ₀_mk] at hq
  rw [← hf', coherentNat.postcomp_comp, NatTrans.comp_app_apply, ← hχ, ← SSet.mapπ₀_mk, hq,
    SSet.mapπ₀_mk]

end HigherFusion.Condensation
