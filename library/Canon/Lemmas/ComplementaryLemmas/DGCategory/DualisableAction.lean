import Canon.Lemmas.ComplementaryLemmas.DGCategory.Duals
import Canon.Lemmas.FurtherTheory.LeftTensored.BaseChange

/-!
# Modules as modules over the dualisable objects

A module over a symmetric monoidal infinity-category `V` is a module over the dualisable objects of
`V` too, with the same underlying infinity-category.

See more: Lurie, *Higher algebra*, Section 4.2.3.

## Main definitions and results

* `ComplementaryLemmas.DGCategory.dualAction`: the action of the dualisable objects on a module.
* `ComplementaryLemmas.DGCategory.isLeftTensored_dualAction`
* `ComplementaryLemmas.DGCategory.isEquivalence_dualUnderlying`
* `ComplementaryLemmas.DGCategory.exists_isLinearFunctor_dualAction`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators
open FurtherTheorems.PerfectStacks

namespace ComplementaryLemmas.DGCategory

/-- The preimage of a subcomplex is a base change. -/
theorem isPullback_preimage {X Y : SSet.{u}} (A : X.Subcomplex) (f : Y ⟶ X) :
    IsPullback (A.preimage f).ι (A.fromPreimage f) f A.ι :=
  ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => Subcomplex.lift c.fst (by
      rintro n _ ⟨x, rfl⟩
      have h := congrArg (fun φ => φ.app n x) c.condition
      exact (congrArg (fun y => y ∈ A.obj n) h).mpr (c.snd.app n x).2))
    (fun c => Subcomplex.lift_ι _ _)
    (fun c => (cancel_mono A.ι).1 c.condition)
    (fun c m h _ => (cancel_mono (A.preimage f).ι).1 (h.trans (Subcomplex.lift_ι _ _).symm))⟩⟩

/-- A base change of a base change along a further map of bases. -/
theorem isPullback_pullbackMap {X' X S T : SSet.{u}} (i : X' ⟶ X) (f : X ⟶ S) (g : T ⟶ S) :
    IsPullback (pullback.map (i ≫ f) g f g i (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (i ≫ f) g) (pullback.fst f g) i := by
  refine IsPullback.of_right (h₁₂ := pullback.snd f g) (v₁₃ := g) (h₂₂ := f) ?_
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f g).flip
  rw [pullback.map, pullback.lift_snd, Category.comp_id]
  exact (IsPullback.of_hasPullback (i ≫ f) g).flip

/-- **Linear functors restrict along monoidal functors.**  A functor between base changes that
covers a linear functor is linear. -/
theorem isLinearFunctor_of_isPullback {A B M N M' N' : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B} {s : M ⟶ B} {s' : N ⟶ B} {r : M' ⟶ A} {r' : N' ⟶ A}
    {t : M' ⟶ M} {t' : N' ⟶ N} {F : M ⟶ N} {F' : M' ⟶ N'} (hp : IsDeltaMonoidal 1 p)
    (hs : IsLeftTensored q s) (hs' : IsLeftTensored q s') (hf : IsMonoidalFunctor p q f)
    (sq : IsPullback t r s f) (sq' : IsPullback t' r' s' f) (hF : IsLinearFunctor q s s' F)
    (ht : F' ≫ t' = t ≫ F) (hr : F' ≫ r' = r) : IsLinearFunctor p r r' F' := by
  have hA := hp.isCoCartesianFibration
  obtain ⟨-, hc⟩ := FurtherTheory.LeftTensored.isCoCartesianEdge_components hA hs hf sq
  refine ⟨hr, fun e he => ?_⟩
  obtain ⟨h₁, h₂⟩ := hc e he
  have := hs'.isIsofibration.2.2.1
  exact isCoCartesianEdge_fibreProduct (qY := s' ≫ q) (qZ := q) sq' rfl
    hs'.isDeltaMonoidal.isCoCartesianFibration.1 hs'.isCoCartesianEdge_map
    ((congrArg (fun φ : M' ⟶ N => IsCoCartesianEdge (s' ≫ q) (φ.app _ e)) ht).mpr (hF.2 _ h₂))
    ((congrArg (fun φ : M' ⟶ A => IsCoCartesianEdge p (φ.app _ e)) hr).mpr h₁)

variable (V : SymmetricMonoidalInfinityCategory.{u})

/-- The subcomplex of the families of dualisable objects. -/
noncomputable abbrev duals : V.total.Subcomplex :=
  InfinityCat.fullSubcomplex V.total (dualisableFamilies V)

/-- The inclusion of the dualisable objects, on the monoidal infinity-categories underlying the
symmetric monoidal ones. -/
noncomputable def inclusion :
    associativeMonoidalTotal (dualisables V).proj ⟶ associativeMonoidalTotal V.proj :=
  pullback.map _ _ _ _ (duals V).ι (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The inclusion of the dualisable objects is a monoidal functor. -/
theorem isMonoidalFunctor_inclusion : IsMonoidalFunctor (associativeMonoidal (dualisables V).proj)
    (associativeMonoidal V.proj) (inclusion V) := by
  refine ⟨(pullback.lift_snd _ _ _).trans (Category.comp_id _), fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have h := (isSymMonFunctor_dualisables_ι V).2 _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (dualisables V).isSymmetricMonoidal.isCoCartesianFibration
      (IsPullback.of_hasPullback (dualisables V).proj (NDelta.cut 1)) e).2 he)
  exact (congrArg (fun φ : associativeMonoidalTotal (dualisables V).proj ⟶ V.total =>
    IsCoCartesianEdge V.proj (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr h

section Module

variable {V} {M N : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V.total}
  {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V.total}

/-- The families of dualisable objects together with an object of a module. -/
noncomputable abbrev dualFamilies (r : M ⟶ V.total) : M.Subcomplex :=
  (duals V).preimage r

/-- The action of the dualisable objects on a module, on the monoidal infinity-categories. -/
noncomputable abbrev dualAction (h : r ≫ V.proj = s ≫ NMarked.collapse) :
    commutativeModuleRestriction ((dualFamilies r).ι ≫ s) ⟶
      associativeMonoidalTotal (dualisables V).proj :=
  commutativeModuleRestrictionToMonoidal (dualisables V).proj ((dualFamilies r).ι ≫ s)
    ((duals V).fromPreimage r) (by rw [Category.assoc, ← h]; rfl)

/-- The inclusion of the families of dualisable objects, after restriction along the cut functor. -/
noncomputable abbrev dualInclusion (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V.total) :
    commutativeModuleRestriction ((dualFamilies r).ι ≫ s) ⟶ commutativeModuleRestriction s :=
  pullback.map _ _ _ _ (dualFamilies r).ι (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The action of the dualisable objects is a base change of the action of all objects. -/
theorem isPullback_dualInclusion (h : r ≫ V.proj = s ≫ NMarked.collapse) :
    IsPullback (dualInclusion s r) (dualAction h)
      (commutativeModuleRestrictionToMonoidal V.proj s r h) (inclusion V) := by
  refine IsPullback.of_bot (v₂₁ := pullback.fst _ _) (v₂₂ := pullback.fst _ _)
    (h₃₁ := (duals V).ι) ?_ ?_ (isPullback_pullbackMap (duals V).ι V.proj (NDelta.cut.{u} 1))
  · rw [dualAction, commutativeModuleRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
      pullback.lift_fst, pullback.lift_fst]
    exact (isPullback_pullbackMap (dualFamilies r).ι s NMarked.cut.{u}).paste_vert
      (isPullback_preimage (duals V) r)
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, commutativeModuleRestrictionToMonoidal, inclusion,
        pullback.map, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
        dualAction, commutativeModuleRestrictionToMonoidal, pullback.lift_fst_assoc, Category.assoc,
        Category.assoc]
      rfl
    · rw [Category.assoc, Category.assoc, commutativeModuleRestrictionToMonoidal, inclusion,
        pullback.map, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd,
        dualAction, commutativeModuleRestrictionToMonoidal, pullback.lift_snd_assoc]

/-- **A module is left tensored over the dualisable objects.** -/
theorem isLeftTensored_dualAction (h : IsCommutativeModule V.proj s r) :
    IsLeftTensored (associativeMonoidal (dualisables V).proj) (dualAction h.comp_eq) :=
  have := (dualisables V).isSymmetricMonoidal
  FurtherTheory.LeftTensored.isLeftTensored_of_isPullback
    (isDeltaMonoidal_associativeMonoidal _) h.isLeftTensored (isMonoidalFunctor_inclusion V)
    (isPullback_dualInclusion h.comp_eq)

/-- The underlying infinity-category of the action of the dualisable objects maps to that of the
action of all objects. -/
noncomputable abbrev dualUnderlying (h : IsCommutativeModule V.proj s r) :
    (tensoredUnderlying (associativeMonoidal (dualisables V).proj) (dualAction h.comp_eq) :
      SSet.{u}) ⟶ tensoredUnderlying (associativeMonoidal V.proj)
        (commutativeModuleRestrictionToMonoidal V.proj s r h.comp_eq) :=
  fibreMap (dualInclusion s r) (FurtherTheory.LeftTensored.comp_eq_of_isPullback
    (isMonoidalFunctor_inclusion V).1 (isPullback_dualInclusion h.comp_eq)) _

/-- **The dualisable objects act on the same underlying infinity-category.** -/
theorem isEquivalence_dualUnderlying (h : IsCommutativeModule V.proj s r) :
    IsEquivalence (dualUnderlying h) :=
  have := (dualisables V).isSymmetricMonoidal
  FurtherTheory.LeftTensored.isEquivalence_underlying_of_isPullback
    (isDeltaMonoidal_associativeMonoidal _) h.isLeftTensored (isMonoidalFunctor_inclusion V).1
    (isPullback_dualInclusion h.comp_eq)

/-- **Linear functors are linear over the dualisable objects.** -/
theorem exists_isLinearFunctor_dualAction (hM : IsCommutativeModule V.proj s r)
    (hN : IsCommutativeModule V.proj s' r')
    {F : commutativeModuleRestriction s ⟶ commutativeModuleRestriction s'}
    (hF : IsLinearFunctor (associativeMonoidal V.proj)
      (commutativeModuleRestrictionToMonoidal V.proj s r hM.comp_eq)
      (commutativeModuleRestrictionToMonoidal V.proj s' r' hN.comp_eq) F) :
    ∃ (F' : commutativeModuleRestriction ((dualFamilies r).ι ≫ s) ⟶
        commutativeModuleRestriction ((dualFamilies r').ι ≫ s'))
      (hF' : IsLinearFunctor (associativeMonoidal (dualisables V).proj) (dualAction hM.comp_eq)
        (dualAction hN.comp_eq) F'),
      hF'.underlying ≫ dualUnderlying hN = dualUnderlying hM ≫ hF.underlying := by
  have := (dualisables V).isSymmetricMonoidal
  have sM := isPullback_dualInclusion hM.comp_eq
  have sN := isPullback_dualInclusion hN.comp_eq
  have w : (dualInclusion s r ≫ F) ≫
      commutativeModuleRestrictionToMonoidal V.proj s' r' hN.comp_eq =
        dualAction hM.comp_eq ≫ inclusion V := by
    rw [Category.assoc, hF.1, sM.w]
  have h₁ := sN.lift_fst _ _ w
  refine ⟨sN.lift _ _ w, isLinearFunctor_of_isPullback (isDeltaMonoidal_associativeMonoidal _)
    hM.isLeftTensored hN.isLeftTensored (isMonoidalFunctor_inclusion V) sM sN hF h₁
    (sN.lift_snd _ _ w), ?_⟩
  rw [← cancel_mono (tensoredUnderlying (associativeMonoidal V.proj) _).ι]
  exact congrArg ((tensoredUnderlying (associativeMonoidal (dualisables V).proj) _).ι ≫ ·) h₁

end Module

end ComplementaryLemmas.DGCategory
