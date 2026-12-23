import Canon.Lemmas.ComplementaryLemmas.Spectral.SectionSpace
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnderlyingFunctor

/-!
# Base change of functors with values in commutative monoids

A functor `Q → CMon` restricted along `Q' → Q` is a functor `Q' → CMon`.

## Main results

* `ComplementaryLemmas.isPullback_sectionChange`: base change of spaces of sections.
* `ComplementaryLemmas.isCMonValued_of_isPullback`, `ComplementaryLemmas.isCMonValued_restrictCMon`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {Q Q' T T' K K' Z : SSet.{u}} {X : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {X' : T' ⟶ Q' ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)} {G : Q' ⟶ Q} {j : T' ⟶ T}

/-- The sections of a base change, as sections. -/
def sectionChange (w : j ≫ X = X' ≫ G ▷ _) (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) :
    sectionSpace X' c ⟶ sectionSpace X c :=
  sectionMap (sectionSpaceProj X' c ≫ G) (sectionFamily (𝟙 _) ≫ j) (by
    rw [Category.assoc, w, ← Category.assoc, sectionFamily_comp, Category.id_comp,
      lift_whiskerRight, Category.assoc])

/-- The sections of a base change keep their parameter. -/
theorem sectionChange_proj (w : j ≫ X = X' ≫ G ▷ _)
    (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) :
    sectionChange w c ≫ sectionSpaceProj X c = sectionSpaceProj X' c ≫ G :=
  sectionMap_proj _ _ _

/-- The family of sections given by sections of a base change. -/
theorem sectionFamily_sectionChange (w : j ≫ X = X' ≫ G ▷ _)
    (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) (f : Z ⟶ sectionSpace X' c) :
    sectionFamily (f ≫ sectionChange w c) = sectionFamily f ≫ j := by
  rw [sectionFamily_precomp, sectionChange, sectionFamily_sectionMap, ← Category.assoc,
    ← sectionFamily_precomp, Category.comp_id]

/-- Base change and restriction of sections commute. -/
theorem sectionRestrict_sectionChange (w : j ≫ X = X' ≫ G ▷ _) (i : K' ⟶ K)
    (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) :
    sectionRestrict X' i c ≫ sectionChange w (i ≫ c) =
      sectionChange w c ≫ sectionRestrict X i c := by
  have h {T Q : SSet.{u}} (X : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)) :
      sectionRestrict X i c ≫ sectionSpaceProj X (i ≫ c) = sectionSpaceProj X c :=
    pullback.lift_snd _ _ _
  refine sectionSpace_hom_ext ?_ ?_
  · rw [sectionFamily_sectionChange, sectionFamily_restrict, ← Category.id_comp (sectionChange w c),
      sectionFamily_sectionChange, ← Category.assoc, ← sectionFamily_restrict, Category.id_comp]
  · rw [Category.assoc, Category.assoc, sectionChange_proj, reassoc_of% h X', h X,
      sectionChange_proj]

/-- The sections of a base change are the base change of the sections. -/
theorem isPullback_sectionChange (hj : IsPullback j X' X (G ▷ _))
    (c : K ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)) :
    IsPullback (sectionChange hj.w c) (sectionSpaceProj X' c) (sectionSpaceProj X c) G := by
  refine ⟨⟨sectionChange_proj _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => sectionMap s.snd
    (hj.lift (sectionFamily s.fst) (lift (snd _ _ ≫ s.snd) (fst _ _ ≫ c)) ?_)
      (hj.lift_snd _ _ _)) (fun s => ?_) (fun s => sectionMap_proj _ _ _)
      fun s m h₁ h₂ => ?_⟩⟩
  · rw [sectionFamily_comp, s.condition, lift_whiskerRight, Category.assoc]
  · refine sectionSpace_hom_ext ?_ ?_
    · rw [sectionFamily_sectionChange, sectionFamily_sectionMap, hj.lift_fst]
    · rw [Category.assoc, sectionChange_proj, ← Category.assoc, sectionMap_proj, s.condition]
  · refine sectionSpace_hom_ext (hj.hom_ext ?_ ?_) (h₂.trans (sectionMap_proj _ _ _).symm)
    · rw [sectionFamily_sectionMap, hj.lift_fst, ← sectionFamily_sectionChange hj.w, h₁]
    · rw [sectionFamily_sectionMap, hj.lift_snd, sectionFamily_comp, h₂]

/-- **A base change of a functor with values in commutative monoids is one.** -/
theorem isCMonValued_of_isPullback (hj : IsPullback j X' X (G ▷ _)) (hX : IsCMonValued X) :
    IsCMonValued X' := by
  refine ⟨MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hj hX.1, fun n => ?_⟩
  have h := isPullback_sectionChange hj (segalLegs n ≫ segalConeNerve n)
  have e : sectionRestrict X' (segalLegs n) (segalConeNerve n) =
      h.lift (sectionChange hj.w _ ≫ sectionRestrict X _ _) (sectionSpaceProj X' _)
        (by rw [Category.assoc, (hX.2 n).1, sectionChange_proj]) := by
    refine h.hom_ext ?_ ?_
    · rw [h.lift_fst, sectionRestrict_sectionChange]
    · exact (pullback.lift_snd _ _ _).trans (h.lift_snd _ _ _).symm
  exact e ▸ isFiberHomotopyEquiv_of_isPullback (hX.2 n) (isPullback_sectionChange hj _) h

/-- The restriction of a functor with values in commutative monoids is one. -/
theorem isCMonValued_restrictCMon (G : Q' ⟶ Q) (hX : IsCMonValued X) :
    IsCMonValued (restrictCMon G X) :=
  isCMonValued_of_isPullback (IsPullback.of_hasPullback _ _) hX

end ComplementaryLemmas

end
