import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.ExponentialCorner
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MarkedFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective

/-!
# The family of the collages over a base

For an adjunction of fibred diagrams over a base, the marked mixed powers by the collages of words
out of the two objects lie over the base, and restriction to the word of no letters is an
injective fibration and a levelwise weak equivalence.

## Main definitions

* `HigherFusion.AdjunctionOver.collageMember`, `HigherFusion.AdjunctionOver.collageFree`

## Main results

* `HigherFusion.AdjunctionOver.isInjectiveFibration_collageFree`
* `HigherFusion.AdjunctionOver.isLevelwiseWeakEquivalence_collageFree`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.Subcomplex (range homOfLE)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation WordCollage

/-- The inclusion of chosen components is an injective fibration. -/
theorem isInjectiveFibration_componentsι {n : ℕ} {Z : MultiSimplicialSpace.{0} n}
    (Q : ClosedComponents Z) : IsInjectiveFibration Q.ι := fun A A' i _ hw ↦
  ⟨fun {a b} sq ↦ by
    obtain ⟨w, hw'⟩ := Q.exists_comp_ι b fun k x ↦ by
      obtain ⟨d, hd⟩ := (hw k).bijective_mapπ₀.2 (SSet.π₀.mk x)
      obtain ⟨y, rfl⟩ := d.mk_surjective
      have h := congrArg (SSet.mapπ₀ (b.app k)) hd
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
      rw [← h, ← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← sq.w]
      exact π₀_mk_mem_of_componentsSubcomplex (Q.carrier k.unop) ((a.app k).app _ y)
    exact CommSq.HasLift.mk' ⟨w, (cancel_mono Q.ι).1 (by rw [Category.assoc, hw', sq.w]), hw'⟩⟩

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (hc : ∀ a, (innerColumn B a).IsCompleteSegalSpace)
  (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)

namespace AdjunctionOver

section Corner

variable {N : SSet.{0}} (L : N.Subcomplex) {P Q : N.Subcomplex}

include A h₀ h₁ in
/-- Restriction of mixed exponentials, compared over the base, is an injective fibration. -/
theorem isInjectiveFibration_mixedExpCorner (h : P ≤ Q) :
    IsInjectiveFibration (pullback.lift (mixedExpRestrict A.left.left L h)
      (mixedExpProj A.left.left E₁.hom L Q) (mixedExpRestrict_proj A.left.left E₁.hom L h) :
      mixedExp A.left.left L Q ⟶ pullback (mixedExpProj A.left.left E₁.hom L P)
        ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B)) := by
  have bic : SSet.Subcomplex.BicartSq (L ⊓ P) P (L ⊓ Q) (P ⊔ L ⊓ Q) :=
    { sup_eq := rfl
      inf_eq := le_antisymm (le_inf (inf_le_of_right_le inf_le_left) inf_le_left)
        (le_inf inf_le_right (inf_le_inf_left L h)) }
  have key := isInjectiveFibration_mixedCorner (F := A.left.left) h₀.fibration h₁.fibration
    (Over.w A.left) (isPushout_innerCylinderMap bic)
    (e := innerCylinderMap (homOfLE (sup_le h (inf_le_right : L ⊓ Q ≤ Q))))
    (c := innerCylinderMap (homOfLE h))
    (l' := innerCylinderMap (homOfLE (inf_le_right : L ⊓ Q ≤ Q)))
    (by rw [innerCylinderMap, innerCylinderMap, innerCylinderMap, ← Functor.map_comp,
        ← Functor.map_comp, SSet.Subcomplex.homOfLE_comp])
    (by rw [innerCylinderMap, innerCylinderMap, innerCylinderMap, ← Functor.map_comp,
        ← Functor.map_comp, SSet.Subcomplex.homOfLE_comp])
  exact key

end Corner

variable {N : SSet.{0}} (L₀ : N.Subcomplex)

theorem mixedExpLevelIso_base (k : MultiSimplex 2) (P : N.Subcomplex) :
    (mixedExpLevelIso A.left.left (L₀.preimage (𝟙 N)) k P).hom ≫
        (A.columnBase hB hc h₀ h₁ k).mixedMap (L₀.preimage (𝟙 N)) P ≫ pullback.snd _ _ =
      (mixedExpProj A.left.left E₁.hom (L₀.preimage (𝟙 N)) P).app (op k) ≫
        (expLevelIso B (P : SSet.{0}) k).hom :=
  (congrArg (_ ≫ ·) ((A.columnBase hB hc h₀ h₁ k).mixedMap_snd _ P)).trans
    (mixedExpLevelIso_proj A.left.left E₁.hom (L₀.preimage (𝟙 N)) k P)

/-- The exponential of the base at an index is the mixed maps into the powers of its column. -/
noncomputable def baseLevelIso (k : MultiSimplex 2) (L P : N.Subcomplex) :
    (diagramExp (innerCylinder (P : SSet.{0})) B).obj (op k) ≅
      mixedMaps (baseAdj hB hc k).left L P :=
  expLevelIso B (P : SSet.{0}) k ≪≫ (asIso (pullback.snd _ _)).symm

theorem baseLevelIso_hom_snd (k : MultiSimplex 2) (L P : N.Subcomplex) :
    (baseLevelIso hB hc k L P).hom ≫ pullback.snd _ _ = (expLevelIso B (P : SSet.{0}) k).hom := by
  rw [baseLevelIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

theorem mixedExpLevelIso_mixedMap (k : MultiSimplex 2) (P : N.Subcomplex) :
    (mixedExpLevelIso A.left.left (L₀.preimage (𝟙 N)) k P).hom ≫
        (A.columnBase hB hc h₀ h₁ k).mixedMap (L₀.preimage (𝟙 N)) P =
      (mixedExpProj A.left.left E₁.hom (L₀.preimage (𝟙 N)) P).app (op k) ≫
        (baseLevelIso hB hc k (L₀.preimage (𝟙 N)) P).hom := by
  refine (cancel_mono (pullback.snd _ _)).1 ?_
  exact ((Category.assoc _ _ _).trans (A.mixedExpLevelIso_base hB hc h₀ h₁ L₀ k P)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (baseLevelIso_hom_snd hB hc k (L₀.preimage (𝟙 N)) P))).symm

theorem baseLevelIso_restrict (k : MultiSimplex 2) (L : N.Subcomplex) {P Q : N.Subcomplex}
    (h : P ≤ Q) :
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B).app (op k) ≫
        (baseLevelIso hB hc k L P).hom =
      (baseLevelIso hB hc k L Q).hom ≫ mixedRestrict (baseAdj hB hc k).left L h := by
  refine (cancel_mono (pullback.snd _ _)).1 ?_
  rw [Category.assoc, Category.assoc, baseLevelIso_hom_snd, mixedRestrict_snd, ← Category.assoc
    (baseLevelIso hB hc k L Q).hom, baseLevelIso_hom_snd]
  exact expLevelIso_pre _

/-- Restriction of mixed maps of the columns over those of the base is a fibration. -/
theorem fibration_columnCorner (k : MultiSimplex 2) {P Q : N.Subcomplex} (h : P ≤ Q) :
    Fibration (A.columnCorner hB hc h₀ h₁ L₀ k h) := by
  let L := L₀.preimage (𝟙 N)
  let F := A.left.left
  let Φ : mixedExp F L Q ⟶ pullback (mixedExpProj F E₁.hom L P)
      ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B) :=
    pullback.lift (mixedExpRestrict F L h) (mixedExpProj F E₁.hom L Q)
      (mixedExpRestrict_proj F E₁.hom L h)
  have : Fibration (Φ.app (op k)) :=
    (A.isInjectiveFibration_mixedExpCorner h₀ h₁ L h).fibration_app (op k)
  have hd := ((IsPullback.of_hasPullback (mixedExpProj F E₁.hom L P)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B)).map
      ((evaluation _ _).obj (op k))).of_iso (Iso.refl _) (mixedExpLevelIso F L k P)
    (baseLevelIso hB hc k L Q) (baseLevelIso hB hc k L P) (Category.id_comp _).symm
    (Category.id_comp _).symm (A.mixedExpLevelIso_mixedMap hB hc h₀ h₁ L₀ k P).symm
    (baseLevelIso_restrict hB hc k L h)
  have e : (mixedExpLevelIso F L k Q).inv ≫ Φ.app (op k) ≫ hd.isoPullback.hom =
      A.columnCorner hB hc h₀ h₁ L₀ k h := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd.isoPullback_hom_fst).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _))).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app
          (pullback.lift_fst _ _ _) (op k)))).trans ?_)
      exact mixedExpLevelIso_restrict F L k h
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd.isoPullback_hom_snd).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _))).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app
          (pullback.lift_snd _ _ _) (op k)))).trans ?_)
      exact (A.mixedExpLevelIso_mixedMap hB hc h₀ h₁ L₀ k Q).symm
  rw [← e]
  refine (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.RespectsIso.precomp _ (mixedExpLevelIso F L k Q).inv _
      (MorphismProperty.RespectsIso.postcomp _ hd.isoPullback.hom (Φ.app (op k)) ?_))
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 this

variable (M U : Set (N _⦋1⦌))

/-- Restriction of a marked part is an injective fibration. -/
theorem isInjectiveFibration_markedPart_restrict {P Q : N.Subcomplex} (h : P ≤ Q) :
    IsInjectiveFibration ((A.markedPart hB h₀ h₁ L₀ M U Q).ι ≫
      mixedPowerRestrict A.left.left E₁.hom (L₀.preimage (𝟙 N)) h) :=
  (isInjectiveFibration_componentsι _).comp
    ((A.isInjectiveFibration_mixedExpCorner h₀ h₁ (L₀.preimage (𝟙 N)) h).of_isPullback
      (isPullback_mixedPowerRestrict A.left.left E₁.hom (L₀.preimage (𝟙 N)) h))

/-- The member of a family given by the collage of the words out of one of the objects. -/
noncomputable def collageMember (s : Bool) : Over B :=
  Over.mk ((A.markedPart hB h₀ h₁ (leftWords s) (unitEdges s) (counitEdges s) ⊤).ι ≫
    pullback.snd _ _)

/-- Restriction of the member to the word of no letters. -/
noncomputable def collageFree (s : Bool) :
    (A.collageMember hB h₀ h₁ s).left ⟶ mixedPower A.left.left E₁.hom
      ((leftWords s).preimage (𝟙 (nerve (WordCollage s)))) (freeSubcomplex s) :=
  (A.markedPart hB h₀ h₁ (leftWords s) (unitEdges s) (counitEdges s) ⊤).ι ≫
    mixedPowerRestrict A.left.left E₁.hom _ le_top

theorem collageFree_snd (s : Bool) :
    A.collageFree hB h₀ h₁ s ≫ pullback.snd _ _ = (A.collageMember hB h₀ h₁ s).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (mixedPowerRestrict_snd _ _ _ _))

theorem isInjectiveFibration_collageFree (s : Bool) :
    IsInjectiveFibration (A.collageFree hB h₀ h₁ s) :=
  A.isInjectiveFibration_markedPart_restrict hB h₀ h₁ _ _ _ le_top

/-- No marked edge lies in the word of no letters. -/
theorem notMem_marked_free (s : Bool) (f : Δ[1] ⟶ nerve (WordCollage s))
    (hf : range f ≤ freeSubcomplex s) :
    SSet.yonedaEquiv (f ≫ 𝟙 (nerve (WordCollage s))) ∉ unitEdges s ∪ counitEdges s := by
  rw [Category.comp_id]
  rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff] at hf
  have h : ∀ {X Y : WordCollage s}, X = WordCollage.free s → Y = WordCollage.free s →
      X.right = false → Y.right = true → False := by
    rintro _ _ rfl rfl hX hY
    exact Bool.false_ne_true (hX.symm.trans hY)
  rintro (hu | hu)
  · exact h (hf 0) (hf 1) hu.left hu.right
  · exact h (hf 0) (hf 1) hu.left hu.right

include hc in
/-- **Restriction of a member to the word of no letters is a levelwise weak equivalence.** -/
theorem isLevelwiseWeakEquivalence_collageFree (s : Bool) :
    IsLevelwiseWeakEquivalence (A.collageFree hB h₀ h₁ s) := fun k ↦
  Canon.IsWeakEquivalence.of_rlp (A.rlp_markedPart_restrict hB hc h₀ h₁ (leftWords s) (unitEdges s)
    (counitEdges s) k.unop (notMem_marked_free s) (rlp_collageExtension s)
    (A.fibration_columnCorner hB hc h₀ h₁ (leftWords s) k.unop le_top))

end AdjunctionOver

end HigherFusion
