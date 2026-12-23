import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Maps out of a simplicial set over a map of Segal spaces

For a map of simplicial spaces and a subcomplex of left simplices, a mixed map out of a subcomplex
consists of a map into the target and a lift of its left part to the source. Restriction of mixed
maps is a fibration, and it is trivial as soon as restriction of both parts is.

## Main definitions

* `HigherFusion.mixedMaps`, `HigherFusion.mixedRestrict`

## Main results

* `HigherFusion.rlp_mixedRestrict`
* `HigherFusion.isPullback_mixedRestrict`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.Subcomplex (homOfLE)
open HigherFusion.Condensation (postcomp_precomp)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁) {K : SSet.{0}} (L : K.Subcomplex)

/-- The space of mixed maps out of a subcomplex: maps into the target with a lift on the left
part. -/
noncomputable abbrev mixedMaps (A : K.Subcomplex) : SSet.{0} :=
  pullback (mapSpace.postcomp (discreteSpace ((L ⊓ A : K.Subcomplex) : SSet.{0})) F)
    (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ A ≤ A))) C₁)

variable {A B C : K.Subcomplex}

/-- Restriction along nested subcomplexes of a discrete space composes. -/
theorem precomp_homOfLE_comp (X : SimplicialSpace.{0}) {A B C : K.Subcomplex} (h : A ≤ B)
    (h' : B ≤ C) :
    mapSpace.precomp (discreteSpaceMap (homOfLE h')) X ≫
        mapSpace.precomp (discreteSpaceMap (homOfLE h)) X =
      mapSpace.precomp (discreteSpaceMap (homOfLE (h.trans h'))) X := by
  rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp, SSet.Subcomplex.homOfLE_comp]

/-- Restriction of mixed maps. -/
noncomputable def mixedRestrict (h : A ≤ B) : mixedMaps F L B ⟶ mixedMaps F L A :=
  pullback.map _ _ _ _
    (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L h))) C₀)
    (mapSpace.precomp (discreteSpaceMap (homOfLE h)) C₁)
    (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L h))) C₁)
    (postcomp_precomp _ _)
    ((precomp_homOfLE_comp C₁ _ _).trans (precomp_homOfLE_comp C₁ _ _).symm)

@[reassoc (attr := simp)]
theorem mixedRestrict_fst (h : A ≤ B) : mixedRestrict F L h ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L h))) C₀ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mixedRestrict_snd (h : A ≤ B) : mixedRestrict F L h ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ mapSpace.precomp (discreteSpaceMap (homOfLE h)) C₁ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem mixedRestrict_comp (h : A ≤ B) (h' : B ≤ C) :
    mixedRestrict F L h' ≫ mixedRestrict F L h = mixedRestrict F L (h.trans h') :=
  pullback.hom_ext (by simp [precomp_homOfLE_comp]) (by simp [precomp_homOfLE_comp])

/-- Restriction of mixed maps lifts against a map when restriction of the lift does, and
restriction of the map does from the union with the left part. -/
theorem rlp_mixedRestrict {W : MorphismProperty SSet.{0}} (h : A ≤ B)
    (h₀ : W.rlp (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L h))) C₀))
    (h₁ : W.rlp (mapSpace.precomp
      (discreteSpaceMap (homOfLE (sup_le h (inf_le_right : L ⊓ B ≤ B)))) C₁)) :
    W.rlp (mixedRestrict F L h) := by
  intro U V i hi
  have := h₀ i hi
  have := h₁ i hi
  have bic : SSet.Subcomplex.BicartSq (L ⊓ A) A (L ⊓ B) (A ⊔ L ⊓ B) :=
    { sup_eq := rfl
      inf_eq := le_antisymm (le_inf (inf_le_of_right_le inf_le_left) inf_le_left)
        (le_inf inf_le_right (inf_le_inf_left L h)) }
  have pb := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap bic.isPushout) C₁
  refine ⟨fun {u v} sq ↦ ?_⟩
  have sq₀ : CommSq (u ≫ pullback.fst _ _) i
      (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L h))) C₀)
      (v ≫ pullback.fst _ _) :=
    ⟨by rw [Category.assoc, ← mixedRestrict_fst F L h, sq.w_assoc]⟩
  let y := sq₀.lift ≫ mapSpace.postcomp _ F
  have hy : (v ≫ pullback.snd _ _) ≫
      mapSpace.precomp (discreteSpaceMap (homOfLE bic.le₁₂)) C₁ =
        y ≫ mapSpace.precomp (discreteSpaceMap (homOfLE bic.le₁₃)) C₁ := by
    refine (Category.assoc _ _ _).trans (((congrArg (v ≫ ·) pullback.condition.symm).trans
      (Category.assoc _ _ _).symm).trans ?_)
    rw [← sq₀.fac_right, Category.assoc, Category.assoc, ← postcomp_precomp]
  have sq₁ : CommSq (u ≫ pullback.snd _ _) i
      (mapSpace.precomp (discreteSpaceMap (homOfLE (sup_le h (inf_le_right : L ⊓ B ≤ B)))) C₁)
      (pb.lift (v ≫ pullback.snd _ _) y hy) := by
    refine ⟨pb.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, IsPullback.lift_fst, precomp_homOfLE_comp]
      rw [← mixedRestrict_snd F L h, sq.w_assoc]
    · simp only [Category.assoc, IsPullback.lift_snd, precomp_homOfLE_comp, y]
      rw [sq₀.fac_left_assoc, ← pullback.condition, Category.assoc]
  have hl : sq₁.lift ≫ mapSpace.precomp
      (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ B ≤ B))) C₁ = y :=
    (congrArg (sq₁.lift ≫ ·) (precomp_homOfLE_comp C₁ (le_sup_right : L ⊓ B ≤ A ⊔ L ⊓ B)
      (sup_le h inf_le_right)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq₁.fac_right).trans
          (pb.lift_snd _ _ _)))
  refine CommSq.HasLift.mk' ⟨pullback.lift sq₀.lift sq₁.lift hl.symm,
    pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    exact sq₀.fac_left
  · rw [Category.assoc, pullback.lift_snd]
    exact sq₁.fac_left
  · rw [Category.assoc, mixedRestrict_fst, pullback.lift_fst_assoc]
    exact sq₀.fac_right
  · rw [Category.assoc, mixedRestrict_snd, pullback.lift_snd_assoc,
      ← precomp_homOfLE_comp C₁ (le_sup_left : A ≤ A ⊔ L ⊓ B) (sup_le h inf_le_right),
      ← Category.assoc, sq₁.fac_right]
    exact pb.lift_fst _ _ _

variable {F L} (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include hF₀ hF₁

/-- Restriction of mixed maps is a Kan fibration. -/
theorem fibration_mixedRestrict (h : A ≤ B) : Fibration (mixedRestrict F L h) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (rlp_mixedRestrict F L h
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (hF₀ _ inferInstance))
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (hF₁ _ inferInstance)))

/-- The spaces of mixed maps are Kan complexes. -/
theorem kanComplex_mixedMaps (A : K.Subcomplex) : SSet.KanComplex (mixedMaps F L A) := by
  have := hF₁ (homOfLE (inf_le_right : L ⊓ A ≤ A)) inferInstance
  have : Fibration (pullback.fst (mapSpace.postcomp (discreteSpace ((L ⊓ A : K.Subcomplex) :
      SSet.{0})) F) (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ A ≤ A)))
        C₁)) := fibration_pullback_fst _ _
  have := hF₀.kanComplex_mapSpace ((L ⊓ A : K.Subcomplex) : SSet.{0})
  exact isFibrant_of_fibration (pullback.fst (mapSpace.postcomp (discreteSpace
    ((L ⊓ A : K.Subcomplex) : SSet.{0})) F) (mapSpace.precomp
      (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ A ≤ A))) C₁))

omit hF₀ hF₁

variable (F L) in
/-- Mixed maps out of a union are pairs agreeing on the intersection. -/
theorem isPullback_mixedRestrict (A C : K.Subcomplex) :
    IsPullback (mixedRestrict F L (le_sup_left : A ≤ A ⊔ C))
      (mixedRestrict F L (le_sup_right : C ≤ A ⊔ C))
      (mixedRestrict F L (inf_le_left : A ⊓ C ≤ A))
      (mixedRestrict F L (inf_le_right : A ⊓ C ≤ C)) := by
  have bic : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C) := ⟨rfl, rfl⟩
  have bicL : SSet.Subcomplex.BicartSq (L ⊓ (A ⊓ C)) (L ⊓ A) (L ⊓ C) (L ⊓ (A ⊔ C)) :=
    { sup_eq := by
        ext d x
        exact and_or_left.symm
      inf_eq := (inf_inf_distrib_left L A C).symm }
  have p₀ := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap bicL.isPushout) C₀
  have p₁ := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap bic.isPushout) C₁
  have p := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap bicL.isPushout) C₁
  refine ⟨⟨(mixedRestrict_comp F L _ _).trans (mixedRestrict_comp F L _ _).symm⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift
        (p₀.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _) ?_)
        (p₁.lift (s.fst ≫ pullback.snd _ _) (s.snd ≫ pullback.snd _ _) ?_) ?_)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm hm' ↦ ?_)⟩⟩
  · simpa using s.condition =≫ pullback.fst _ _
  · simpa using s.condition =≫ pullback.snd _ _
  · have key : ∀ {D : K.Subcomplex} (hD : D ≤ A ⊔ C) (z₀ : s.pt ⟶ _) (z₁ : s.pt ⟶ _)
        (t : s.pt ⟶ mixedMaps F L D),
        z₀ ≫ mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L hD))) C₀ =
          t ≫ pullback.fst _ _ →
        z₁ ≫ mapSpace.precomp (discreteSpaceMap (homOfLE hD)) C₁ = t ≫ pullback.snd _ _ →
        (z₀ ≫ mapSpace.postcomp _ F) ≫
            mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L hD))) C₁ =
          (z₁ ≫ mapSpace.precomp
              (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ (A ⊔ C) ≤ A ⊔ C))) C₁) ≫
            mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L hD))) C₁ := by
      intro D hD z₀ z₁ t e₀ e₁
      have l₁ : (z₀ ≫ mapSpace.postcomp _ F) ≫
          mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_inf_left L hD))) C₁ =
            t ≫ pullback.fst _ _ ≫ mapSpace.postcomp _ F :=
        (Category.assoc _ _ _).trans ((congrArg (z₀ ≫ ·) (postcomp_precomp F _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₀).trans (Category.assoc _ _ _))))
      have l₂ : (z₁ ≫ mapSpace.precomp (discreteSpaceMap (homOfLE hD)) C₁) ≫
          mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ D ≤ D))) C₁ =
            t ≫ pullback.fst _ _ ≫ mapSpace.postcomp _ F :=
        ((congrArg (· ≫ _) e₁).trans (Category.assoc _ _ _)).trans
          (congrArg (t ≫ ·) pullback.condition.symm)
      refine l₁.trans (l₂.symm.trans ((Category.assoc _ _ _).trans (Eq.trans ?_
        (Category.assoc _ _ _).symm)))
      exact congrArg (z₁ ≫ ·)
        ((precomp_homOfLE_comp C₁ _ _).trans (precomp_homOfLE_comp C₁ _ _).symm)
    exact p.hom_ext
      (key (le_sup_left : A ≤ A ⊔ C) _ _ s.fst (p₀.lift_fst _ _ _) (p₁.lift_fst _ _ _))
      (key (le_sup_right : C ≤ A ⊔ C) _ _ s.snd (p₀.lift_snd _ _ _) (p₁.lift_snd _ _ _))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedRestrict_fst F L _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
          (p₀.lift_fst _ _ _))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedRestrict_snd F L _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          (p₁.lift_fst _ _ _))))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedRestrict_fst F L _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
          (p₀.lift_snd _ _ _))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mixedRestrict_snd F L _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          (p₁.lift_snd _ _ _))))
  · refine pullback.hom_ext (p₀.hom_ext ?_ ?_) (p₁.hom_ext ?_ ?_)
    · rw [pullback.lift_fst, IsPullback.lift_fst, Category.assoc,
        ← mixedRestrict_fst F L (le_sup_left : A ≤ A ⊔ C), reassoc_of% hm]
    · rw [pullback.lift_fst, IsPullback.lift_snd, Category.assoc,
        ← mixedRestrict_fst F L (le_sup_right : C ≤ A ⊔ C), reassoc_of% hm']
    · rw [pullback.lift_snd, IsPullback.lift_fst, Category.assoc,
        ← mixedRestrict_snd F L (le_sup_left : A ≤ A ⊔ C), reassoc_of% hm]
    · rw [pullback.lift_snd, IsPullback.lift_snd, Category.assoc,
        ← mixedRestrict_snd F L (le_sup_right : C ≤ A ⊔ C), reassoc_of% hm']

end HigherFusion
