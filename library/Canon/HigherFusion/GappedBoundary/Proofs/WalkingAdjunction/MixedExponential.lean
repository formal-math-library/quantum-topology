import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.ColumnPower
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedMaps

/-!
# Mixed exponentials

For a map of diagrams with two indices, a mixed exponential by a simplicial set in the second
index is the exponential of the target with a lift of the left part to the source. At an index it
is the space of mixed maps into the powers of the columns. Over a base, the mixed power is the
part lying over the constant sections.

## Main definitions

* `HigherFusion.mixedExp`, `HigherFusion.mixedPower`
* `HigherFusion.mixedExpLevelIso`, `HigherFusion.mixedPowerValue`

## Main results

* `HigherFusion.isPullback_mixedPowerRestrict`
* `HigherFusion.mixedPowerValue_naturality`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open SSet.Subcomplex (homOfLE)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace HigherFusion.Condensation

variable {X₀ X₁ B : MultiSimplicialSpace.{0} 2} (F : X₀ ⟶ X₁) (p : X₁ ⟶ B) {N : SSet.{0}}
  (L : N.Subcomplex)

/-- The exponential of the target with a lift of the left part to the source. -/
noncomputable abbrev mixedExp (P : N.Subcomplex) : MultiSimplicialSpace.{0} 2 :=
  pullback ((ihom (innerCylinder ((L ⊓ P : N.Subcomplex) : SSet.{0}))).map F)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE (inf_le_right : L ⊓ P ≤ P)))).app X₁)

/-- A mixed exponential lies over the exponential of the base. -/
noncomputable abbrev mixedExpProj (P : N.Subcomplex) :
    mixedExp F L P ⟶ diagramExp (innerCylinder (P : SSet.{0})) B :=
  pullback.snd _ _ ≫ (ihom _).map p

/-- The mixed maps lying over the constant sections. -/
noncomputable abbrev mixedPower (P : N.Subcomplex) : MultiSimplicialSpace.{0} 2 :=
  pullback (mixedExpProj F p L P) (constantSection (innerCylinder (P : SSet.{0})) B)

variable {P Q : N.Subcomplex}

theorem pre_innerCylinderMap_comp (X : MultiSimplicialSpace.{0} 2) {K K' K'' : SSet.{0}}
    (c : K' ⟶ K) (c' : K'' ⟶ K') :
    (MonoidalClosed.pre (innerCylinderMap c)).app X ≫
        (MonoidalClosed.pre (innerCylinderMap c')).app X =
      (MonoidalClosed.pre (innerCylinderMap (c' ≫ c))).app X := by
  rw [innerCylinderMap, innerCylinderMap, innerCylinderMap, Functor.map_comp, Functor.map_comp,
    MonoidalClosed.pre_map, NatTrans.comp_app]

/-- A map of pullbacks along compatible sections is a base change of the map to the pullback. -/
theorem isPullback_pullbackMap {C : Type*} [Category C] [HasPullbacks C] {E E' X X' B : C}
    (q : E ⟶ X) (q' : E' ⟶ X') (s : B ⟶ X) (s' : B ⟶ X') (f : E ⟶ E') (r : X ⟶ X')
    (hq : f ≫ q' = q ≫ r) (hs : s ≫ r = s') :
    IsPullback (pullback.fst q s)
      (pullback.map q s q' s' f (𝟙 B) r hq.symm (hs.trans (Category.id_comp s').symm))
      (pullback.lift f q hq)
      (pullback.lift (pullback.fst q' s') (pullback.snd q' s' ≫ s)
        (by rw [pullback.condition, Category.assoc, hs])) := by
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift c.fst (c.snd ≫ pullback.snd _ _) ?_)
    (fun c ↦ pullback.lift_fst _ _ _) (fun c ↦ pullback.hom_ext ?_ ?_)
    (fun c m hm hm' ↦ pullback.hom_ext ?_ ?_)⟩⟩
  · simp only [pullback.map, Category.assoc, pullback.lift_fst]
  · simp only [pullback.map, Category.assoc, Category.comp_id, pullback.lift_snd,
      pullback.lift_snd_assoc, pullback.condition]
  · simpa only [Category.assoc, pullback.lift_snd] using c.condition =≫ pullback.snd _ _
  · simpa only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using
      c.condition =≫ pullback.fst _ _
  · simp only [pullback.map, Category.assoc, Category.comp_id, pullback.lift_snd]
  · rw [hm, pullback.lift_fst]
  · rw [pullback.lift_snd, ← hm']
    simp only [pullback.map, Category.assoc, Category.comp_id, pullback.lift_snd]

/-- Restriction of mixed exponentials. -/
noncomputable def mixedExpRestrict (h : P ≤ Q) : mixedExp F L Q ⟶ mixedExp F L P :=
  pullback.map _ _ _ _
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE (inf_le_inf_left L h)))).app X₀)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app X₁)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE (inf_le_inf_left L h)))).app X₁)
    ((MonoidalClosed.pre _).naturality F)
    (by
      rw [pre_innerCylinderMap_comp, pre_innerCylinderMap_comp]
      rfl)

@[reassoc (attr := simp)]
theorem mixedExpRestrict_fst (h : P ≤ Q) : mixedExpRestrict F L h ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫
      (MonoidalClosed.pre (innerCylinderMap (homOfLE (inf_le_inf_left L h)))).app X₀ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mixedExpRestrict_snd (h : P ≤ Q) : mixedExpRestrict F L h ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app X₁ :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem mixedExpRestrict_proj (h : P ≤ Q) :
    mixedExpRestrict F L h ≫ mixedExpProj F p L P =
      mixedExpProj F p L Q ≫ (MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B := by
  rw [mixedExpRestrict_snd_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).naturality p).symm

/-- Restriction of mixed powers. -/
noncomputable def mixedPowerRestrict (h : P ≤ Q) : mixedPower F p L Q ⟶ mixedPower F p L P :=
  pullback.map _ _ _ _ (mixedExpRestrict F L h) (𝟙 B)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B)
    (mixedExpRestrict_proj F p L h).symm
    (by rw [Category.id_comp, constantSection_pre])

@[reassoc (attr := simp)]
theorem mixedPowerRestrict_fst (h : P ≤ Q) : mixedPowerRestrict F p L h ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mixedExpRestrict F L h :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mixedPowerRestrict_snd (h : P ≤ Q) :
    mixedPowerRestrict F p L h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- Restriction of mixed powers is a base change of restriction of mixed exponentials over the
exponentials of the base. -/
theorem isPullback_mixedPowerRestrict (h : P ≤ Q) :
    IsPullback (pullback.fst _ _) (mixedPowerRestrict F p L h)
      (pullback.lift (mixedExpRestrict F L h) (mixedExpProj F p L Q)
        (mixedExpRestrict_proj F p L h) :
        mixedExp F L Q ⟶ pullback (mixedExpProj F p L P)
          ((MonoidalClosed.pre (innerCylinderMap (homOfLE h))).app B))
      (pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ constantSection (innerCylinder (Q : SSet.{0})) B)
        (by rw [pullback.condition, Category.assoc, constantSection_pre]) :
        mixedPower F p L P ⟶ _) :=
  isPullback_pullbackMap _ _ _ _ _ _ (mixedExpRestrict_proj F p L h)
    (constantSection_pre _ B)

section Level

variable (k : MultiSimplex 2)

/-- The map of powers of the columns. -/
noncomputable abbrev columnPowerMap : columnPower X₀ k ⟶ columnPower X₁ k :=
  (ihom _).map (Functor.whiskerLeft (columnIndex (k 0)).op F)

theorem isPullback_mixedExp_level (P : N.Subcomplex) :
    IsPullback ((pullback.fst _ _ : mixedExp F L P ⟶ _).app (op k) ≫
        (expLevelIso X₀ ((L ⊓ P : N.Subcomplex) : SSet.{0}) k).hom)
      ((pullback.snd _ _ : mixedExp F L P ⟶ _).app (op k) ≫ (expLevelIso X₁ (P : SSet.{0}) k).hom)
      (mapSpace.postcomp (discreteSpace ((L ⊓ P : N.Subcomplex) : SSet.{0})) (columnPowerMap F k))
      (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ P ≤ P)))
        (columnPower X₁ k)) :=
  ((IsPullback.of_hasPullback ((ihom (innerCylinder ((L ⊓ P : N.Subcomplex) : SSet.{0}))).map F)
    ((MonoidalClosed.pre (innerCylinderMap (homOfLE (inf_le_right : L ⊓ P ≤ P)))).app X₁)).map
      ((evaluation _ _).obj (op k))).of_iso (Iso.refl _) (expLevelIso X₀ _ k)
    (expLevelIso X₁ (P : SSet.{0}) k) (expLevelIso X₁ _ k) (Category.id_comp _).symm
    (Category.id_comp _).symm (expLevelIso_map F) (expLevelIso_pre _)

/-- **A mixed exponential at an index** is the space of mixed maps into the powers of the
columns. -/
noncomputable def mixedExpLevelIso (P : N.Subcomplex) :
    (mixedExp F L P).obj (op k) ≅ mixedMaps (columnPowerMap F k) L P :=
  (isPullback_mixedExp_level F L k P).isoPullback

@[reassoc (attr := simp)]
theorem mixedExpLevelIso_hom_fst (P : N.Subcomplex) :
    (mixedExpLevelIso F L k P).hom ≫ pullback.fst _ _ =
      (pullback.fst _ _ : mixedExp F L P ⟶ _).app (op k) ≫ (expLevelIso X₀ _ k).hom :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem mixedExpLevelIso_hom_snd (P : N.Subcomplex) :
    (mixedExpLevelIso F L k P).hom ≫ pullback.snd _ _ =
      (pullback.snd _ _ : mixedExp F L P ⟶ _).app (op k) ≫ (expLevelIso X₁ _ k).hom :=
  IsPullback.isoPullback_hom_snd _

@[reassoc]
theorem mixedExpLevelIso_restrict (h : P ≤ Q) :
    (mixedExpRestrict F L h).app (op k) ≫ (mixedExpLevelIso F L k P).hom =
      (mixedExpLevelIso F L k Q).hom ≫ mixedRestrict (columnPowerMap F k) L h := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, mixedExpLevelIso_hom_fst, mixedRestrict_fst,
      mixedExpLevelIso_hom_fst_assoc, ← NatTrans.comp_app_assoc, mixedExpRestrict_fst,
      NatTrans.comp_app, Category.assoc, expLevelIso_pre]
  · rw [Category.assoc, Category.assoc, mixedExpLevelIso_hom_snd, mixedRestrict_snd,
      mixedExpLevelIso_hom_snd_assoc, ← NatTrans.comp_app_assoc, mixedExpRestrict_snd,
      NatTrans.comp_app, Category.assoc, expLevelIso_pre]

/-- The value of the projection of a mixed exponential. -/
@[reassoc]
theorem mixedExpLevelIso_proj (P : N.Subcomplex) :
    (mixedExpLevelIso F L k P).hom ≫ pullback.snd _ _ ≫
        mapSpace.postcomp _ (columnPowerMap p k) =
      (mixedExpProj F p L P).app (op k) ≫ (expLevelIso B (P : SSet.{0}) k).hom := by
  rw [mixedExpLevelIso_hom_snd_assoc, NatTrans.comp_app, Category.assoc, expLevelIso_map]

/-- The mixed maps of the columns at an index of a mixed power. -/
noncomputable def mixedPowerValue (P : N.Subcomplex) :
    (mixedPower F p L P).obj (op k) ⟶ mixedMaps (columnPowerMap F k) L P :=
  (pullback.fst _ _ : mixedPower F p L P ⟶ _).app (op k) ≫ (mixedExpLevelIso F L k P).hom

theorem mixedPowerValue_restrict (h : P ≤ Q) :
    (mixedPowerRestrict F p L h).app (op k) ≫ mixedPowerValue F p L k P =
      mixedPowerValue F p L k Q ≫ mixedRestrict (columnPowerMap F k) L h := by
  rw [mixedPowerValue, mixedPowerValue, ← NatTrans.comp_app_assoc, mixedPowerRestrict_fst,
    NatTrans.comp_app, Category.assoc, Category.assoc, mixedExpLevelIso_restrict]

variable {k}

/-- The values are natural in the index. -/
theorem mixedPowerValue_naturality {k' : MultiSimplex 2} (g : k' ⟶ k)
    {φ : mixedMaps (columnPowerMap F k) L P ⟶ mixedMaps (columnPowerMap F k') L P}
    (hfst : φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.postcomp _
      ((ihom _).map (innerColumnMap X₀ (g 0)) ≫
        (MonoidalClosed.pre (discreteSpaceMap (SSet.stdSimplex.map (g 1)))).app _))
    (hsnd : φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ mapSpace.postcomp _
      ((ihom _).map (innerColumnMap X₁ (g 0)) ≫
        (MonoidalClosed.pre (discreteSpaceMap (SSet.stdSimplex.map (g 1)))).app _)) :
    (mixedPower F p L P).map g.op ≫ mixedPowerValue F p L k' P =
      mixedPowerValue F p L k P ≫ φ := by
  rw [mixedPowerValue, mixedPowerValue, ← Category.assoc, NatTrans.naturality, Category.assoc,
    Category.assoc]
  refine congrArg (_ ≫ ·) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, mixedExpLevelIso_hom_fst, hfst,
      mixedExpLevelIso_hom_fst_assoc, ← Category.assoc, NatTrans.naturality, Category.assoc,
      expLevelIso_naturality]
  · rw [Category.assoc, Category.assoc, mixedExpLevelIso_hom_snd, hsnd,
      mixedExpLevelIso_hom_snd_assoc, ← Category.assoc, NatTrans.naturality, Category.assoc,
      expLevelIso_naturality]

end Level

end HigherFusion
