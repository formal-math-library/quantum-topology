/-
Natural maps of colours keep the twists of segments.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ScanNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerMoves

/-!
# Segments along natural maps of colours

The cell by which a map of colours carries an open forest is natural in the cells behind and at
the first letter.  So a natural map keeps what is behind a letter, loops, merges and exchanges of
colours which stay apart.  When it carries the exchange of two colours with one image to the
exchange of that colour with itself or to its flip, it keeps the twists of segments also if it
identifies colours, as both exchanges keep them.

## Main results

* `Push.hasMapLaws_of_isNatural`: natural maps satisfy the laws of maps of colours.
* `Push.HasMapLaws.mem_of_collide`: a map which may identify colours keeps the twists of segments.
* `Push.mappedHom_mem_segments`, `Push.endsMapped_mem_segments`: maps which carry exchanges keep
  the twists of segments.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂ compTensorLeft tensorObj)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

section Squares

variable {B : Type*} [Bicategory B] {Y Y' X X' : B} {k : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X}
  {g : Y ⟶ X'} {g' : Y' ⟶ X'} {F : X ⟶ X'}

/-- A move carried along a 1-cell carries alike. -/
theorem Move.pull_mapped (P : f ≫ F ≅ g) (P' : f' ≫ F ≅ g') (ν : k ≫ f ≅ f') {ν' : k ≫ g ≅ g'}
    (h : ν' = whiskerLeftIso k P.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ν F ≪≫ P')
    (x : Aut f) :
    carryHom P' (afterHom f' F ((Move.mk k ν).pull x)) =
      (Move.mk k ν').pull (carryHom P (afterHom f F x)) := by
  subst h
  refine Iso.ext ?_
  simp

/-- A compatible cell is computed from the squares of a map. -/
theorem eq_of_isCompatible (P : f ≫ F ≅ g) (P' : f' ≫ F ≅ g') {ν : k ≫ f ≅ f'}
    {ν' : k ≫ g ≅ g'}
    (h : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides k) (λ_ _ ≪≫ P.symm : BicatSquare f g (𝟙 Y) F))
      (λ_ _ ≪≫ P'.symm : BicatSquare f' g' (𝟙 Y') F) ν ν') :
    ν' = whiskerLeftIso k P.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ν F ≪≫ P' := by
  simp only [BicatSquare.IsCompatible] at h
  dsimp only [BicatSquare.paste, BicatSquare.idSides] at h
  dsimp [whiskerLeftIso, whiskerRightIso] at h
  refine Iso.ext ?_
  rw [← cancel_mono P'.inv]
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = (λ_ _).inv ≫ (𝟙 Y' ◁ ν'.hom ≫ (λ_ g').hom ≫ P'.inv) := by simp
    _ = _ := by rw [h]; bicategory

end Squares

section Collide

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q r : ℕ}
  {μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c)}
  {σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d)}
  {μ' : (c : Fin r) → Forest.Carries (Forest.pantsHead m (Forest.slots a r)) (Forest.act m r c)
    (Forest.act m r c)}
  {σ' : (c d : Fin r) → Forest.Carries (Forest.shift (Forest.act m r c)) (Forest.act m r c)
    (Forest.act m r d)}
  {θ : Aut (𝟙 a)} {F : Forest.ColourMap m q r}
  {h : Forest.addAll i q ≫ F.hom ≅ Forest.addAll i r}
  (hm : HasMapLaws.{u} m i μ σ μ' σ' θ F h) (hl : HasColourLaws m μ' σ' θ)
  (hx : ∀ {L : List PUnit.{u + 1}} {c d : Fin q}, c ≠ d → F.toFun c = F.toFun d →
    ∀ (cs : NestColouring q L)
      (y : Aut (Forest.openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs))),
      mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs) y ∈
          segmentSubgroup m i μ' σ' θ (PUnit.unit :: PUnit.unit :: L)
            (F.toFun d, F.toFun c, cs.map F.toFun) →
        mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)
            ((Move.exchange (Forest.openForest m i q cs) (σ c d)).pull y) ∈
          segmentSubgroup m i μ' σ' θ (PUnit.unit :: PUnit.unit :: L)
            (F.toFun c, F.toFun d, cs.map F.toFun))

include hm hl hx in
/-- The twist of an initial segment is carried to a twist of segments, also when colours are
identified, given that the exchanges of colours of one image are carried to stable ones. -/
theorem HasMapLaws.map_headSegment_mem (c : Fin q) :
    ∀ (L : List PUnit.{u + 1}) (cs : NestColouring q L) (j : ℕ),
      mappedHom m i F h (L := PUnit.unit :: L) (c, cs) (headSegment m i c μ σ θ L cs j) ∈
        segmentSubgroup m i μ' σ' θ (PUnit.unit :: L) (F.toFun c, cs.map F.toFun)
  | L, cs, 0 => by
    rw [headSegment, hm.map_letterLoop]
    exact letterLoop_mem PUnit.unit L _
  | [], _, j + 1 => by
    rw [headSegment, map_one]
    exact one_mem _
  | x :: L, (d, cs), j + 1 => by
    cases x
    by_cases hd : d = c
    · cases hd
      rw [headSegment_cons_self, hm.map_merge]
      exact (hl.isSegmentStable_merge PUnit.unit (F.toFun c) L (cs.map F.toFun)).pull_mem
        (HasMapLaws.map_headSegment_mem c L cs j)
    · rw [headSegment_cons_ne hd]
      have hmem : mappedHom m i F h (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs)
          (behindLetter (Forest.act m q d) _ (headSegment m i c μ σ θ L cs (j + 1))) ∈
            segmentSubgroup m i μ' σ' θ (PUnit.unit :: PUnit.unit :: L)
              (F.toFun d, F.toFun c, cs.map F.toFun) := by
        erw [hm.map_behind (L := PUnit.unit :: L) d (c, cs)]
        exact behindLetter_mem PUnit.unit (HasMapLaws.map_headSegment_mem c L cs (j + 1))
      by_cases he : F.toFun c = F.toFun d
      · exact hx (fun e => hd e.symm) he cs _ hmem
      · rw [hm.map_exchange he]
        exact (hl.isSegmentStable_exchange PUnit.unit (F.toFun c) (F.toFun d) L
          (cs.map F.toFun)).pull_mem hmem

include hm hl hx in
/-- **A map which may identify colours keeps the twists of segments**, given that it carries the
exchanges of colours of one image to stable ones. -/
theorem HasMapLaws.mem_of_collide :
    ∀ {L : List PUnit.{u + 1}} {cs : NestColouring q L} {x : Aut (Forest.openForest m i q cs)},
      x ∈ segmentSubgroup m i μ σ θ L cs →
        mappedHom m i F h cs x ∈ segmentSubgroup m i μ' σ' θ L (cs.map F.toFun)
  | [], cs, x, hy => by
    rw [segmentSubgroup, Subgroup.mem_bot] at hy
    rw [hy, map_one]
    exact one_mem _
  | y :: L, (c, cs), x, hy => by
    cases y
    refine (show segmentSubgroup m i μ σ θ (PUnit.unit :: L) (c, cs) ≤
      (segmentSubgroup m i μ' σ' θ (PUnit.unit :: L) _).comap
        (mappedHom m i F h (L := PUnit.unit :: L) (c, cs)) from ?_) hy
    rw [segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      rw [Subgroup.mem_comap, hm.map_behind]
      exact behindLetter_mem _ (HasMapLaws.mem_of_collide hg)
    · rintro _ ⟨j, rfl⟩
      exact hm.map_headSegment_mem hl hx c L cs j

end Collide

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ} (F : ColourMap D q r)
  (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r) {L : List PUnit.{u + 1}}

/-- The cell of a map of colours is natural in cells at and behind the first letter. -/
theorem mapCell_natural (c : Fin q) (cs : NestColouring q L) (η : 𝟙 D.obj ⟶ 𝟙 D.obj)
    (ζ : Forest.openForest D.mul D.unit q cs ⟶ Forest.openForest D.mul D.unit q cs) :
    (tensorHom₂ η ζ ▷ Forest.act D.mul q c) ▷ F.hom ≫
        (Forest.mapCell F h (L := PUnit.unit :: L) (c, cs)).hom =
      (Forest.mapCell F h (L := PUnit.unit :: L) (c, cs)).hom ≫
        tensorHom₂ η ((Forest.mapCell F h cs).inv ≫ ζ ▷ F.hom ≫ (Forest.mapCell F h cs).hom) ▷
          Forest.act D.mul r (F.toFun c) := by
  have hc : tensorHom₂ η ζ ▷ tensorHom (𝟙 D.obj) F.hom ≫
      (compTensorLeft D.obj (Forest.openForest D.mul D.unit q cs) F.hom).hom =
      (compTensorLeft D.obj (Forest.openForest D.mul D.unit q cs) F.hom).hom ≫
        tensorHom₂ η (ζ ▷ F.hom) := by
    have k := Canon.HomFunctor.tensorComp_natural η ζ (𝟙 (𝟙 D.obj)) (𝟙 F.hom)
    simp only [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id,
      Category.comp_id] at k
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [reassoc_of% k, Category.assoc]
    erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
    simp [unitors_equal]
  simp only [Forest.mapCell]
  generalize compTensorLeft D.obj (Forest.openForest D.mul D.unit q cs) F.hom = C at hc ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
  have ht : tensorHom₂ η (ζ ▷ F.hom) ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) (Forest.mapCell F h cs).hom =
      tensorHom₂ (𝟙 (𝟙 D.obj)) (Forest.mapCell F h cs).hom ≫
        tensorHom₂ η ((Forest.mapCell F h cs).inv ≫ ζ ▷ F.hom ≫ (Forest.mapCell F h cs).hom) := by
    rw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
    simp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc,
    ← comp_whiskerRight, ht, comp_whiskerRight]

/-- A map of colours keeps what is behind a letter. -/
theorem mappedHom_behindLetter (c : Fin q) (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q cs)) :
    mappedHom D.mul D.unit F h (L := PUnit.unit :: L) (c, cs)
        (behindLetter (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) x) =
      behindLetter (Forest.act D.mul r (F.toFun c)) _ (mappedHom D.mul D.unit F h cs x) := by
  refine Iso.ext ?_
  change (Forest.mapCell F h (L := PUnit.unit :: L) (c, cs)).inv ≫ _ ≫ _ = _
  rw [Iso.inv_comp_eq]
  exact mapCell_natural F h c cs (𝟙 _) x.hom

/-- A map of colours keeps the loop of a letter. -/
theorem mappedHom_letterLoop (c : Fin q) (cs : NestColouring q L) (θ : Aut (𝟙 D.obj)) :
    mappedHom D.mul D.unit F h (L := PUnit.unit :: L) (c, cs)
        (letterLoop (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) θ) =
      letterLoop (Forest.act D.mul r (F.toFun c))
        (Forest.openForest D.mul D.unit r (cs.map F.toFun)) θ := by
  refine Iso.ext ?_
  change (Forest.mapCell F h (L := PUnit.unit :: L) (c, cs)).inv ≫ _ ≫ _ = _
  rw [Iso.inv_comp_eq]
  have k := mapCell_natural F h c cs θ.hom (𝟙 _)
  rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id] at k
  exact k

variable {F}

/-- A natural map of colours commutes with merges. -/
theorem mappedHom_merge (hN : F.IsNatural D.assoc D.leftUnit) (c : Fin q)
    (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q (L := PUnit.unit :: L) (c, cs))) :
    mappedHom D.mul D.unit F h (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs)
        ((Move.merge (Forest.openForest D.mul D.unit q cs)
          (Forest.merge D.mul D.assoc q c)).pull x) =
      (Move.merge (Forest.openForest D.mul D.unit r (cs.map F.toFun))
          (Forest.merge D.mul D.assoc r (F.toFun c))).pull
        (mappedHom D.mul D.unit F h (L := PUnit.unit :: L) (c, cs) x) :=
  Move.pull_mapped _ _ (Forest.mergeCell D.assoc c cs)
    (eq_of_isCompatible _ _
      (Forest.isCompatible_mapSquare_merge D.assoc h (hN.merge c) cs)) x

/-- A map of colours commutes with the exchanges by compatible passages. -/
theorem mappedHom_exchange {c d : Fin q}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
      (Forest.act D.mul q d)}
    {p' : Forest.Carries (Forest.shift (Forest.act D.mul r (F.toFun c)))
      (Forest.act D.mul r (F.toFun c)) (Forest.act D.mul r (F.toFun d))}
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.carries d))
        (F.carries c))
      (BicatSquare.paste (F.carries c).shift (F.carries d)) p p')
    (cs : NestColouring q L)
    (x : Aut (Forest.openForest D.mul D.unit q (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs))) :
    mappedHom D.mul D.unit F h (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)
        ((Move.exchange (Forest.openForest D.mul D.unit q cs) p).pull x) =
      (Move.exchange (Forest.openForest D.mul D.unit r (cs.map F.toFun)) p').pull
        (mappedHom D.mul D.unit F h (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs) x) :=
  Move.pull_mapped _ _ (Forest.exchangeCell p cs)
    (eq_of_isCompatible _ _ (Forest.isCompatible_mapSquare_exchange h hp cs)) x

/-- **Natural maps satisfy the laws of maps of colours.** -/
theorem hasMapLaws_of_isNatural (hN : F.IsNatural D.assoc D.leftUnit) :
    HasMapLaws.{u} D.mul D.unit (Forest.merge D.mul D.assoc q)
      (Forest.pass D.mul D.assoc D.braid q) (Forest.merge D.mul D.assoc r)
      (Forest.pass D.mul D.assoc D.braid r) D.twist F h where
  map_behind := mappedHom_behindLetter F h
  map_letterLoop c cs := mappedHom_letterLoop F h c cs D.twist
  map_merge := mappedHom_merge h hN
  map_exchange {L c d} hcd cs x := by
    refine mappedHom_exchange h ?_ cs x
    have hne : c ≠ d := fun e => hcd (congrArg F.toFun e)
    simpa [Forest.pass, hne, hcd] using hN.pass c d hne hcd

/-- An exchange by a passage or by an exchange of one colour keeps the twists of segments. -/
theorem IsPassLike.pull_mem (hl : HasLayerLaws.{w, v, u₁, u} D) {c d : Fin r}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul r c)) (Forest.act D.mul r c)
      (Forest.act D.mul r d)} (hp : IsPassLike D p) {cs : NestColouring r L}
    {x : Aut (Forest.openForest D.mul D.unit r (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs))}
    (hx : x ∈ segments D (L := PUnit.unit :: PUnit.unit :: L) (d, c, cs)) :
    (Move.exchange (Forest.openForest D.mul D.unit r cs) p).pull x ∈
      segments D (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) := by
  rcases hp with rfl | hp
  · exact (isStable_exchange (hl.colours r) c d L cs).pull_mem hx
  · have he : Forest.pass D.mul D.assoc D.braid r c c =
        Forest.passSelf D.mul D.assoc D.braid r c := by simp [Forest.pass]
    cases hp with
    | self => exact he ▸ (isStable_exchange (hl.colours r) c c L cs).pull_mem hx
    | flip => exact he ▸ (hl.flip r c c cs).pull_mem hx

variable (hF : F.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
  (hl : HasLayerLaws.{w, v, u₁, u} D)

include hF hl in
/-- **Maps which carry exchanges keep the twists of segments.** -/
theorem mappedHom_mem_segments {cs : NestColouring q L}
    {x : Aut (Forest.openForest D.mul D.unit q cs)} (hx : x ∈ segments D cs) :
    mappedHom D.mul D.unit F h cs x ∈ segments D (cs.map F.toFun) := by
  refine (hasMapLaws_of_isNatural h hF.toIsNatural).mem_of_collide (hl.colours r)
    (fun {L' c d} _ _ cs' y hy => ?_) hx
  obtain ⟨p, hp, -, k⟩ := exists_pass_carried F hF c d
  rw [mappedHom_exchange h k]
  exact hp.pull_mem hl hy

include hF hl in
/-- **Maps which carry exchanges keep the twists of segments at ends and letters.** -/
theorem endsMapped_mem_segments : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L)
    {x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))},
      x ∈ segments D (endsColouring ps cs) →
        endsMapped D F h ps cs x ∈ segments D (endsColouring (F.mapPairs ps) (cs.map F.toFun))
  | [], _, _, _, hx => mappedHom_mem_segments h hF hl hx
  | p :: ps, L, cs, _, hx =>
    endsMapped_mem_segments ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs) hx

end BordismPresentation.Push
