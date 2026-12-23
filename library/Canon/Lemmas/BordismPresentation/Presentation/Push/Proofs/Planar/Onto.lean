/-
Twists of segments reached by moves and maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ColourMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentExchange

/-!
# Twists of segments which are reached

An exchange of two different colours reaches all twists of segments, also behind letters, and so
does an injective map of colours on the letters of colours in its image.  A segment of a colour
over letters of other colours only is trivial, and a splitting of the twists of segments along a
move stays one behind a letter of a colour whose twists the move carries.

## Main definitions

* `Push.IsOnto`: a move reaches all twists of segments, also behind a further letter.

## Main results

* `Push.isOnto_exchange`, `Push.segments_mapped_le`, `Push.headSegment_constNest`,
  `Push.segments_lift_le`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) {q r : ℕ}
  (μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c))
  (σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d))
  {μ' : (c : Fin r) → Forest.Carries (Forest.pantsHead m (Forest.slots a r)) (Forest.act m r c)
    (Forest.act m r c)}
  {σ' : (c d : Fin r) → Forest.Carries (Forest.shift (Forest.act m r c)) (Forest.act m r c)
    (Forest.act m r d)}
  (θ : Aut (𝟙 a))

/-- A move reaches all twists of segments, also behind a further letter. -/
def IsOnto {L L' : List PUnit.{o + 1}} {cs : NestColouring q L} {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)) :
    Prop :=
  segmentSubgroup m i μ σ θ L cs ≤ (segmentSubgroup m i μ σ θ L' cs').map ν.pull ∧
    ∀ (e : Fin q) (j : ℕ),
      headSegment m i e μ σ θ L cs j ∈
        (segmentSubgroup m i μ σ θ (PUnit.unit :: L') (e, cs')).map
          (ν.lift (p := Forest.act m q e)).pull

variable {m i μ σ θ}

/-- The move which changes nothing reaches all twists of segments. -/
theorem isOnto_refl {L : List PUnit.{o + 1}} (cs : NestColouring q L) :
    IsOnto m i μ σ θ (cs := cs) (cs' := cs) (Move.refl _) := by
  refine ⟨fun g hg => ⟨g, hg, Move.pull_refl _ g⟩, fun e j => ⟨_, headSegment_mem _ L cs j, ?_⟩⟩
  rw [(Move.agrees_lift_refl _).pull_eq, Move.pull_refl]

/-- Moves one after the other reach what both reach. -/
theorem IsOnto.comp {L L' L'' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'} {cs'' : NestColouring q L''}
    {α : Move (Forest.openForest m i q cs'') (Forest.openForest m i q cs')}
    {β : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    (hα : IsOnto m i μ σ θ α) (hβ : IsOnto m i μ σ θ β)
    (hα' : ∀ (e : Fin q), segmentSubgroup m i μ σ θ (PUnit.unit :: L') (e, cs') ≤
      (segmentSubgroup m i μ σ θ (PUnit.unit :: L'') (e, cs'')).map
        (α.lift (p := Forest.act m q e)).pull) :
    IsOnto m i μ σ θ (α.comp β) := by
  refine ⟨fun g hg => ?_, fun e j => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hβ.1 hg
    obtain ⟨z, hz, rfl⟩ := hα.1 hy
    exact ⟨z, hz, Move.pull_comp α β z⟩
  · obtain ⟨y, hy, hyj⟩ := hβ.2 e j
    obtain ⟨z, hz, rfl⟩ := hα' e hy
    exact ⟨z, hz, (Move.pull_lift_comp α β z).trans hyj⟩

/-- A move which reaches all twists of segments does so behind a letter. -/
theorem IsOnto.lift (hl : HasColourLaws m μ σ θ) {L L' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    (h : IsOnto m i μ σ θ ν) (d : Fin q) :
    IsOnto m i μ σ θ (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (d, cs))
      (cs' := (d, cs'))
      (ν.lift (p := Forest.act m q d)) := by
  refine ⟨?_, ?_⟩
  · rw [segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨y, hy, rfl⟩ := h.1 hg
      exact ⟨behindLetter _ _ y, behindLetter_mem _ hy, Move.pull_lift ν y⟩
    · rintro _ ⟨j, rfl⟩
      exact h.2 d j
  · rintro e (_ | j)
    · refine ⟨_, letterLoop_mem PUnit.unit _ _, ?_⟩
      rw [Move.pull_lift_letterLoop, headSegment]
    · by_cases he : d = e
      · cases he
        obtain ⟨y, hy, hyj⟩ := h.2 d j
        refine ⟨_, merge_mem PUnit.unit hy, ?_⟩
        rw [(hl.self d).merge_natural, hyj, headSegment_cons_self]
      · obtain ⟨y, hy, hyj⟩ := h.2 e (j + 1)
        refine ⟨_, hl.exchange_mem (Ne.symm he) PUnit.unit (behindLetter_mem PUnit.unit hy), ?_⟩
        rw [hl.exchange_natural (Ne.symm he), Move.pull_lift, hyj, headSegment_cons_ne he]

/-- An exchange of two colours reaches all twists of segments. -/
theorem isOnto_exchange (hl : HasColourLaws m μ σ θ) {c d : Fin q} (h : c ≠ d)
    (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    IsOnto m i μ σ θ (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
      (cs := (c, d, cs)) (cs' := (d, c, cs))
      (Move.exchange (Forest.openForest m i q cs)
        (σ c d)) := by
  have hs := hl.isSegmentStable_exchange_ne (i := i) (Ne.symm h) PUnit.unit L cs
  refine ⟨fun g hg => ⟨_, hs.pull_mem hg, hl.pull_exchange_exchange (Ne.symm h) _ g⟩,
    fun e j => ⟨_, hs.2 e j, ?_⟩⟩
  exact Move.pull_lift_cancel (hl.exchange_exchange (Ne.symm h) _) _

/-- An injective map of colours reaches the twists of segments of mapped letters. -/
theorem segments_mapped_le {F : Forest.ColourMap m q r}
    {h : Forest.addAll i q ≫ F.hom ≅ Forest.addAll i r}
    (hm : HasMapLaws.{o} m i μ σ μ' σ' θ F h)
    (hinj : Function.Injective F.toFun) : ∀ {L : List PUnit.{o + 1}} (cs : NestColouring q L),
      segmentSubgroup m i μ' σ' θ L (cs.map F.toFun) ≤
        (segmentSubgroup m i μ σ θ L cs).map (mappedHom m i F h cs)
  | [], _ => by
    rw [segmentSubgroup]
    exact bot_le
  | x :: L, (c, cs) => by
    cases x
    rw [segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨y, hy, rfl⟩ := segments_mapped_le hm hinj cs hg
      exact ⟨_, behindLetter_mem _ hy, hm.map_behind c cs y⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨_, headSegment_mem _ L cs j, hm.map_headSegment hinj c L cs j⟩

/-- A segment over letters of another colour only is trivial. -/
theorem headSegment_constNest {c e : Fin q} (he : c ≠ e) :
    ∀ (L : List PUnit.{o + 1}) (j : ℕ),
      headSegment m i e μ σ θ L (constNest c L) (j + 1) = 1
  | [], j => by rw [headSegment]
  | x :: L, j => by
    rw [headSegment_cons_ne he, headSegment_constNest he L j, map_one, map_one]

/-- A letter in front keeps a splitting of the twists of segments along a move. -/
theorem segments_lift_le {L L' : List PUnit.{o + 1}} {cs : NestColouring q L}
    {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    {B : Subgroup (Aut (Forest.openForest m i q cs))}
    (h : segmentSubgroup m i μ σ θ L cs ≤ B ⊔ (segmentSubgroup m i μ σ θ L' cs').map ν.pull)
    (d : Fin q)
    (hd : ∀ j, (ν.lift (p := Forest.act m q d)).pull
      (headSegment m i d μ σ θ L' cs' j) =
      headSegment m i d μ σ θ L cs j) :
    segmentSubgroup m i μ σ θ (PUnit.unit :: L) (d, cs) ≤
      B.map (behindLetter (Forest.act m q d) _) ⊔
        (segmentSubgroup m i μ σ θ (PUnit.unit :: L') (d, cs')).map
          (ν.lift (p := Forest.act m q d)).pull := by
  rw [segmentSubgroup]
  refine sup_le ((Subgroup.map_mono h).trans ?_) ((Subgroup.closure_le _).2 ?_)
  · rw [Subgroup.map_sup]
    refine sup_le le_sup_left (le_trans ?_ le_sup_right)
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, behindLetter_mem _ hy, Move.pull_lift ν y⟩
  · rintro _ ⟨j, rfl⟩
    exact Subgroup.mem_sup_right ⟨_, headSegment_mem PUnit.unit L' cs' j, hd j⟩

/-- The twists of a colour carried by a move are carried so behind a letter. -/
theorem pull_headSegment_lift (hl : HasColourLaws m μ σ θ) {L L' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    {e : Fin q}
    (h : ∀ j, (ν.lift (p := Forest.act m q e)).pull
      (headSegment m i e μ σ θ L' cs' j) =
      headSegment m i e μ σ θ L cs j) (d : Fin q) (j : ℕ) :
    ((ν.lift (p := Forest.act m q d)).lift (p := Forest.act m q e)).pull
      (headSegment m i e μ σ θ (PUnit.unit :: L') (d, cs') j) =
      headSegment m i e μ σ θ (PUnit.unit :: L) (d, cs) j := by
  rcases j with _ | j
  · rw [headSegment, headSegment, Move.pull_lift_letterLoop]
  · by_cases hd : d = e
    · cases hd
      rw [headSegment_cons_self, headSegment_cons_self, (hl.self _).merge_natural, h]
    · rw [headSegment_cons_ne hd, headSegment_cons_ne hd, hl.exchange_natural (Ne.symm hd),
        Move.pull_lift, h]

/-- The twists of a colour carried by a move are carried so behind two letters. -/
theorem pull_headSegment_lift_lift (hl : HasColourLaws m μ σ θ) {L L' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)} {e : Fin q}
    (h : ∀ j, (ν.lift (p := Forest.act m q e)).pull (headSegment m i e μ σ θ L' cs' j) =
      headSegment m i e μ σ θ L cs j) (d d' : Fin q) (j : ℕ) :
    ((ν.lift (p := Forest.act m q d')).lift (p := Forest.act m q d)).lift.pull
      (headSegment m i e μ σ θ (PUnit.unit :: PUnit.unit :: L') (d, d', cs') j) =
      headSegment m i e μ σ θ (PUnit.unit :: PUnit.unit :: L) (d, d', cs) j :=
  pull_headSegment_lift (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (d', cs))
    (cs' := (d', cs')) (ν := ν.lift (p := Forest.act m q d')) hl
    (fun k => pull_headSegment_lift (cs := cs) (cs' := cs') (ν := ν) hl h d' k) d j

/-- Two letters in front keep a splitting of the twists of segments along a move. -/
theorem segments_lift_lift_le (hl : HasColourLaws m μ σ θ) {L L' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    {B : Subgroup (Aut (Forest.openForest m i q cs))}
    (h : segmentSubgroup m i μ σ θ L cs ≤ B ⊔ (segmentSubgroup m i μ σ θ L' cs').map ν.pull)
    {d d' : Fin q}
    (hd : ∀ e, e = d ∨ e = d' → ∀ j, (ν.lift (p := Forest.act m q e)).pull
      (headSegment m i e μ σ θ L' cs' j) = headSegment m i e μ σ θ L cs j) :
    segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: L) (d, d', cs) ≤
      B.map ((behindLetter (Forest.act m q d) _).comp (behindLetter (Forest.act m q d') _)) ⊔
        (segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: L') (d, d', cs')).map
          ((ν.lift (p := Forest.act m q d')).lift (p := Forest.act m q d)).pull := by
  rw [← Subgroup.map_map]
  exact segments_lift_le (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (d', cs))
    (cs' := (d', cs')) (ν := ν.lift (p := Forest.act m q d'))
    (segments_lift_le (cs := cs) (cs' := cs') (ν := ν) h d' (hd d' (Or.inr rfl))) d
    (fun k => pull_headSegment_lift (cs := cs) (cs' := cs') (ν := ν) hl (hd d (Or.inl rfl)) d' k)

end BordismPresentation.Push
