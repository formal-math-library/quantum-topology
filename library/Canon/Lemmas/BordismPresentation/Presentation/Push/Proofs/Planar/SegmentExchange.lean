/-
Exchanges keep the twists of segments of coloured letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Segments

/-!
# Exchanges of coloured letters

An exchange of two different colours keeps the twists of segments, also behind a further letter, by
the braid relation and the passage of a merged pair.  An exchange of one colour keeps them as soon
as the twist of a pair skipping a neighbour lies among those of three letters.

## Main results

* `Push.HasColourLaws.isSegmentStable_exchange`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ}
  {μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c)}
  {σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d)}
  {θ : Aut (𝟙 a)}

/-- **An exchange of two colours keeps the twists of segments.** -/
theorem HasColourLaws.isSegmentStable_exchange_ne (hl : HasColourLaws m μ σ θ) {c d : Fin q}
    (h : c ≠ d) (x : PUnit.{o + 1}) (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ (L := x :: x :: L) (L' := x :: x :: L) (c, d, cs) (d, c, cs)
      (Move.exchange (Forest.openForest m i q cs) (σ c d)) := by
  cases x
  refine ⟨Subgroup.map_le_iff_le_comap.2 fun g hg => hl.exchange_mem h _ hg, ?_⟩
  rintro e (_ | j)
  · rw [headSegment, Move.pull_lift_letterLoop]
    exact letterLoop_mem PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, d, cs)
  · by_cases hed : d = e
    · cases hed
      rw [headSegment_cons_self, hl.merge_exchange (Ne.symm h)]
      refine hl.exchange_mem (Ne.symm h) _ ?_
      rcases j with _ | j
      · rw [headSegment, Move.pull_exchange_first, Move.pull_lift]
        exact behindLetter_mem _ (merge_mem _ (letterLoop_mem _ L cs))
      · rw [headSegment_cons_ne h, hl.pull_exchange_exchange (Ne.symm h), Move.pull_lift]
        exact behindLetter_mem _ (merge_mem _ (headSegment_mem _ L cs (j + 1)))
    · by_cases hec : c = e
      · cases hec
        rw [headSegment_cons_ne hed, headSegment_cons_self, ← Move.pull_lift]
        have k : ∀ y, (Move.merge (cons (Forest.act m q d) (Forest.openForest m i q cs))
              (μ c)).pull ((Move.exchange (Forest.openForest m i q cs) (σ c d)).pull y) =
            ((Move.exchange (Forest.openForest m i q cs) (σ c d)).lift).pull
              ((Move.exchange (cons _ (Forest.openForest m i q cs)) (σ c d)).pull
                (((Move.merge (Forest.openForest m i q cs) (μ c)).lift).pull y)) := fun y => by
          have e := hl.merge_exchange h (Forest.openForest m i q cs)
            ((Move.exchange (Forest.openForest m i q cs) (σ c d)).pull y)
          rw [hl.pull_exchange_exchange h] at e
          rw [← e, Move.pull_lift_cancel (hl.exchange_exchange (Ne.symm h) _)]
        rw [← k]
        exact merge_mem _ (hl.exchange_mem h _ (behindLetter_mem _ (headSegment_mem _ L cs j)))
      · rw [headSegment_cons_ne hed, headSegment_cons_ne hec, ← Move.pull_lift, hl.braid
          (Ne.symm hed), Move.pull_exchange_behind, Move.pull_lift]
        have g := headSegment_mem (m := m) (i := i) (μ := μ) (σ := σ) (θ := θ) (c := e)
          PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, d, cs) (j + 1)
        rw [headSegment_cons_ne hec, headSegment_cons_ne hed] at g
        exact g

/-- A skipped segment behind a letter of another colour. -/
theorem HasColourLaws.skip_mem_cons (hl : HasColourLaws m μ σ θ) {c d : Fin q} (h : d ≠ c)
    (x : PUnit.{o + 1}) (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ)
    (hj : (Move.exchange (Forest.openForest m i q cs) (σ c c)).pull
        (behindLetter _ _ (headSegment m i c μ σ θ L cs (j + 1))) ∈
      segmentSubgroup m i μ σ θ (x :: x :: L) (c, c, cs)) :
    (Move.exchange (cons (Forest.act m q d) (Forest.openForest m i q cs)) (σ c c)).pull
        (behindLetter _ _ (headSegment m i c μ σ θ (x :: L) (d, cs) (j + 1))) ∈
      segmentSubgroup m i μ σ θ (x :: x :: x :: L) (c, c, d, cs) := by
  cases x
  rw [headSegment_cons_ne h, ← Move.pull_lift, ← Move.pull_exchange_behind (σ c d),
    ← hl.braid (Ne.symm h), Move.pull_lift]
  exact ((hl.isSegmentStable_exchange_ne (Ne.symm h) PUnit.unit L cs).lift hl PUnit.unit c).pull_mem
    (hl.exchange_mem (Ne.symm h) _ (behindLetter_mem _ hj))

/-- A skipped segment over a letter of its colour. -/
theorem HasColourLaws.skip_mem_self (hl : HasColourLaws m μ σ θ) (c : Fin q) :
    ∀ (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ),
      (∀ (L' : List PUnit.{o + 1}) (cs' : NestColouring q L') (j' : ℕ), L'.length ≤ L.length →
        (Move.exchange (Forest.openForest m i q cs') (σ c c)).pull
          (behindLetter _ _ (headSegment m i c μ σ θ L' cs' (j' + 1))) ∈
        segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: L') (c, c, cs')) →
      (Move.exchange (cons (Forest.act m q c) (Forest.openForest m i q cs)) (σ c c)).pull
          (behindLetter _ _ (headSegment m i c μ σ θ (PUnit.unit :: L) (c, cs) (j + 1))) ∈
        segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, c, c, cs)
  | L, cs, 0, _ => by
    rw [headSegment_cons_self, headSegment]
    exact tripleSubgroup_le PUnit.unit L cs ((hl.self c).skip_first _)
  | [], _, j + 1, _ => by
    rw [headSegment_cons_self, headSegment, map_one, map_one, map_one]
    exact one_mem _
  | y :: L, (e, cs), j + 1, hj => by
    cases y
    by_cases he : e = c
    · cases he
      rw [headSegment_cons_self, headSegment_cons_self, ← (hl.self c).merge_assoc,
        ← Move.pull_lift, ← (hl.self c).exchange_natural]
      refine (((hl.isSegmentStable_merge PUnit.unit c L cs).lift hl PUnit.unit c).lift hl
          PUnit.unit c).pull_mem ?_
      have g := hj (PUnit.unit :: L) (c, cs) j (le_refl _)
      rw [headSegment_cons_self] at g
      exact g
    · have k := hl.merge_exchange (Ne.symm he) (Forest.openForest m i q cs)
        (headSegment m i c μ σ θ (PUnit.unit :: L) (e, cs) (j + 1))
      rw [headSegment_cons_ne he, hl.pull_exchange_exchange (Ne.symm he), Move.pull_lift] at k
      have g := hl.skip_mem_cons he PUnit.unit (PUnit.unit :: L) (c, cs) (j + 1)
        (hj (PUnit.unit :: L) (c, cs) (j + 1) (le_refl _))
      rw [headSegment_cons_ne he, headSegment_cons_self] at g
      rw [headSegment_cons_self, headSegment_cons_ne he,
        ← Move.pull_lift_cancel (hl.exchange_exchange he (Forest.openForest m i q cs))
          ((Move.merge (cons _ (Forest.openForest m i q cs)) (μ c)).pull _), k, ← Move.pull_lift,
        ← (hl.self c).exchange_natural]
      exact (((hl.isSegmentStable_exchange_ne (Ne.symm he) PUnit.unit L cs).lift hl
        PUnit.unit c).lift hl PUnit.unit c).pull_mem g

/-- The twist of the first letter and a block skipping the second letter. -/
theorem HasColourLaws.skip_mem (hl : HasColourLaws m μ σ θ) (c : Fin q) :
    ∀ (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ),
      (Move.exchange (Forest.openForest m i q cs) (σ c c)).pull
          (behindLetter _ _ (headSegment m i c μ σ θ L cs (j + 1))) ∈
        segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: L) (c, c, cs)
  | [], _, j => by
    rw [headSegment, map_one, map_one]
    exact one_mem _
  | x :: L, (d, cs), j => by
    cases x
    by_cases h : d = c
    · have ih : ∀ (L' : List PUnit.{o + 1}) (cs' : NestColouring q L') (j' : ℕ),
          L'.length ≤ L.length →
          (Move.exchange (Forest.openForest m i q cs') (σ c c)).pull
            (behindLetter _ _ (headSegment m i c μ σ θ L' cs' (j' + 1))) ∈
          segmentSubgroup m i μ σ θ (PUnit.unit :: PUnit.unit :: L') (c, c, cs') :=
        fun L' cs' j' _ => hl.skip_mem c L' cs' j'
      cases h
      exact hl.skip_mem_self c L cs j ih
    · exact hl.skip_mem_cons h PUnit.unit L cs j (hl.skip_mem c L cs j)
  termination_by L => L.length

/-- An exchange of equal colours keeps the twists of segments. -/
theorem HasColourLaws.isSegmentStable_exchange_self (hl : HasColourLaws m μ σ θ)
    (x : PUnit.{o + 1}) (c : Fin q) (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ (L := x :: x :: L) (L' := x :: x :: L) (c, c, cs) (c, c, cs)
      (Move.exchange (Forest.openForest m i q cs) (σ c c)) := by
  cases x
  constructor
  · rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
      refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
      · rintro _ ⟨g, hg, rfl⟩
        rw [Subgroup.mem_comap, Subgroup.mem_comap, Move.pull_exchange_behind]
        exact behindLetter_mem _ (behindLetter_mem _ hg)
      · rintro _ ⟨(_ | j), rfl⟩
        · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap, headSegment,
            Move.pull_exchange_second]
          exact letterLoop_mem PUnit.unit (PUnit.unit :: L) (c, cs)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap]
          exact hl.skip_mem c L cs j
    · rintro _ ⟨(_ | j), rfl⟩
      · rw [SetLike.mem_coe, Subgroup.mem_comap, headSegment, Move.pull_exchange_first]
        exact behindLetter_mem _ (letterLoop_mem PUnit.unit L cs)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, headSegment_cons_self, ← Move.pull_comp,
          ((hl.self c).exchange_merge _).pull_eq, ← headSegment_cons_self c PUnit.unit]
        exact headSegment_mem PUnit.unit (PUnit.unit :: L) (c, cs) (j + 1)
  · rintro d (_ | j)
    · rw [headSegment, Move.pull_lift_letterLoop]
      exact letterLoop_mem PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs)
    · by_cases hd : c = d
      · cases hd
        rw [headSegment_cons_self]
        rcases j with _ | j
        · rw [headSegment]
          exact tripleSubgroup_le PUnit.unit L cs ((hl.self c).skip_last _)
        · rw [headSegment_cons_self, ← (hl.self c).merge_assoc, ← Move.pull_lift_comp,
            (((hl.self c).exchange_merge _).lift).pull_eq, (hl.self c).merge_assoc]
          have g := headSegment_mem (m := m) (i := i) (μ := μ) (σ := σ) (θ := θ) (c := c)
            PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs) (j + 2)
          rw [headSegment_cons_self, headSegment_cons_self] at g
          exact g
      · rw [headSegment_cons_ne hd, headSegment_cons_ne hd, ← Move.pull_lift,
          hl.braid (Ne.symm hd), Move.pull_exchange_behind, Move.pull_lift]
        have g := headSegment_mem (m := m) (i := i) (μ := μ) (σ := σ) (θ := θ) (c := d)
          PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs) (j + 1)
        rw [headSegment_cons_ne hd, headSegment_cons_ne hd] at g
        exact g

/-- **An exchange keeps the twists of segments.** -/
theorem HasColourLaws.isSegmentStable_exchange (hl : HasColourLaws m μ σ θ) (x : PUnit.{o + 1})
    (c d : Fin q) (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ (L := x :: x :: L) (L' := x :: x :: L) (c, d, cs) (d, c, cs)
      (Move.exchange (Forest.openForest m i q cs) (σ c d)) := by
  by_cases h : c = d
  · cases h
    exact hl.isSegmentStable_exchange_self x c L cs
  · exact hl.isSegmentStable_exchange_ne h x L cs

end BordismPresentation.Push
