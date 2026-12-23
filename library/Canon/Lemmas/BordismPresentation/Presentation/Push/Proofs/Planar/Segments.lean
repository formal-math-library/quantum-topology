/-
The twists of segments of coloured letters, stable under merges and lifts.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products

/-!
# Segments of a row of coloured letters

In a row of coloured letters a segment of a colour is a number of consecutive letters among those
of that colour.  Its twist is the loop of its first letter carried by merges and by exchanges past
letters of other colours.  The twists of all segments generate a subgroup which merges keep, and
which exchanges of two different colours at the head keep.

## Main definitions

* `Push.constNest`, `Push.row`: letters of one colour and their product.
* `Push.headSegment`, `Push.segmentSubgroup`: the twists of segments.
* `Push.tripleSubgroup`: those of three letters.
* `Push.HasSegmentLaws`: the laws of the moves used at one colour.
* `Push.HasColourLaws`: those at all colours.
* `Push.IsSegmentStable`: a move keeps the twists of segments, also behind a further letter.

## Main results

* `Push.IsSegmentStable.lift`, `Push.HasColourLaws.isSegmentStable_merge`,
  `Push.HasColourLaws.exchange_mem`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

/-- Every letter of one colour. -/
@[reducible]
def constNest {q : ℕ} (c : Fin q) : (L : List PUnit.{o + 1}) → NestColouring q L
  | [] => PUnit.unit
  | _ :: L => (c, constNest c L)

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) {q : ℕ} (c : Fin q)

/-- The product of letters of one colour. -/
abbrev row (L : List PUnit.{o + 1}) :
    nest (Forest.letterObj a) L ⟶ Forest.slots a q :=
  Forest.openForest m i q (constNest c L)

variable
  (μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c))
  (σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d))
  (θ : Aut (𝟙 a))

/-- The twist of a letter of colour `c`, given apart, and the first `j` letters of that colour. -/
def headSegment : (L : List PUnit.{o + 1}) → (cs : NestColouring q L) → ℕ →
    Aut (cons (Forest.act m q c) (Forest.openForest m i q cs))
  | _, _, 0 => letterLoop _ _ θ
  | [], _, _ + 1 => 1
  | _ :: L, (d, cs), j + 1 =>
    if h : d = c then h ▸ (Move.merge (Forest.openForest m i q cs) (μ c)).pull (headSegment L cs j)
    else (Move.exchange (Forest.openForest m i q cs) (σ c d)).pull
      (behindLetter (Forest.act m q d) _ (headSegment L cs (j + 1)))

/-- The subgroup of the twists of segments. -/
def segmentSubgroup : (L : List PUnit.{o + 1}) → (cs : NestColouring q L) →
    Subgroup (Aut (Forest.openForest m i q cs))
  | [], _ => ⊥
  | _ :: L, (c, cs) =>
    (segmentSubgroup L cs).map (behindLetter (Forest.act m q c) (Forest.openForest m i q cs)) ⊔
      Subgroup.closure (Set.range (headSegment m i c μ σ θ L cs))

/-- The twists of the segments of three letters of one colour in front of any product. -/
def tripleSubgroup
    (μ₀ : Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
      (Forest.act m q c))
    {Y : M} (f : Y ⟶ Forest.slots a q) :
    Subgroup (Aut (cons (Forest.act m q c) (cons (Forest.act m q c)
      (cons (Forest.act m q c) f)))) :=
  Subgroup.closure
    {letterLoop _ _ θ, behindLetter _ _ (letterLoop _ _ θ),
      behindLetter _ _ (behindLetter _ _ (letterLoop _ _ θ)),
      (Move.merge (cons _ f) μ₀).pull (letterLoop _ _ θ),
      behindLetter _ _ ((Move.merge f μ₀).pull (letterLoop _ _ θ)),
      (Move.merge (cons _ f) μ₀).pull ((Move.merge f μ₀).pull (letterLoop _ _ θ))}

/-- The laws of merges and exchanges of one colour which keep the twists of segments. -/
structure HasSegmentLaws
    (μ₀ : Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
      (Forest.act m q c))
    (σ₀ : Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
      (Forest.act m q c)) : Prop where
  /-- A merge commutes with what follows it. -/
  merge_natural {Y Y' : M} {f : Y ⟶ Forest.slots a q} {f' : Y' ⟶ Forest.slots a q}
    (ν : Move f f') (x : Aut (cons (Forest.act m q c) f)) :
    (ν.lift.lift).pull ((Move.merge f μ₀).pull x) =
      (Move.merge f' μ₀).pull ((ν.lift (p := Forest.act m q c)).pull x)
  /-- An exchange commutes with what follows it. -/
  exchange_natural {Y Y' : M} {f : Y ⟶ Forest.slots a q} {f' : Y' ⟶ Forest.slots a q}
    (ν : Move f f') (x : Aut (cons (Forest.act m q c) (cons (Forest.act m q c) f))) :
    (ν.lift.lift).pull ((Move.exchange f σ₀).pull x) =
      (Move.exchange f' σ₀).pull (((ν.lift (p := Forest.act m q c)).lift).pull x)
  /-- Merges are associative. -/
  merge_assoc {Y : M} (f : Y ⟶ Forest.slots a q) (x : Aut (cons (Forest.act m q c) f)) :
    ((Move.merge f μ₀).lift (p := Forest.act m q c)).pull ((Move.merge f μ₀).pull x) =
      (Move.merge (cons _ f) μ₀).pull ((Move.merge f μ₀).pull x)
  /-- An exchange before a merge is absorbed. -/
  exchange_merge {Y : M} (f : Y ⟶ Forest.slots a q) :
    Move.Agrees ((Move.merge f μ₀).comp (Move.exchange f σ₀)) (Move.merge f μ₀)
  /-- The pair skipping its middle neighbour by an exchange of the first two. -/
  skip_first {Y : M} (f : Y ⟶ Forest.slots a q) :
    (Move.exchange (cons _ f) σ₀).pull (behindLetter _ _ ((Move.merge f μ₀).pull
      (letterLoop _ _ θ))) ∈ tripleSubgroup m c θ μ₀ f
  /-- The pair skipping its middle neighbour by an exchange of the last two. -/
  skip_last {Y : M} (f : Y ⟶ Forest.slots a q) :
    ((Move.exchange f σ₀).lift (p := Forest.act m q c)).pull
      ((Move.merge (cons _ f) μ₀).pull (letterLoop _ _ θ)) ∈ tripleSubgroup m c θ μ₀ f

/-- The laws of merges and exchanges of all colours which keep the twists of segments. -/
structure HasColourLaws : Prop where
  /-- The laws at each colour. -/
  self (c : Fin q) : HasSegmentLaws m c θ (μ c) (σ c c)
  /-- An exchange of two colours commutes with what follows it. -/
  exchange_natural {c d : Fin q} (h : c ≠ d) {Y Y' : M} {f : Y ⟶ Forest.slots a q}
    {f' : Y' ⟶ Forest.slots a q} (ν : Move f f')
    (x : Aut (cons (Forest.act m q d) (cons (Forest.act m q c) f))) :
    ((ν.lift (p := Forest.act m q d)).lift).pull ((Move.exchange f (σ c d)).pull x) =
      (Move.exchange f' (σ c d)).pull
        (((ν.lift (p := Forest.act m q c)).lift (p := Forest.act m q d)).pull x)
  /-- Two exchanges of two colours cancel. -/
  exchange_exchange {c d : Fin q} (h : c ≠ d) {Y : M} (f : Y ⟶ Forest.slots a q) :
    Move.Agrees ((Move.exchange f (σ c d)).comp (Move.exchange f (σ d c)))
      (Move.refl (cons (Forest.act m q d) (cons (Forest.act m q c) f)))
  /-- The braid relation of exchanges, the colours of the outer letters differing. -/
  braid {c d e : Fin q} (h : c ≠ e) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q e) (cons (Forest.act m q d) (cons (Forest.act m q c) f)))) :
    ((Move.exchange f (σ d e)).lift).pull ((Move.exchange (cons _ f) (σ c e)).pull
        (((Move.exchange f (σ c d)).lift).pull x)) =
      (Move.exchange (cons _ f) (σ c d)).pull (((Move.exchange f (σ c e)).lift).pull
        ((Move.exchange (cons _ f) (σ d e)).pull x))
  /-- A letter passes a merged pair of another colour as it passes the two letters. -/
  merge_exchange {c d : Fin q} (h : c ≠ d) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q c) (cons (Forest.act m q d) f))) :
    ((Move.exchange f (σ d c)).lift).pull ((Move.merge (cons _ f) (μ c)).pull x) =
      (Move.exchange (cons _ f) (σ c d)).pull (((Move.merge f (μ c)).lift).pull
        ((Move.exchange f (σ d c)).pull x))

/-- A move keeps the twists of segments, also behind a further letter. -/
def IsSegmentStable {L L' : List PUnit.{o + 1}} (cs : NestColouring q L)
    (cs' : NestColouring q L')
    (ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)) : Prop :=
  (segmentSubgroup m i μ σ θ L' cs').map ν.pull ≤ segmentSubgroup m i μ σ θ L cs ∧
    ∀ (d : Fin q) (j : ℕ),
      (ν.lift (p := Forest.act m q d)).pull (headSegment m i d μ σ θ L' cs' j) ∈
        segmentSubgroup m i μ σ θ (PUnit.unit :: L) (d, cs)

variable {m i μ σ θ}

/-- A segment over a letter of its colour is carried by the merge. -/
theorem headSegment_cons_self (x : PUnit.{o + 1}) (L : List PUnit.{o + 1})
    (cs : NestColouring q L) (j : ℕ) :
    headSegment m i c μ σ θ (x :: L) (c, cs) (j + 1) =
      (Move.merge (Forest.openForest m i q cs) (μ c)).pull (headSegment m i c μ σ θ L cs j) := by
  rw [headSegment, dif_pos rfl]

/-- A segment over a letter of another colour is carried by the exchange. -/
theorem headSegment_cons_ne {c d : Fin q} (h : d ≠ c) (x : PUnit.{o + 1})
    (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ) :
    headSegment m i c μ σ θ (x :: L) (d, cs) (j + 1) =
      (Move.exchange (Forest.openForest m i q cs) (σ c d)).pull
        (behindLetter (Forest.act m q d) _ (headSegment m i c μ σ θ L cs (j + 1))) := by
  rw [headSegment, dif_neg h]

variable {c}

/-- The twist of an initial segment. -/
theorem headSegment_mem (x : PUnit.{o + 1}) (L : List PUnit.{o + 1}) (cs : NestColouring q L)
    (j : ℕ) :
    headSegment m i c μ σ θ L cs j ∈ segmentSubgroup m i μ σ θ (x :: L) (c, cs) := by
  rw [segmentSubgroup]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨j, rfl⟩)

/-- The twist of the first letter. -/
theorem letterLoop_mem (x : PUnit.{o + 1}) (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    letterLoop (Forest.act m q c) (Forest.openForest m i q cs) θ ∈
      segmentSubgroup m i μ σ θ (x :: L) (c, cs) := by
  simpa [headSegment] using
    headSegment_mem (m := m) (i := i) (c := c) (μ := μ) (σ := σ) (θ := θ) x L cs 0

/-- The twists of segments behind the first letter. -/
theorem behindLetter_mem (x : PUnit.{o + 1}) {L : List PUnit.{o + 1}} {cs : NestColouring q L}
    {g : Aut (Forest.openForest m i q cs)} (hg : g ∈ segmentSubgroup m i μ σ θ L cs) :
    behindLetter (Forest.act m q c) (Forest.openForest m i q cs) g ∈
      segmentSubgroup m i μ σ θ (x :: L) (c, cs) := by
  rw [segmentSubgroup]
  exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hg)

/-- A merge at the head keeps the twists of segments. -/
theorem merge_mem (x : PUnit.{o + 1}) {L : List PUnit.{o + 1}} {cs : NestColouring q L}
    {g : Aut (cons (Forest.act m q c) (Forest.openForest m i q cs))}
    (hg : g ∈ segmentSubgroup m i μ σ θ (x :: L) (c, cs)) :
    (Move.merge (Forest.openForest m i q cs) (μ c)).pull g ∈
      segmentSubgroup m i μ σ θ (x :: x :: L) (c, c, cs) := by
  refine (show segmentSubgroup m i μ σ θ (x :: L) (c, cs) ≤
    (segmentSubgroup m i μ σ θ (x :: x :: L) (c, c, cs)).comap
      (Move.merge (Forest.openForest m i q cs) (μ c)).pull from ?_) hg
  rw [segmentSubgroup]
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨g', hg', rfl⟩
    rw [Subgroup.mem_comap, Move.pull_merge_behind]
    exact behindLetter_mem x (behindLetter_mem x hg')
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, ← headSegment_cons_self c x L cs j]
    exact headSegment_mem x (x :: L) (c, cs) (j + 1)

/-- Two exchanges of two colours carry back. -/
theorem HasColourLaws.pull_exchange_exchange (hl : HasColourLaws m μ σ θ) {c d : Fin q}
    (h : c ≠ d) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q d) (cons (Forest.act m q c) f))) :
    (Move.exchange f (σ d c)).pull ((Move.exchange f (σ c d)).pull x) = x := by
  rw [← Move.pull_comp, (hl.exchange_exchange h f).pull_eq, Move.pull_refl]

/-- An exchange commutes with what follows it, for any two colours. -/
theorem HasColourLaws.pull_exchange_natural (hl : HasColourLaws m μ σ θ) (c d : Fin q)
    {Y Y' : M} {f : Y ⟶ Forest.slots a q} {f' : Y' ⟶ Forest.slots a q} (ν : Move f f')
    (x : Aut (cons (Forest.act m q d) (cons (Forest.act m q c) f))) :
    ((ν.lift (p := Forest.act m q d)).lift).pull ((Move.exchange f (σ c d)).pull x) =
      (Move.exchange f' (σ c d)).pull
        (((ν.lift (p := Forest.act m q c)).lift (p := Forest.act m q d)).pull x) := by
  by_cases h : c = d
  · cases h
    exact (hl.self c).exchange_natural ν x
  · exact hl.exchange_natural h ν x

/-- An exchange of two colours at the head keeps the twists of segments. -/
theorem HasColourLaws.exchange_mem (hl : HasColourLaws m μ σ θ) {c d : Fin q} (h : c ≠ d)
    (x : PUnit.{o + 1}) {L : List PUnit.{o + 1}} {cs : NestColouring q L}
    {g : Aut (cons (Forest.act m q d) (cons (Forest.act m q c) (Forest.openForest m i q cs)))}
    (hg : g ∈ segmentSubgroup m i μ σ θ (x :: x :: L) (d, c, cs)) :
    (Move.exchange (Forest.openForest m i q cs) (σ c d)).pull g ∈
      segmentSubgroup m i μ σ θ (x :: x :: L) (c, d, cs) := by
  refine (show segmentSubgroup m i μ σ θ (x :: x :: L) (d, c, cs) ≤
    (segmentSubgroup m i μ σ θ (x :: x :: L) (c, d, cs)).comap
      (Move.exchange (Forest.openForest m i q cs) (σ c d)).pull from ?_) hg
  rw [segmentSubgroup]
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g', hg', rfl⟩
      rw [Subgroup.mem_comap, Subgroup.mem_comap, Move.pull_exchange_behind]
      exact behindLetter_mem x (behindLetter_mem x hg')
    · rintro _ ⟨(_ | j), rfl⟩
      · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap, headSegment,
          Move.pull_exchange_second]
        exact letterLoop_mem x (x :: L) (d, cs)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap,
          ← headSegment_cons_ne (Ne.symm h) x]
        exact headSegment_mem x (x :: L) (d, cs) (j + 1)
  · rintro _ ⟨(_ | j), rfl⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, headSegment, Move.pull_exchange_first]
      exact behindLetter_mem x (letterLoop_mem x L cs)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, headSegment_cons_ne h,
        hl.pull_exchange_exchange (Ne.symm h)]
      exact behindLetter_mem x (headSegment_mem x L cs (j + 1))

/-- The twists of three letters of one colour are twists of segments. -/
theorem tripleSubgroup_le (x : PUnit.{o + 1}) (L : List PUnit.{o + 1})
    (cs : NestColouring q L) :
    tripleSubgroup m c θ (μ c) (Forest.openForest m i q cs) ≤
      segmentSubgroup m i μ σ θ (x :: x :: x :: L) (c, c, c, cs) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact letterLoop_mem x (x :: x :: L) (c, c, cs)
  · exact behindLetter_mem x (letterLoop_mem x (x :: L) (c, cs))
  · exact behindLetter_mem x (behindLetter_mem x (letterLoop_mem x L cs))
  · exact merge_mem x (letterLoop_mem x (x :: L) (c, cs))
  · exact behindLetter_mem x (merge_mem x (letterLoop_mem x L cs))
  · exact merge_mem x (merge_mem x (letterLoop_mem x L cs))

/-- A stable move carries twists of segments to twists of segments. -/
theorem IsSegmentStable.pull_mem {L L' : List PUnit.{o + 1}} {cs : NestColouring q L}
    {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    (h : IsSegmentStable m i μ σ θ cs cs' ν) {g : Aut (Forest.openForest m i q cs')}
    (hg : g ∈ segmentSubgroup m i μ σ θ L' cs') :
    ν.pull g ∈ segmentSubgroup m i μ σ θ L cs :=
  h.1 ⟨g, hg, rfl⟩

/-- The move which changes nothing keeps the twists of segments. -/
theorem isSegmentStable_refl (L : List PUnit.{o + 1})
    (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ cs cs (Move.refl _) := by
  refine ⟨Subgroup.map_le_iff_le_comap.2 fun g hg => ?_, fun d j => ?_⟩
  · rwa [Subgroup.mem_comap, Move.pull_refl]
  · rw [(Move.agrees_lift_refl _).pull_eq, Move.pull_refl]
    exact headSegment_mem PUnit.unit L cs j

/-- A stable move is stable behind a letter. -/
theorem IsSegmentStable.lift (hl : HasColourLaws m μ σ θ) {L L' : List PUnit.{o + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    {ν : Move (Forest.openForest m i q cs') (Forest.openForest m i q cs)}
    (h : IsSegmentStable m i μ σ θ cs cs' ν) (x : PUnit.{o + 1}) (e : Fin q) :
    IsSegmentStable m i μ σ θ (L := x :: L) (L' := x :: L') (e, cs) (e, cs')
      (ν.lift (p := Forest.act m q e)) := by
  cases x
  constructor
  · rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      rw [Subgroup.mem_comap, Move.pull_lift]
      exact behindLetter_mem _ (h.pull_mem hg)
    · rintro _ ⟨j, rfl⟩
      exact h.2 e j
  · rintro d (_ | j)
    · rw [headSegment, Move.pull_lift_letterLoop]
      exact letterLoop_mem PUnit.unit (PUnit.unit :: L) (e, cs)
    · by_cases hd : e = d
      · cases hd
        rw [headSegment_cons_self, (hl.self e).merge_natural]
        exact merge_mem _ (h.2 e j)
      · rw [headSegment_cons_ne hd, hl.exchange_natural (Ne.symm hd), Move.pull_lift]
        exact hl.exchange_mem (Ne.symm hd) _ (behindLetter_mem _ (h.2 d (j + 1)))

/-- **A merge keeps the twists of segments.** -/
theorem HasColourLaws.isSegmentStable_merge (hl : HasColourLaws m μ σ θ) (x : PUnit.{o + 1})
    (c : Fin q) (L : List PUnit.{o + 1}) (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ (L := x :: x :: L) (L' := x :: L) (c, c, cs) (c, cs)
      (Move.merge (Forest.openForest m i q cs) (μ c)) := by
  cases x
  refine ⟨Subgroup.map_le_iff_le_comap.2 fun g hg => merge_mem _ hg, ?_⟩
  rintro d (_ | j)
  · rw [headSegment, Move.pull_lift_letterLoop]
    exact letterLoop_mem PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs)
  · by_cases hd : c = d
    · cases hd
      rw [headSegment_cons_self, (hl.self c).merge_assoc]
      have g := headSegment_mem (m := m) (i := i) (μ := μ) (σ := σ) (θ := θ) (c := c)
        PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs) (j + 2)
      rw [headSegment_cons_self, headSegment_cons_self] at g
      exact g
    · have k := congrArg
        (Move.exchange (cons (Forest.act m q c) (Forest.openForest m i q cs)) (σ d c)).pull
        (hl.merge_exchange hd (Forest.openForest m i q cs)
          (behindLetter (Forest.act m q c) _ (headSegment m i d μ σ θ L cs (j + 1))))
      rw [hl.pull_exchange_exchange hd, Move.pull_merge_behind, Move.pull_lift] at k
      rw [headSegment_cons_ne hd, ← k]
      have g := headSegment_mem (m := m) (i := i) (μ := μ) (σ := σ) (θ := θ) (c := d)
        PUnit.unit (PUnit.unit :: PUnit.unit :: L) (c, c, cs) (j + 1)
      rw [headSegment_cons_ne hd, headSegment_cons_ne hd] at g
      exact g

end BordismPresentation.Push
