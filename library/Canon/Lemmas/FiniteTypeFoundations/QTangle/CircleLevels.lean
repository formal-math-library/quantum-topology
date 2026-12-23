/-
A braid closed by a maximum and a minimum on its two last strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BraidValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture

/-!
# A circle threaded into a pure braid

A maximum above and a minimum below a pure braid, both on its two last strands, make one circle
of these strands and leave the others arcs that run straight through. The value of such a
diagram is that of the braid, the last strand being the first piece of the circle and the strand
before it the second.

## Main definitions

* `FiniteTypeFoundations.circleWord`: a word and a pair to its right.
* `FiniteTypeFoundations.capLevel`, `cupLevel`: the maximum and the minimum on this pair.
* `FiniteTypeFoundations.circlePieces`: the strands as pieces of the components.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_circleComponents`: the components and the value.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)
open Kontsevich (Level)
open Autonomous.WordCat (Slab Gen)

/-- A bracketing with one more point to its right. -/
def leafAfter (t : NonAssocWord Unit) : FreeMagma Unit :=
  WithOne.recOneCoe (.of ()) (fun a => a * .of ()) t

theorem length_leafAfter (t : NonAssocWord Unit) : (leafAfter t).length = t.length + 1 := by
  induction t using WithOne.recOneCoe with
  | one => rfl
  | coe a => rfl

theorem substAt_leafAfter (v t : NonAssocWord Unit) :
    NonAssocWord.substAt v (leafAfter t) t.length = t * v := by
  induction t using WithOne.recOneCoe with
  | one => exact (one_mul v).symm
  | coe a =>
    show (if a.length < a.length then _ else _) = _
    rw [if_neg (lt_irrefl _), NonAssocWord.length_coe, Nat.sub_self]
    rfl

/-- The word `t` and to its right a pair directed upwards and downwards. -/
abbrev circleWord (t : NonAssocWord Bool) : NonAssocWord Bool := t * (.of true * .of false)

theorem signList_circleWord (t : NonAssocWord Bool) :
    Level.signList (circleWord t) = Level.signList t ++ [true, false] := by
  rw [circleWord, Level.signList_mul]
  rfl

theorem length_unsigned (t : NonAssocWord Bool) :
    (Level.unsigned t).length = (Level.signList t).length :=
  (QTangleDecomposition.length_signList t).symm

/-- A maximum to the right of the word `t`. -/
def capLevel (t : NonAssocWord Bool) : Level where
  shape := .cap (leafAfter (Level.unsigned t)) (Level.signList t).length
    (hi := by rw [length_leafAfter, length_unsigned]; omega)
  top := t
  bottom := circleWord t
  unsigned_top := by
    show _ = NonAssocWord.substAt 1 _ _
    rw [← length_unsigned, substAt_leafAfter, mul_one]
  unsigned_bottom := by
    show _ = NonAssocWord.substAt _ _ _
    rw [← length_unsigned, substAt_leafAfter, circleWord, Level.unsigned_mul]
    rfl
  oriented := by
    rw [signList_circleWord]
    simp only [Level.Shape.row, length_leafAfter, length_unsigned, Nat.add_sub_cancel,
      Nat.sub_self, List.replicate_zero, List.append_nil]
    conv_lhs => arg 2; rw [← List.append_nil (Level.signList t)]
    rw [orientedRow_replicate_id_append]
    rfl

/-- A minimum to the right of the word `t`. -/
def cupLevel (t : NonAssocWord Bool) : Level where
  shape := .cup (leafAfter (Level.unsigned t)) (Level.signList t).length
    (hi := by rw [length_leafAfter, length_unsigned]; omega)
  top := circleWord t
  bottom := t
  unsigned_top := (capLevel t).unsigned_bottom
  unsigned_bottom := (capLevel t).unsigned_top
  oriented := by
    rw [signList_circleWord]
    simp only [Level.Shape.row, length_leafAfter, length_unsigned, Nat.add_sub_cancel,
      Nat.sub_self, List.replicate_zero, List.append_nil]
    conv_lhs => arg 3; rw [← List.append_nil (Level.signList t)]
    rw [orientedRow_replicate_id_append]
    rfl

/-- The pictures of the maximum and of the minimum. -/
theorem levelSlab_capLevel (t : NonAssocWord Bool) :
    levelSlab (capLevel t) = some ⟨boundarySigns t, Gen.cap (S := TangleB.RibbonCat.sig) true, []⟩ ∧
      levelSlab (cupLevel t) =
        some ⟨boundarySigns t, Gen.cup (S := TangleB.RibbonCat.sig) false, []⟩ := by
  have h1 : (Level.signList t).map not =
      ((Level.signList t).map not).take (Level.signList t).length :=
    (List.take_of_length_le (by simp)).symm
  constructor <;>
    simp [levelSlab, capLevel, cupLevel, signList_circleWord, boundarySigns, ← h1,
      List.getD_eq_getElem?_getD]

/-- The component of a strand of the braid: the two last strands make the circle. -/
def circleThread (n : ℕ) (a : Fin (n + 2)) : Fin n ⊕ Fin 1 :=
  if h : a.val < n then .inl ⟨a.val, h⟩ else .inr 0

/-- The strands as pieces: an arc has one, the circle the last strand and then the one before. -/
def circlePieces {n : ℕ} {X : Type} (e : Fin n ⊕ Fin 1 → X) (a : Fin (n + 2)) : X × ℕ :=
  (e (circleThread n a), if a.val = n then 1 else 0)

theorem circlePieces_injective {n : ℕ} {X : Type} {e : Fin n ⊕ Fin 1 → X}
    (he : Function.Injective e) : Function.Injective (circlePieces e) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h1 := he h1
  unfold circleThread at h1
  apply Fin.ext
  split_ifs at h1 h2 <;> simp only [Sum.inl.injEq, Fin.mk.injEq] at h1 <;> omega

namespace QTangleDecomposition

variable {X Z : Type}

/-- The strand of the braid through a point of the braid with its maximum and minimum. -/
def circleStrand (G : QTangleDecomposition Z) (N : ℕ) [NeZero N] (s : ℕ × ℕ) : Fin N :=
  G.strandNumber N (min (s.1 - 1) G.levels.length, s.2)

/-- The time at which a component passes a point of the strand `a`. -/
def circleTime (L n : ℕ) (r : ℕ → Bool) (a : ℕ) (j : ℕ) : ℕ :=
  if a = n then 2 * L + 3 - j
  else if a = n + 1 then j
  else if r a then j else L + 2 - j

variable {t : NonAssocWord Bool} {E : QTangleDecomposition X} {G : QTangleDecomposition Z} {n : ℕ}
  (hn : (Level.signList t).length = n)
  (hE : E.levels = capLevel t :: (G.levels ++ [cupLevel t])) (hEt : E.top = t)
  (hGt : G.top = circleWord t) (hD : IsBraidWord G.slabWord)
  (hpure : (G.levels.map fun l : Level => l.shape.stepPerm (n + 2) [] [] 0).prod = 1)

include hE hEt hGt in
theorem dirs_circleLevels :
    (QTangle.dirs E.top E.levels).getD 0 [] = Level.signList t ∧
      (∀ j ≤ G.levels.length, (QTangle.dirs E.top E.levels).getD (j + 1) [] =
        (QTangle.dirs G.top G.levels).getD j []) ∧
      (QTangle.dirs E.top E.levels).getD (G.levels.length + 2) [] = Level.signList t := by
  have e : QTangle.dirs E.top E.levels =
      Level.signList t :: (QTangle.dirs G.top G.levels ++ [Level.signList t]) := by
    simp [QTangle.dirs, hE, hEt, hGt, capLevel, cupLevel]
  have hlen : (QTangle.dirs G.top G.levels).length = G.levels.length + 1 := by simp [QTangle.dirs]
  refine ⟨by rw [e]; rfl, fun j hj => ?_, ?_⟩
  · rw [e, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]
  · rw [e, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl

include hn hE hEt hGt hD in
theorem mem_points_circleLevels {s : ℕ × ℕ} :
    s ∈ QTangle.points E.top E.levels ↔
      (s.1 = 0 ∧ s.2 < n) ∨ (1 ≤ s.1 ∧ s.1 ≤ G.levels.length + 1 ∧ s.2 < n + 2) ∨
        (s.1 = G.levels.length + 2 ∧ s.2 < n) := by
  obtain ⟨h0, hmid, hlast⟩ := dirs_circleLevels hE hEt hGt
  have hlen : E.levels.length = G.levels.length + 2 := by simp [hE]
  have hN : (Level.signList G.top).length = n + 2 := by simp [hGt, signList_circleWord, hn]
  rw [mem_points_iff, hlen]
  obtain ⟨j, i⟩ := s
  dsimp only
  constructor
  · rintro ⟨hj, hi⟩
    rcases j with _ | j
    · exact Or.inl ⟨rfl, by rwa [h0, hn] at hi⟩
    · rcases Nat.lt_or_ge G.levels.length j with hj' | hj'
      · obtain rfl : j = G.levels.length + 1 := by omega
        exact Or.inr (Or.inr ⟨rfl, by rwa [hlast, hn] at hi⟩)
      · rw [hmid j hj', length_dirs_eq hD hj', hN] at hi
        exact Or.inr (Or.inl ⟨by omega, by omega, hi⟩)
  · rintro (⟨rfl, hi⟩ | ⟨h1, h2, hi⟩ | ⟨rfl, hi⟩)
    · exact ⟨by omega, by rwa [h0, hn]⟩
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact ⟨by omega, by rwa [hmid j (by omega), length_dirs_eq hD (by omega), hN]⟩
    · exact ⟨le_rfl, by rwa [hlast, hn]⟩

include hn hE hEt hGt hD hpure in
/-- The direction at a point is that of its strand, and outside the braid the strand keeps the
number of the point. -/
theorem circleStrand_spec {s : ℕ × ℕ} (hs : s ∈ QTangle.points E.top E.levels) :
    E.isUp s =
        (Level.signList (circleWord t)).getD (G.circleStrand (n + 2) s : ℕ) false ∧
      ((s.1 ≤ 1 ∨ G.levels.length + 1 ≤ s.1) → (G.circleStrand (n + 2) s : ℕ) = s.2) := by
  obtain ⟨h0, hmid, hlast⟩ := dirs_circleLevels hE hEt hGt
  have hN : (Level.signList G.top).length = n + 2 := by simp [hGt, signList_circleWord, hn]
  have houter : (s.1 ≤ 1 ∨ G.levels.length + 1 ≤ s.1) → s.2 < n + 2 →
      (G.circleStrand (n + 2) s : ℕ) = s.2 := by
    intro h hi
    rcases h with h | h
    · simp [circleStrand, strandNumber, show s.1 - 1 = 0 by omega, hi]
    · simp [circleStrand, strandNumber,
        show min (s.1 - 1) G.levels.length = G.levels.length by omega,
        hi, hpure]
  have htop : ∀ a : ℕ, G.isUp (0, a) = (Level.signList (circleWord t)).getD a false := fun a => by
    simp [QTangleDecomposition.isUp, QTangle.isUp, QTangle.dirs, hGt]
  rcases (mem_points_circleLevels hn hE hEt hGt hD).mp hs with ⟨h, hi⟩ | ⟨h1, h2, hi⟩ | ⟨h, hi⟩
  · refine ⟨?_, fun _ => houter (by omega) (by omega)⟩
    rw [houter (by omega) (by omega), show E.isUp s = (Level.signList t).getD s.2 false by
      simp [QTangleDecomposition.isUp, QTangle.isUp, h, h0, -List.getD_eq_getElem?_getD],
      signList_circleWord,
      List.getD_append _ _ _ _ (by omega)]
  · refine ⟨?_, fun h => houter h hi⟩
    obtain ⟨j, hj⟩ : ∃ k, s.1 = k + 1 := ⟨s.1 - 1, by omega⟩
    have hjL : j ≤ G.levels.length := by omega
    rw [show E.isUp s = G.isUp (j, s.2) by
        simp [QTangleDecomposition.isUp, QTangle.isUp, hj, hmid j hjL, -List.getD_eq_getElem?_getD],
      isUp_strandNumber hD hN hjL hi, htop]
    simp [circleStrand, hj, Nat.min_eq_left hjL]
  · refine ⟨?_, fun _ => houter (by omega) (by omega)⟩
    rw [houter (by omega) (by omega), show E.isUp s = (Level.signList t).getD s.2 false by
      simp [QTangleDecomposition.isUp, QTangle.isUp, h, hlast, -List.getD_eq_getElem?_getD],
      signList_circleWord,
      List.getD_append _ _ _ _ (by omega)]

include hn hE hEt hGt hD hpure in
/-- **A step along a component**: along a strand, or round the maximum or the minimum. -/
theorem circle_step {s u : ℕ × ℕ} (hs : s ∈ QTangle.points E.top E.levels)
    (he : QTangle.next? E.top E.levels s = some u) :
    (G.circleStrand (n + 2) u = G.circleStrand (n + 2) s ∧
        if E.isUp s then u.1 + 1 = s.1 else u.1 = s.1 + 1) ∨
      (s = (1, n) ∧ u = (1, n + 1)) ∨
      (s = (G.levels.length + 1, n + 1) ∧ u = (G.levels.length + 1, n)) := by
  have hlen : E.levels.length = G.levels.length + 2 := by simp [hE]
  have hN : (Level.signList G.top).length = n + 2 := by simp [hGt, signList_circleWord, hn]
  have hspec := fun {s : ℕ × ℕ} (hs : s ∈ QTangle.points E.top E.levels) =>
    circleStrand_spec hn hE hEt hGt hD hpure hs
  have hmp := fun {s : ℕ × ℕ} => mem_points_circleLevels hn hE hEt hGt hD (s := s)
  have hends : ∀ j i, j ≤ 1 ∨ G.levels.length + 1 ≤ j → (j, i) ∈ QTangle.points E.top E.levels →
      (G.circleStrand (n + 2) (j, i) : ℕ) = i := fun j i h hm => (hspec hm).2 h
  obtain ⟨j, hj, x, hx, hdir, rfl, rfl⟩ := QTangle.exists_end_of_next? E.joins hs he
  change E.isUp (QTangle.exitPoint j x) = (!x.1) at hdir
  -- the end and the one to which it leads, along a strand
  have along : ∀ {p q : ℕ}, (x = (true, p) ∧ Diagram.simpleThrough E.levels[j].shape.row x =
        (false, q)) ∨ (x = (false, q) ∧ Diagram.simpleThrough E.levels[j].shape.row x = (true, p)) →
      (G.circleStrand (n + 2) (j, p) : ℕ) = G.circleStrand (n + 2) (j + 1, q) →
      G.circleStrand (n + 2)
          (QTangle.exitPoint j (Diagram.simpleThrough E.levels[j].shape.row x)) =
          G.circleStrand (n + 2) (QTangle.exitPoint j x) ∧
        if E.isUp (QTangle.exitPoint j x) then
          (QTangle.exitPoint j (Diagram.simpleThrough E.levels[j].shape.row x)).1 + 1 =
            (QTangle.exitPoint j x).1
        else (QTangle.exitPoint j (Diagram.simpleThrough E.levels[j].shape.row x)).1 =
            (QTangle.exitPoint j x).1 + 1 := by
    rintro p q (⟨rfl, h⟩ | ⟨rfl, h⟩) hst <;> rw [h, hdir] <;>
      simp [QTangle.exitPoint, Fin.ext_iff, hst]
  have hm : QTangle.exitPoint j x ∈ QTangle.points E.top E.levels := hs
  obtain ⟨d, i⟩ := x
  have hlen' : (capLevel t).shape.above.length = n ∧ (cupLevel t).shape.below.length = n :=
    ⟨by rw [← (capLevel t).unsigned_top, length_unsigned]; exact hn,
      by rw [← (cupLevel t).unsigned_bottom, length_unsigned]; exact hn⟩
  rcases j with _ | j
  · -- the maximum
    have hsh : E.levels[0].shape = (capLevel t).shape := by simp [hE]
    rw [hsh] at hx ⊢ along
    have hw : (capLevel t).shape.above.length = n := hlen'.1
    cases d
    · rcases Nat.lt_or_ge i n with hi | hi
      · obtain ⟨hthru, -, -⟩ := Level.Shape.simpleThrough_row (l := (capLevel t).shape)
          (p := i) (hw.symm ▸ hi) id
        have hq : (capLevel t).shape.thru i = i := by
          simp [capLevel, Level.Shape.thru, hn, hi]
        rw [hq] at hthru
        have hback := Diagram.simpleThrough_simpleThrough_of_lt (s := (capLevel t).shape.row)
          (x := (true, i)) (by rw [Level.Shape.simpleEnds_row.1, hw]; exact hi)
        rw [hthru] at hback
        refine Or.inl (along (Or.inr ⟨rfl, hback⟩) ?_)
        rw [hends 0 i (by omega) (hmp.mpr (Or.inl ⟨rfl, hi⟩)),
          hends 1 i (by omega) (hmp.mpr (Or.inr (Or.inl ⟨le_rfl, by omega, by omega⟩)))]
      · have hi2 : i < n + 2 := by
          rcases hmp.mp hm with h | h | h <;> simp [QTangle.exitPoint] at h
          omega
        have hth := Level.Shape.simpleThrough_row_cap (leafAfter (Level.unsigned t))
          (Level.signList t).length (hi := by rw [length_leafAfter, length_unsigned]; omega)
        rcases (show i = n ∨ i = n + 1 by omega) with rfl | rfl
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          rw [← hn]
          simp only [capLevel, hth.1]
          rfl
        · exfalso
          rw [(hspec hm).1, (hspec hm).2 (by simp [QTangle.exitPoint])] at hdir
          simp [QTangle.exitPoint, signList_circleWord, List.getD_eq_getElem?_getD, hn] at hdir
    · have hi : i < n := by rwa [Level.Shape.simpleEnds_row.1, hw] at hx
      obtain ⟨hthru, -, -⟩ := Level.Shape.simpleThrough_row (l := (capLevel t).shape)
        (p := i) (hw.symm ▸ hi) id
      rw [show (capLevel t).shape.thru i = i by simp [capLevel, Level.Shape.thru, hn, hi]] at hthru
      refine Or.inl (along (Or.inl ⟨rfl, hthru⟩) ?_)
      rw [hends 0 i (by omega) (hmp.mpr (Or.inl ⟨rfl, hi⟩)),
        hends 1 i (by omega) (hmp.mpr (Or.inr (Or.inl ⟨le_rfl, by omega, by omega⟩)))]
  · rcases Nat.lt_or_ge j G.levels.length with hjL | hjL
    · -- a level of the braid
      have hsh : E.levels[j + 1].shape = G.levels[j].shape := by
        simp [hE, List.getElem_append_left hjL]
      rw [hsh] at hx ⊢ along
      have hl := isBraidWord_levelSlab hD (List.getElem_mem hjL)
      have hw : G.levels[j].shape.above.length = n + 2 := by
        rw [← G.levels[j].unsigned_top, ← length_signList, ← QTangle.getD_dirs_top G.joins hjL,
          length_dirs_eq hD hjL.le, hN]
      have hnum : ∀ k ≤ G.levels.length, ∀ q,
          G.circleStrand (n + 2) (k + 1, q) = G.strandNumber (n + 2) (k, q) := fun k hk q => by
        simp [circleStrand, Nat.min_eq_left hk]
      have hfwd : ∀ p < n + 2,
          Diagram.simpleThrough G.levels[j].shape.row (true, p) =
            (false, G.levels[j].shape.thru p) ∧
          (G.circleStrand (n + 2) (j + 1, p) : ℕ) =
            G.circleStrand (n + 2) (j + 1 + 1, G.levels[j].shape.thru p) := fun p hp => by
        obtain ⟨-, -, h3, -, -⟩ := strand_step hD hN hjL hp
        exact ⟨(Level.Shape.simpleThrough_row (hw.symm ▸ hp) (not_isCupEnd hl p).1).1,
          by rw [hnum j hjL.le, hnum (j + 1) hjL, h3]⟩
      cases d
      · have hi : i < G.levels[j].shape.below.length := by
          rwa [Level.Shape.simpleEnds_row.2] at hx
        obtain ⟨p, hp, -, rfl⟩ := Level.Shape.exists_thru_eq hi (not_isCupEnd hl i).2.1
        rw [hw] at hp
        obtain ⟨h1, h2⟩ := hfwd p hp
        have hback := Diagram.simpleThrough_simpleThrough_of_lt (s := G.levels[j].shape.row)
          (x := (true, p)) (by rw [Level.Shape.simpleEnds_row.1, hw]; exact hp)
        rw [h1] at hback
        exact Or.inl (along (Or.inr ⟨rfl, hback⟩) h2)
      · rw [Level.Shape.simpleEnds_row.1, hw] at hx
        obtain ⟨h1, h2⟩ := hfwd i hx
        exact Or.inl (along (Or.inl ⟨rfl, h1⟩) h2)
    · -- the minimum
      obtain rfl : j = G.levels.length := by omega
      have hsh : E.levels[G.levels.length + 1].shape = (cupLevel t).shape := by simp [hE]
      rw [hsh] at hx ⊢ along
      have hw : (cupLevel t).shape.below.length = n := hlen'.2
      have hwa : (cupLevel t).shape.above.length = n + 2 := by
        rw [← (cupLevel t).unsigned_top, ← length_signList]
        simp [cupLevel, signList_circleWord, hn]
      have hfwd : ∀ p < n, Diagram.simpleThrough (cupLevel t).shape.row (true, p) = (false, p) ∧
          (G.circleStrand (n + 2) (G.levels.length + 1, p) : ℕ) =
            G.circleStrand (n + 2) (G.levels.length + 1 + 1, p) := fun p hp => by
        obtain ⟨hthru, -, -⟩ := Level.Shape.simpleThrough_row (l := (cupLevel t).shape)
          (p := p) (by omega) (by simp [cupLevel, Level.Shape.IsCupEnd, hn]; omega)
        rw [show (cupLevel t).shape.thru p = p by simp [cupLevel, Level.Shape.thru, hn, hp]]
          at hthru
        exact ⟨hthru, by
          rw [hends _ _ (by omega) (hmp.mpr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩))),
            hends _ _ (by omega) (hmp.mpr (Or.inr (Or.inr ⟨rfl, hp⟩)))]⟩
      cases d
      · have hi : i < n := by rwa [Level.Shape.simpleEnds_row.2, hw] at hx
        obtain ⟨h1, h2⟩ := hfwd i hi
        have hback := Diagram.simpleThrough_simpleThrough_of_lt (s := (cupLevel t).shape.row)
          (x := (true, i)) (by rw [Level.Shape.simpleEnds_row.1, hwa]; omega)
        rw [h1] at hback
        exact Or.inl (along (Or.inr ⟨rfl, hback⟩) h2)
      · rw [Level.Shape.simpleEnds_row.1, hwa] at hx
        rcases Nat.lt_or_ge i n with hi | hi
        · obtain ⟨h1, h2⟩ := hfwd i hi
          exact Or.inl (along (Or.inl ⟨rfl, h1⟩) h2)
        · have hth := Level.Shape.simpleThrough_row_cup (leafAfter (Level.unsigned t))
            (Level.signList t).length (hi := by rw [length_leafAfter, length_unsigned]; omega)
          dsimp only at hx
          rcases (show i = n ∨ i = n + 1 by omega) with rfl | rfl
          · exfalso
            rw [(hspec hm).1, (hspec hm).2 (by simp [QTangle.exitPoint])] at hdir
            simp [QTangle.exitPoint, signList_circleWord, List.getD_eq_getElem?_getD, hn] at hdir
          · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
            rw [← hn]
            simp only [cupLevel, hth.2]
            rfl

variable [DecidableEq X]

include hn hE hEt hGt hD hpure in
/-- **The components and the value of a braid with a circle threaded into it.** -/
theorem exists_circleComponents :
    ∃ e : Fin n ⊕ Fin 1 ≃ X,
      (∀ i : Fin n, E.closed (e (.inl i)) = false ∧
        E.entryPlace (e (.inl i)) = (!(Level.signList t).getD i.val false, i.val) ∧
        E.exitPlace (e (.inl i)) = ((Level.signList t).getD i.val false, i.val)) ∧
      E.closed (e (.inr 0)) = true ∧
      (∀ a : Fin (n + 2), (1, a.val) ∈ E.walk (e (circleThread n a))) ∧
      (∀ x, E.numMinima (e x) = if Sum.isRight x then 1 else 0) ∧
      ∀ {R : Type} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
        (hΦ : IsAssociator R Φ),
        E.compositeValue Φ = glue R (circlePieces e)
          (fun a => !(Level.signList (circleWord t)).getD a.val false)
          ((G.levels.map fun l : Level => l.shape.stepEl hΦ (n + 2) [] [] 0).prod).left.val := by
  set L := G.levels.length with hL
  set τ := G.circleStrand (n + 2) with hτ
  set r : ℕ → Bool := fun a => !(Level.signList (circleWord t)).getD a false with hr
  set φ : ℕ × ℕ → ℕ := fun s => circleTime L n r (τ s) s.1 with hφ
  set cls : ℕ × ℕ → Fin n ⊕ Fin 1 := fun s => circleThread n (τ s) with hcls
  have hN : (Level.signList G.top).length = n + 2 := by simp [hGt, signList_circleWord, hn]
  have hlen : E.levels.length = L + 2 := by simp [hE, hL]
  have hmp := fun {s : ℕ × ℕ} => mem_points_circleLevels hn hE hEt hGt hD (s := s)
  have hspec := fun {s : ℕ × ℕ} (hs : s ∈ QTangle.points E.top E.levels) =>
    circleStrand_spec hn hE hEt hGt hD hpure hs
  have hrn : r n = false ∧ r (n + 1) = true := by
    simp [hr, signList_circleWord, List.getD_eq_getElem?_getD, hn]
  have hup : ∀ s ∈ QTangle.points E.top E.levels, E.isUp s = !r (τ s) := fun s hs => by
    rw [(hspec hs).1]
    simp [hr, hτ]
  have hext : ∀ s ∈ QTangle.points E.top E.levels, n ≤ (τ s : ℕ) → 1 ≤ s.1 ∧ s.1 ≤ L + 1 := by
    intro s hs h
    rcases hmp.mp hs with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · have e : (τ s : ℕ) = s.2 := (hspec hs).2 (Or.inl (by omega))
      omega
    · exact ⟨h1, h2⟩
    · have e : (τ s : ℕ) = s.2 := (hspec hs).2 (Or.inr (by omega))
      omega
  have hcirc : ∀ {s}, cls s = .inr 0 ↔ n ≤ (τ s : ℕ) := fun {s} => by
    simp only [hcls, circleThread]
    split_ifs with h <;> simp <;> omega
  have hstep : ∀ {s u}, s ∈ QTangle.points E.top E.levels →
      QTangle.next? E.top E.levels s = some u →
      cls u = cls s ∧ (φ u = φ s + 1 ∨ u = (1, n + 1)) := by
    intro s u hs he
    have hu := (QTangle.next?_some E.joins hs he).1
    rcases circle_step hn hE hEt hGt hD hpure hs he with ⟨e, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨congrArg (circleThread n) e, Or.inl ?_⟩
      rw [hup s hs] at h
      have e' : τ u = τ s := e
      have b1 := hext s hs
      have b2 := hext u hu
      have b3 : s.1 ≤ L + 2 ∧ u.1 ≤ L + 2 :=
        ⟨hlen ▸ (mem_points_iff.mp hs).1, hlen ▸ (mem_points_iff.mp hu).1⟩
      rw [e'] at b2
      simp only [hφ, circleTime, e']
      rcases eq_or_ne (τ s : ℕ) n with h1 | h1
      · simp only [h1, hrn, Bool.not_false, if_true] at h b1 b2 ⊢
        omega
      · rcases eq_or_ne (τ s : ℕ) (n + 1) with h2 | h2
        · simp only [h2, hrn, Bool.not_true, Bool.false_eq_true, if_false, if_true,
            Nat.succ_ne_self] at h ⊢
          omega
        · simp only [if_neg h1, if_neg h2]
          cases hc : r (τ s) <;> simp [hc] at h ⊢ <;> omega
    · have e1 : (τ (1, n) : ℕ) = n := (hspec hs).2 (Or.inl le_rfl)
      have e2 : (τ (1, n + 1) : ℕ) = n + 1 := (hspec hu).2 (Or.inl le_rfl)
      exact ⟨(hcirc.mpr (by omega)).trans (hcirc.mpr (by omega)).symm, Or.inr rfl⟩
    · rw [← hL] at *
      have e1 : (τ (L + 1, n) : ℕ) = n := (hspec hu).2 (Or.inr le_rfl)
      have e2 : (τ (L + 1, n + 1) : ℕ) = n + 1 := (hspec hs).2 (Or.inr le_rfl)
      refine ⟨(hcirc.mpr (by omega)).trans (hcirc.mpr (by omega)).symm, Or.inl ?_⟩
      simp only [hφ, circleTime, e1, e2, if_true, Nat.succ_ne_self, if_false]
      omega
  have hclsConst : ∀ x, ∀ s ∈ E.walk x, cls s = cls ((E.walk x).headD (0, 0)) := by
    intro x s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    induction k with
    | zero => simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
    | succ k ih =>
      rw [← ih (by omega) (List.getElem_mem _)]
      exact (hstep ((E.walk_nodup x).2 _ (List.getElem_mem _))
        ((E.isOrbit_walk x).map_getElem k hk)).1
  have harc : ∀ x, E.closed x = false → ∃ i : Fin n,
      cls ((E.walk x).headD (0, 0)) = .inl i ∧
        (E.walk x).headD (0, 0) = (if r i then 0 else L + 2, i.val) := by
    intro x hx
    have hp := (E.walk_nodup x).2 _ (E.walk_head_mem x)
    have hen := (E.walk_arc x hx).1
    generalize (E.walk x).headD (0, 0) = s at hp hen
    obtain ⟨j, i⟩ := s
    have hu := hup _ hp
    change QTangle.isUp E.top E.levels (j, i) = _ at hu
    simp only [QTangle.enters, hu, hlen, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_not, Bool.not_eq_true'] at hen
    have hj : j = 0 ∨ j = L + 2 := hen.imp And.left And.left
    have hi : i < n := by
      rcases hmp.mp hp with ⟨-, h⟩ | ⟨h1, h2, -⟩ | ⟨-, h⟩ <;>
        first | exact h | (dsimp only at h1 h2; omega)
    have hτi : (τ (j, i) : ℕ) = i := (hspec hp).2 (by dsimp only; omega)
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · simp [hcls, circleThread, hτi, hi]
    · rw [hτi] at hen
      rcases hen with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
  have hcircle : ∀ x, E.closed x = true → (E.walk x).headD (0, 0) = (1, n + 1) := by
    intro x hx
    obtain ⟨y, hy, hyd⟩ := QTangle.exists_downward_of_cycle E.joins (hx ▸ E.isOrbit_walk x)
    obtain ⟨hh', -⟩ := E.walk_start x hx y hy hyd
    have hne := E.walk_ne_nil x
    have hhd : ∀ d, (E.walk x).headD d = (E.walk x).head hne := fun d => by
      rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne, Option.getD_some]
    have hh : E.isUp ((E.walk x).headD (0, 0)) = false := by
      rw [hhd] at hh' ⊢
      exact hh'
    have hlast : QTangle.next? E.top E.levels ((E.walk x).getLast hne) =
        some ((E.walk x).headD (0, 0)) := by
      have h := congrArg List.getLast? (E.walk_circle x hx)
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
      simp only [hal, List.getLast?_map, List.rotate_cons_succ, List.rotate_zero,
        List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a l)] at h
      simpa [hal] using h
    rcases circle_step hn hE hEt hGt hD hpure ((E.walk_nodup x).2 _ (List.getLast_mem hne))
        hlast with ⟨e, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exfalso
      have hup' : E.isUp ((E.walk x).getLast hne) = E.isUp ((E.walk x).headD (0, 0)) := by
        rw [hup _ ((E.walk_nodup x).2 _ (List.getLast_mem hne)),
          hup _ ((E.walk_nodup x).2 _ (E.walk_head_mem x))]
        exact congrArg (fun a : Fin (n + 2) => !r a) e.symm
      rw [hup', hh] at h
      obtain ⟨-, hmin⟩ := E.walk_start x hx _ (List.getLast_mem hne)
        ((show E.isUp _ = false from hup'.trans hh))
      rw [hhd] at hmin h
      simp only [Bool.false_eq_true, if_false] at hmin h
      omega
    · exact h
    · exfalso
      have hm := (E.walk_nodup x).2 _ (E.walk_head_mem x)
      rw [h] at hm
      rw [h] at hh
      have hu := (hup _ hm).symm.trans hh
      rw [show (τ (L + 1, n) : ℕ) = n from (hspec hm).2 (Or.inr le_rfl), hrn.1] at hu
      cases hu
  have hclosed : ∀ x, E.closed x = (cls ((E.walk x).headD (0, 0))).isRight ∧
      (E.closed x = true → cls ((E.walk x).headD (0, 0)) = .inr 0) := by
    intro x
    cases hx : E.closed x
    · obtain ⟨i, hi, -⟩ := harc x hx
      exact ⟨by rw [hi]; rfl, fun h => absurd h Bool.false_ne_true⟩
    · have hm := (E.walk_nodup x).2 _ (E.walk_head_mem x)
      have : cls ((E.walk x).headD (0, 0)) = .inr 0 := by
        rw [hcircle x hx] at hm ⊢
        exact hcirc.mpr (by
          rw [show (τ (1, n + 1) : ℕ) = n + 1 from (hspec hm).2 (Or.inl le_rfl)]; omega)
      exact ⟨by rw [this]; rfl, fun _ => this⟩
  set κ : X → Fin n ⊕ Fin 1 := fun x => cls ((E.walk x).headD (0, 0)) with hκ
  have hcomp : ∀ {s} (hs : s ∈ QTangle.points E.top E.levels),
      κ (E.componentOf ⟨s, hs⟩) = cls s := fun hs =>
    (hclsConst _ _ ((E.componentOf_eq_iff ⟨_, hs⟩ _).mp rfl)).symm
  have hinj : Function.Injective κ := by
    intro x y h
    have hx := (hclosed x).1
    have hy := (hclosed y).1
    simp only [hκ] at h
    rw [h] at hx
    suffices he : (E.walk x).headD (0, 0) = (E.walk y).headD (0, 0) from
      (E.covers _ ((E.walk_nodup x).2 _ (E.walk_head_mem x))).unique (E.walk_head_mem x)
        (he ▸ E.walk_head_mem y)
    cases hc : E.closed x
    · obtain ⟨i, hi, hhead⟩ := harc x hc
      obtain ⟨i', hi', hhead'⟩ := harc y (hy.trans (hx.symm.trans hc))
      rw [hhead, hhead', Sum.inl.inj (hi.symm.trans (h.trans hi'))]
    · rw [hcircle x hc, hcircle y (hy.trans (hx.symm.trans hc))]
  have hsurj : Function.Surjective κ := by
    intro z
    obtain ⟨s, hs, e⟩ : ∃ s, ∃ hs : s ∈ QTangle.points E.top E.levels, cls s = z := by
      rcases z with i | z
      · refine ⟨(0, i.val), hmp.mpr (Or.inl ⟨rfl, i.isLt⟩), ?_⟩
        have e : (τ (0, i.val) : ℕ) = i :=
          (hspec (hmp.mpr (Or.inl ⟨rfl, i.isLt⟩))).2 (Or.inl (Nat.zero_le _))
        simp [hcls, circleThread, e]
      · have hm : ((1 : ℕ), n + 1) ∈ QTangle.points E.top E.levels :=
          hmp.mpr (Or.inr (Or.inl ⟨le_rfl, by omega, by omega⟩))
        refine ⟨_, hm, ?_⟩
        rw [Subsingleton.elim z 0]
        exact hcirc.mpr (by
          rw [show (τ (1, n + 1) : ℕ) = n + 1 from (hspec hm).2 (Or.inl le_rfl)]; omega)
    exact ⟨_, (hcomp hs).trans e⟩
  let e : Fin n ⊕ Fin 1 ≃ X := (Equiv.ofBijective κ ⟨hinj, hsurj⟩).symm
  have he : ∀ x, e (κ x) = x := fun x => (Equiv.ofBijective κ ⟨hinj, hsurj⟩).symm_apply_apply x
  have heκ : ∀ z, κ (e z) = z := fun z => (Equiv.ofBijective κ ⟨hinj, hsurj⟩).apply_symm_apply z
  have hmemW : ∀ s ∈ QTangle.points E.top E.levels, s ∈ E.walk (e (cls s)) := fun s hs => by
    rw [← hcomp hs, he]
    exact (E.componentOf_eq_iff ⟨s, hs⟩ _).mp rfl
  have htime : ∀ x k (hk : k < (E.walk x).length),
      φ (E.walk x)[k] = φ ((E.walk x).headD (0, 0)) + k := by
    intro x k hk
    induction k with
    | zero => simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
    | succ k ih =>
      obtain ⟨hc, h | h⟩ := hstep ((E.walk_nodup x).2 _ (List.getElem_mem _))
        ((E.isOrbit_walk x).map_getElem k hk)
      · rw [h, ih (by omega)]
        omega
      · exfalso
        cases hx : E.closed x
        · obtain ⟨i, hi, -⟩ := harc x hx
          have hm := (E.walk_nodup x).2 _ (List.getElem_mem hk)
          have := hclsConst x _ (List.getElem_mem hk)
          rw [hi, h, hcirc.mpr (by
            rw [show (τ (1, n + 1) : ℕ) = n + 1 from (hspec (h ▸ hm)).2 (Or.inl le_rfl)]; omega)]
            at this
          cases this
        · have h0 := hcircle x hx
          rw [← h, List.headD_eq_head?_getD, List.head?_eq_getElem?,
            List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
          exact absurd ((E.walk_nodup x).1.getElem_inj_iff.mp h0) (by omega)
  refine ⟨e, fun i => ?_, ?_, fun a => ?_, fun x => ?_, fun {R} _ _ {Φ} hΦ => ?_⟩
  · have hh := (hclosed (e (.inl i))).1
    rw [show cls ((E.walk (e (.inl i))).headD (0, 0)) = .inl i from heκ _] at hh
    have hcl : E.closed (e (.inl i)) = false := hh
    obtain ⟨i', hi', hhead⟩ := harc _ hcl
    obtain rfl : i' = i := Sum.inl.inj (hi'.symm.trans (heκ _))
    have hb : (Level.signList t).getD i'.val false = !r i' := by
      simp [hr, signList_circleWord, hn, List.getD_eq_getElem?_getD, List.getElem?_append_left]
    refine ⟨hcl, ?_, ?_⟩
    · have hm := (E.walk_nodup _).2 _ (E.walk_head_mem (e (.inl i')))
      rw [entryPlace, hup _ hm, hhead]
      rw [hhead] at hm
      rw [show (τ (if r i' then 0 else L + 2, i'.val) : ℕ) = i' from
        (hspec hm).2 (by dsimp only; split_ifs <;> omega), hb]
    · obtain ⟨hm, hl⟩ := And.intro ((E.walk_nodup _).2 _ (E.walk_last_mem (e (.inl i'))))
        (E.last_eq_of_exitPlace hcl)
      have hc := hclsConst _ _ (E.walk_last_mem (e (.inl i')))
      rw [hi'] at hc
      have hτl : (τ ((E.walk (e (.inl i'))).getLastD (0, 0)) : ℕ) = i' := by
        simp only [hcls, circleThread] at hc
        split_ifs at hc with h
        exact congrArg Fin.val (Sum.inl.inj hc)
      refine Prod.ext ?_ ?_
      · show E.isUp _ = _
        rw [hup _ hm, hτl, hb]
      · show ((E.walk (e (.inl i'))).getLastD (0, 0)).2 = _
        rw [← hτl]
        refine ((hspec hm).2 ?_).symm
        rw [hl, hlen]
        split_ifs <;> omega
  · have hh := (hclosed (e (.inr 0))).1
    rwa [show cls ((E.walk (e (.inr 0))).headD (0, 0)) = .inr 0 from heκ _] at hh
  · have hm : ((1 : ℕ), a.val) ∈ QTangle.points E.top E.levels :=
      hmp.mpr (Or.inr (Or.inl ⟨le_rfl, by omega, a.isLt⟩))
    have h := hmemW _ hm
    rwa [show cls (1, a.val) = circleThread n a from
      congrArg (circleThread n) (Fin.ext ((hspec hm).2 (Or.inl le_rfl)))] at h
  · have hcups : cupPoints E.levels = [(L + 1, n)] := by
      rw [hE, show capLevel t :: (G.levels ++ [cupLevel t]) =
          [capLevel t] ++ G.levels ++ [cupLevel t] from rfl,
        cupPoints_append, cupPoints_append,
        cupPoints_eq_nil fun l hl => isBraidWord_levelSlab hD hl]
      simp [cupPoints, capLevel, cupLevel, hn, hL, Nat.add_comm]
    have hm : (L + 1, n) ∈ QTangle.points E.top E.levels :=
      hmp.mpr (Or.inr (Or.inl ⟨by omega, le_rfl, by omega⟩))
    have hc : cls (L + 1, n) = .inr 0 :=
      hcirc.mpr (by rw [show (τ (L + 1, n) : ℕ) = n from (hspec hm).2 (Or.inr le_rfl)])
    have hin : ((L + 1, n) ∈ E.walk (e x)) ↔ x.isRight = true := by
      have h0 := hmemW _ hm
      rw [hc] at h0
      constructor
      · intro h
        rw [e.injective ((E.covers _ hm).unique h h0)]
        rfl
      · intro h
        rcases x with i | z
        · cases h
        · rwa [Subsingleton.elim z 0]
    rw [numMinima_eq_countP, hcups]
    simp [hin]
  · have ht : E.IsThreading τ (circlePieces e) (fun a => r a) := by
      refine ⟨?_, fun s hs => hmemW s hs, ?_, fun s hs => by rw [hup s hs, Bool.not_not]⟩
      · rintro ⟨j, i⟩ hs ⟨j', i'⟩ hs' h rfl
        simp only [hτ, circleStrand] at h
        have hi : i < n + 2 := by rcases hmp.mp hs with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
        have hi' : i' < n + 2 := by rcases hmp.mp hs' with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
        simp only [strandNumber, dif_pos hi, dif_pos hi'] at h
        exact congrArg Fin.val (Equiv.injective _ h)
      · intro s hs s' hs' hsame hlt
        have hc : cls s = cls s' := e.injective hsame
        have h1 := hmemW s hs
        have h2 := hmemW s' hs'
        rw [← hc] at h2
        change (E.walk (e (cls s))).idxOf s < (E.walk (e (cls s))).idxOf s' at hlt
        have t1 := htime _ _ (List.idxOf_lt_length_of_mem h1)
        have t2 := htime _ _ (List.idxOf_lt_length_of_mem h2)
        rw [List.getElem_idxOf] at t1 t2
        have hφlt : φ s < φ s' := by omega
        have b1 : s.1 ≤ L + 2 := hlen ▸ (mem_points_iff.mp hs).1
        have b2 : s'.1 ≤ L + 2 := hlen ▸ (mem_points_iff.mp hs').1
        by_cases hτs : τ s = τ s'
        · refine Or.inr ⟨hτs, ?_⟩
          simp only [hφ, circleTime, ← hτs] at hφlt
          rcases eq_or_ne (τ s : ℕ) n with h | h
          · rw [h, hrn.1]
            simp only [h, if_true] at hφlt
            simp only [Bool.false_eq_true, if_false]
            omega
          · rcases eq_or_ne (τ s : ℕ) (n + 1) with h' | h'
            · rw [h', hrn.2]
              simp only [h', if_true, Nat.succ_ne_self, if_false] at hφlt
              simpa using hφlt
            · simp only [if_neg h, if_neg h'] at hφlt
              cases hc : r (τ s) <;> simp [hc] at hφlt ⊢ <;> omega
        · refine Or.inl ?_
          simp only [hcls, circleThread] at hc
          have hne : (τ s : ℕ) ≠ τ s' := fun h => hτs (Fin.ext h)
          split_ifs at hc with ha hb
          · exact absurd (congrArg Fin.val (Sum.inl.inj hc)) hne
          have e1 := hext s hs (by omega)
          have e2 := hext s' hs' (by omega)
          have := (τ s).isLt
          have := (τ s').isLt
          show (if (τ s : ℕ) = n then 1 else 0) < if (τ s' : ℕ) = n then 1 else 0
          simp only [hφ, circleTime] at hφlt
          split_ifs at hφlt ⊢ <;> omega
    rw [ht.compositeValue_eq (circlePieces_injective e.injective) Φ,
      ← prod_value_strandNumber hD hN hΦ]
    refine congrArg _ ?_
    have hw : ∀ l : Level, l = capLevel t ∨ l = cupLevel t → ∀ f,
        pull R (ι := Fin l.shape.width) (κ := Fin (n + 2)) f (l.shape.value Φ) = 1 := by
      rintro l (rfl | rfl) f <;> exact map_one _
    let g : ℕ → CompletedChordAlgebra R (Fin (n + 2)) := fun j =>
      if h : j < E.levels.length then
        pull R (E.threadPlace τ ⟨j, h⟩) (E.levels[j].shape.value Φ) else 1
    rw [List.ofFn_congr hlen, List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.prod_concat]
    rw [hw _ (Or.inl (by simp [hE])), one_mul, hw _ (Or.inr (by simp [hE, hL])), mul_one]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    have hlev : ∀ (h : j.val + 1 < E.levels.length), E.levels[j.val + 1] = G.levels[j] :=
        fun h => by
      simp [hE, List.getElem_append_left j.isLt]
    have key : ∀ (l : Level) (f : Fin (n + 2) → Option (Fin l.shape.width))
        (f' : Fin (n + 2) → Option (Fin G.levels[j].shape.width)) (el : l = G.levels[j]),
        (∀ a, (f a).map Fin.val = (f' a).map Fin.val) →
        pull R f (l.shape.value Φ) = pull R f' (G.levels[j].shape.value Φ) := by
      rintro l f f' rfl h
      exact congrArg (fun f => pull R f _)
        (funext fun a => Option.map_injective Fin.val_injective (h a))
    refine key _ _ _ (by simp [hlev]) fun a => ?_
    have hfind : ∀ {m m' : ℕ} (h : m = m') (p : ℕ → Bool),
        ((List.finRange m).find? fun i => p i.val).map Fin.val =
          ((List.finRange m').find? fun i => p i.val).map Fin.val := by
      rintro m m' rfl p
      rfl
    simp only [threadPlace, hτ, circleStrand]
    simp only [Fin.val_cast, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    refine (hfind (congrArg (·.shape.width) (hlev (by omega)))
      fun i => G.strandNumber (n + 2) (min (j : ℕ) G.levels.length, i) == a).trans ?_
    have e : min (j : ℕ) G.levels.length = j := Nat.min_eq_left j.isLt.le
    simp only [e]

end QTangleDecomposition

end FiniteTypeFoundations

end
