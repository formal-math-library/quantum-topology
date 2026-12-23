import Canon.Bridge.Proofs.Diagram.SlicedSegments
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection

/-!
# The partial codes of the slices of a sliced word

While the pieces of a sliced word are read as slices, the partial code of the slices joins two
places exactly as the strands of the word run between their entrances through pieces that are
not crossings.

## Main definitions

* `Diagram.Sliced.Reach W a b`: the strand about to enter at `a` is, after pieces that are not
  crossings, about to enter at `b`.
* `Diagram.Sliced.Piece.slotEnd`: the end of a crossing piece at a slot of its slice.
* `Diagram.Sliced.Followed`: a partial code follows the strands of a word.

## Main results

* `Diagram.Sliced.Followed.addWord`: the slices of a chain of pieces keep this.
* `Diagram.Sliced.Followed.walk_eq`: at the empty line the partner of a slot is the end at which
  the strand enters its next crossing.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode

/-- The strand about to enter at `a` runs through pieces that are not crossings and is then
about to enter at `b`. -/
def Reach (W : List (List Elementary)) (a b : ℕ × Bool × ℕ) : Prop :=
  ∃ k, (∀ i < k, isCrossEnd W ((next W)^[i] a) = false) ∧ (next W)^[k] a = b

/-- No piece at all. -/
theorem Reach.refl (W : List (List Elementary)) (a : ℕ × Bool × ℕ) : Reach W a a :=
  ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

/-- One piece that is not a crossing. -/
theorem reach_next {W : List (List Elementary)} {a : ℕ × Bool × ℕ}
    (h : isCrossEnd W a = false) : Reach W a (next W a) :=
  ⟨1, fun i hi => by rwa [show i = 0 by omega], rfl⟩

/-- Runs through pieces that are not crossings compose. -/
theorem Reach.trans {W : List (List Elementary)} {a b c : ℕ × Bool × ℕ} (h : Reach W a b)
    (h' : Reach W b c) : Reach W a c := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', rfl⟩ := h'
  refine ⟨k' + k, fun i hi => ?_, Function.iterate_add_apply _ _ _ _⟩
  rcases Nat.lt_or_ge i k with h₁ | h₁
  · exact hk i h₁
  · have := hk' (i - k) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h₁] at this

/-- Where the strand that goes up at a point enters. -/
def pointIn (pt : ℕ × ℕ) : ℕ × Bool × ℕ := (pt.1 - 1, false, pt.2)

/-- Where the strand that goes down at a point enters. -/
def pointOut (pt : ℕ × ℕ) : ℕ × Bool × ℕ := (pt.1, true, pt.2)

namespace Piece

variable (P : Piece) (dir : ℕ × ℕ → TangleEnd Unit)

/-- Whether the crossing of a piece is positive. -/
def isPositive : Bool :=
  crossingIsPositive (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) (P.kind == Elementary.crossPos)

/-- The first slot of the crossing of a piece. -/
def slotShift : Fin 4 :=
  firstSlot (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) (P.kind == Elementary.crossPos)

/-- The end of a crossing piece at a slot of its slice. -/
def slotEnd (k : Fin 4) : ℕ × Bool × ℕ :=
  ![P.endOf false 1, P.endOf true 1, P.endOf true 0, P.endOf false 0] (k + P.slotShift dir)

variable {P dir}

/-- The slots at the four corners of a crossing piece. -/
theorem slotEnd_corners :
    P.slotEnd dir (3 - P.slotShift dir) = P.endOf false 0 ∧
      P.slotEnd dir (0 - P.slotShift dir) = P.endOf false 1 ∧
      P.slotEnd dir (2 - P.slotShift dir) = P.endOf true 0 ∧
      P.slotEnd dir (1 - P.slotShift dir) = P.endOf true 1 := by
  simp [slotEnd]

/-- An entrance at a piece of a word that is not a crossing. -/
theorem Mem.isCrossEnd_endOf {W : List (List Elementary)} (h : P.Mem W) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) : isCrossEnd W (P.endOf side loc) = P.kind.isCross :=
  isCrossEnd_of_piece h side hl

/-- The run through a piece that is not a crossing. -/
theorem Mem.reach_endOf {W : List (List Elementary)} (h : P.Mem W) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) (hc : P.kind.isCross = false) :
    Reach W (P.endOf side loc)
      (Sliced.cross (P.endOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)) := by
  have := reach_next (W := W) ((h.isCrossEnd_endOf hl).trans hc)
  rwa [Sliced.next, h.exit_endOf hl] at this

end Piece

/-- The entrance at a place for a strand that arrives there. -/
def placeIn (dir : ℕ × ℕ → TangleEnd Unit) (pts : List (ℕ × ℕ)) (cs : List Piece) :
    Place → ℕ × Bool × ℕ
  | .inl x => (cs.map fun P => P.slotEnd dir x.2).getD x.1 (0, false, 0)
  | .inr j => pointIn (pts.getD j (0, 0))

/-- The entrance at a place for a strand that leaves it. -/
def placeTo (dir : ℕ × ℕ → TangleEnd Unit) (pts : List (ℕ × ℕ)) (cs : List Piece) :
    Place → ℕ × Bool × ℕ
  | .inl x => Sliced.cross ((cs.map fun P => P.slotEnd dir x.2).getD x.1 (0, false, 0))
  | .inr j => pointOut (pts.getD j (0, 0))

/-- The partial code follows the strands of the word `W`: its crossings are those of the pieces
`cs`, and from every place a strand runs to the partner of the place through pieces that are not
crossings. -/
structure Followed (W : List (List Elementary)) (dir : ℕ × ℕ → TangleEnd Unit)
    {t : List (TangleEnd Unit)} (p : PartialCode ([] : List (TangleEnd Unit)) t)
    (pts : List (ℕ × ℕ)) (cs : List Piece) : Prop where
  num : p.1 = cs.length
  length : pts.length = t.length
  signs : p.signs = cs.map fun P => P.isPositive dir
  reach : ∀ x, p.IsPlace x → ∃ y, p.Joins x y ∧
    Reach W (placeTo dir pts cs x) (placeIn dir pts cs y)

namespace Followed

variable {W : List (List Elementary)} {dir : ℕ × ℕ → TangleEnd Unit}
  {t t' : List (TangleEnd Unit)} {p : PartialCode ([] : List (TangleEnd Unit)) t}
  {p' : PartialCode ([] : List (TangleEnd Unit)) t'}
  {pts pts' : List (ℕ × ℕ)} {cs cs' : List Piece}

/-- The places of a code keep their runs under a map of places that prolongs them at both
ends. -/
theorem exists_of_shift (h : Followed W dir p pts cs) (f : Place → Place)
    (hj : ∀ {x y}, p.Joins x y → p'.Joins (f x) (f y))
    (hf : ∀ z, p.IsPlace z →
      Reach W (placeTo dir pts' cs' (f z)) (placeTo dir pts cs z) ∧
        Reach W (placeIn dir pts cs z) (placeIn dir pts' cs' (f z)))
    {x : Place} (hx : p.IsPlace x) :
    ∃ y, p'.Joins (f x) y ∧ Reach W (placeTo dir pts' cs' (f x)) (placeIn dir pts' cs' y) := by
  obtain ⟨y, hxy, hr⟩ := h.reach x hx
  exact ⟨f y, hj hxy, ((hf x hx).1.trans hr).trans (hf y hxy.symm.isPlace).2⟩

/-- The entrances at an old place of a longer list of crossings. -/
theorem placeIn_append (cs cs' : List Piece) {c : ℕ} (q : Fin 4) (hc : c < cs.length)
    (pts pts' : List (ℕ × ℕ)) :
    placeIn dir pts (cs ++ cs') (.inl (c, q)) = placeIn dir pts' cs (.inl (c, q)) ∧
      placeTo dir pts (cs ++ cs') (.inl (c, q)) = placeTo dir pts' cs (.inl (c, q)) := by
  simp only [placeIn, placeTo, List.map_append, List.getD_append _ _ _ _
    (show c < (cs.map fun P => P.slotEnd dir q).length by simpa using hc), and_self]

variable {l r : List (TangleEnd Unit)} {a b : TangleEnd Unit} {A B : List (ℕ × ℕ)} {P : Piece}

theorem getD_beside (A M B : List (ℕ × ℕ)) (j : ℕ) :
    (A ++ (M ++ B)).getD j (0, 0) = if j < A.length then A.getD j (0, 0)
      else if j < A.length + M.length then M.getD (j - A.length) (0, 0)
      else B.getD (j - (A.length + M.length)) (0, 0) := by
  split_ifs with h₁ h₂
  · exact List.getD_append _ _ _ _ h₁
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

/-- A vertical strand moves a point up. -/
theorem id_piece (hP : P.Mem W) (hk : P.kind = Elementary.id)
    (h : Followed W dir p (A ++ ([P.lowerPoint 0] ++ B)) cs) :
    Followed W dir p (A ++ ([P.upperPoint 0] ++ B)) cs := by
  refine ⟨h.num, by simpa using h.length, h.signs, fun x hx => ?_⟩
  refine h.exists_of_shift id (fun hxy => hxy) (fun z _ => ?_) hx
  rcases z with z | j
  · exact ⟨.refl _ _, .refl _ _⟩
  · by_cases hj : j = A.length
    · subst hj
      have hl : ∀ side, 0 < P.kind.ends side := fun side => by simp [hk, Elementary.ends]
      have h₁ := hP.reach_endOf (hl true) (by simp [hk, Elementary.isCross])
      have h₂ := hP.reach_endOf (hl false) (by simp [hk, Elementary.isCross])
      simp only [hk, Elementary.through] at h₁ h₂
      simpa [placeTo, placeIn, pointIn, pointOut, getD_beside, Piece.endOf, Piece.lowerPoint,
        Piece.upperPoint, Sliced.cross] using And.intro h₁ h₂
    · simp only [placeTo, placeIn, id_eq, getD_beside, List.length_singleton]
      split_ifs <;> first
        | exact ⟨.refl _ _, .refl _ _⟩
        | omega

/-- A crossing piece. -/
theorem addCrossing {o : Bool} {p : PartialCode ([] : List (TangleEnd Unit)) (l ++ ([a, b] ++ r))}
    (hk : P.kind = if o then Elementary.crossPos else Elementary.crossNeg)
    (ha : dir (P.lowerPoint 0) = a) (hb : dir (P.lowerPoint 1) = b) (hA : A.length = l.length)
    (h : Followed W dir p (A ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ B)) cs) :
    Followed W dir (p.addCrossing l r a b o) (A ++ ([P.upperPoint 0, P.upperPoint 1] ++ B))
      (cs ++ [P]) := by
  have ho : (P.kind == Elementary.crossPos) = o := by rw [hk]; cases o <;> rfl
  have hs : P.slotShift dir = firstSlot a b o := by rw [Piece.slotShift, ha, hb, ho]
  obtain ⟨c3, c0, c2, c1⟩ := (Piece.slotEnd_corners (P := P) (dir := dir))
  rw [hs] at c3 c0 c2 c1
  have hnum : (p.addCrossing l r a b o).1 = p.1 + 1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have hlen := h.length
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  set pts := A ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ B)
  set pts' := A ++ ([P.upperPoint 0, P.upperPoint 1] ++ B) with hpts'
  have old : ∀ z, p.IsPlace z →
      placeTo dir pts' (cs ++ [P]) (crossingShift l.length p.1 (firstSlot a b o) z) =
        placeTo dir pts cs z ∧
      placeIn dir pts' (cs ++ [P]) (crossingShift l.length p.1 (firstSlot a b o) z) =
        placeIn dir pts cs z := by
    rintro (⟨c, q⟩ | j) hz
    · have := placeIn_append (dir := dir) cs [P] q (h.num ▸ hz : c < cs.length) pts' pts
      exact ⟨this.2, this.1⟩
    · by_cases h₁ : j = l.length
      · subst h₁
        simp [crossingShift, placeTo, placeIn, h.num, c3, pts, hA, pointIn, pointOut,
          Piece.endOf, Piece.lowerPoint, Sliced.cross, List.getD_eq_getElem?_getD]
      · by_cases h₂ : j = l.length + 1
        · subst h₂
          rw [zero_sub] at c0
          simp [crossingShift, placeTo, placeIn, h.num, c0, pts, hA,
            pointIn, pointOut, Piece.endOf, Piece.lowerPoint, Sliced.cross,
            List.getD_eq_getElem?_getD]
        · simp only [crossingShift, if_neg h₁, if_neg h₂, placeTo, placeIn, pts, pts', getD_beside,
            List.length_cons, List.length_nil]
          split_ifs <;> first
            | exact ⟨rfl, rfl⟩
            | omega
  have new₀ : placeIn dir pts' (cs ++ [P]) (.inl (p.1, 2 - firstSlot a b o)) =
      P.endOf true 0 ∧ placeIn dir pts' (cs ++ [P]) (.inr l.length) =
      Sliced.cross (P.endOf true 0) ∧ placeTo dir pts' (cs ++ [P]) (.inr l.length) =
      P.endOf true 0 := by
    simp [placeIn, placeTo, h.num, c2, hpts', hA, pointIn, pointOut, Piece.endOf,
      Piece.upperPoint, Sliced.cross, List.getD_eq_getElem?_getD]
  have new₁ : placeIn dir pts' (cs ++ [P]) (.inl (p.1, 1 - firstSlot a b o)) =
      P.endOf true 1 ∧ placeIn dir pts' (cs ++ [P]) (.inr (l.length + 1)) =
      Sliced.cross (P.endOf true 1) ∧ placeTo dir pts' (cs ++ [P]) (.inr (l.length + 1)) =
      P.endOf true 1 := by
    simp [placeIn, placeTo, h.num, c1, hpts', hA, pointIn, pointOut, Piece.endOf,
      Piece.upperPoint, Sliced.cross, List.getD_eq_getElem?_getD]
  obtain ⟨j₀, j₁⟩ := joins_addCrossing_left l r a b o p
  have shift : ∀ {z}, p.IsPlace z → ∃ y, (p.addCrossing l r a b o).Joins
      (crossingShift l.length p.1 (firstSlot a b o) z) y ∧
      Reach W (placeTo dir pts' (cs ++ [P]) (crossingShift l.length p.1 (firstSlot a b o) z))
        (placeIn dir pts' (cs ++ [P]) y) := fun {z} hz =>
    h.exists_of_shift _ (joins_addCrossing l r a b o) (fun w hw => by
      rw [(old w hw).1, (old w hw).2]
      exact ⟨.refl _ _, .refl _ _⟩) hz
  have hlow : ∀ i, i ≤ 1 → p.IsPlace (.inr (l.length + i)) := fun i hi => by
    show l.length + i < (l ++ ([a, b] ++ r)).length
    simp; omega
  have hin : ∀ j, placeTo dir pts' (cs ++ [P]) (.inl j) =
      Sliced.cross (placeIn dir pts' (cs ++ [P]) (.inl j)) := fun _ => rfl
  refine ⟨by rw [hnum, h.num, List.length_append]; rfl, ?_, ?_, ?_⟩
  · simp [pts', hA] at hlen ⊢
    omega
  · rw [signs_addCrossing, h.signs, List.map_append, List.map_singleton, Piece.isPositive, ha, hb,
      ho]
  · rintro (⟨c, q⟩ | j) hx
    · change c < _ at hx
      rw [hnum] at hx
      rcases (show c < p.1 ∨ c = p.1 by omega) with hc | rfl
      · exact shift (z := .inl (c, q)) hc
      · obtain rfl | rfl | rfl | rfl : q = 3 - firstSlot a b o ∨ q = 0 - firstSlot a b o ∨
            q = 2 - firstSlot a b o ∨ q = 1 - firstSlot a b o := by
          generalize firstSlot a b o = f
          revert q f
          decide
        · simpa [crossingShift] using shift (z := .inr l.length) (hlow 0 (by omega))
        · simpa [crossingShift] using shift (z := .inr (l.length + 1)) (hlow 1 le_rfl)
        · refine ⟨_, j₀.symm, ?_⟩
          rw [hin, new₀.1, new₀.2.1]
          exact .refl _ _
        · refine ⟨_, j₁.symm, ?_⟩
          rw [hin, new₁.1, new₁.2.1]
          exact .refl _ _
    · change j < (l ++ ([b, a] ++ r)).length at hx
      by_cases h₁ : j = l.length
      · subst h₁
        exact ⟨_, j₀, by rw [new₀.1, new₀.2.2]; exact .refl _ _⟩
      by_cases h₂ : j = l.length + 1
      · subst h₂
        exact ⟨_, j₁, by rw [new₁.1, new₁.2.2]; exact .refl _ _⟩
      have hj : p.IsPlace (.inr j) := by
        show j < (l ++ ([a, b] ++ r)).length
        simpa using hx
      simpa [crossingShift, h₁, h₂] using shift hj

/-- A minimum. -/
theorem addCup {p : PartialCode ([] : List (TangleEnd Unit)) (l ++ ([] ++ r))}
    (hP : P.Mem W) (hk : P.kind = Elementary.min) (hA : A.length = l.length)
    (h : Followed W dir p (A ++ B) cs) :
    Followed W dir (p.addCup l r a) (A ++ ([P.upperPoint 0, P.upperPoint 1] ++ B)) cs := by
  have hlen := h.length
  simp only [List.length_append, List.length_nil] at hlen
  have hnum : (p.addCup l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  set pts' := A ++ ([P.upperPoint 0, P.upperPoint 1] ++ B) with hpts'
  have shift : ∀ {z}, p.IsPlace z → ∃ y, (p.addCup l r a).Joins (cupShift l.length z) y ∧
      Reach W (placeTo dir pts' cs (cupShift l.length z)) (placeIn dir pts' cs y) := fun {z} hz =>
    h.exists_of_shift _ (joins_addCup l r a) (fun w hw => by
      rcases w with w | j
      · exact ⟨.refl _ _, .refl _ _⟩
      · simp only [cupShift, Sum.map_inr, placeTo, placeIn, pts', getD_beside,
          List.length_cons, List.length_nil]
        by_cases hj : j < l.length
        · simp only [if_pos hj, hA, List.getD_append _ _ _ _ (hA ▸ hj)]
          exact ⟨.refl _ _, .refl _ _⟩
        · rw [if_neg hj, if_neg (by omega), if_neg (by omega),
            List.getD_append_right _ _ _ _ (by omega),
            show j + 2 - (A.length + (0 + 1 + 1)) = j - A.length by omega]
          exact ⟨.refl _ _, .refl _ _⟩) hz
  have hends : ∀ i, i < 2 → i < P.kind.ends true := fun i hi => by
    simp [hk, Elementary.ends]; omega
  have hc : P.kind.isCross = false := by simp [hk, Elementary.isCross]
  have r₀ := hP.reach_endOf (hends 0 (by omega)) hc
  have r₁ := hP.reach_endOf (hends 1 (by omega)) hc
  simp only [hk, Elementary.through] at r₀ r₁
  refine ⟨hnum.trans h.num, ?_, (signs_addCup l r a p).1.trans h.signs, ?_⟩
  · simp [pts', hA] at hlen ⊢
    omega
  rintro (⟨c, q⟩ | j) hx
  · exact shift (z := .inl (c, q)) (show c < p.1 by rw [← hnum]; exact hx)
  · change j < (l ++ ([a, a.flip] ++ r)).length at hx
    by_cases h₁ : j = l.length
    · subst h₁
      refine ⟨_, joins_addCup_new l r a p, ?_⟩
      simpa [placeTo, placeIn, hpts', getD_beside, hA, pointIn, pointOut, Piece.endOf,
        Piece.upperPoint, Sliced.cross, List.getD_eq_getElem?_getD] using r₀
    by_cases h₂ : j = l.length + 1
    · subst h₂
      refine ⟨_, (joins_addCup_new l r a p).symm, ?_⟩
      simpa [placeTo, placeIn, hpts', getD_beside, hA, pointIn, pointOut, Piece.endOf,
        Piece.upperPoint, Sliced.cross, List.getD_eq_getElem?_getD] using r₁
    obtain ⟨j₀, hj₀, rfl⟩ : ∃ j₀, j₀ < (l ++ ([] ++ r)).length ∧
        (if j₀ < l.length then j₀ else j₀ + 2) = j :=
      ⟨if j < l.length then j else j - 2, by simp at hx ⊢; split_ifs <;> omega,
        by split_ifs <;> omega⟩
    exact shift (z := .inr j₀) hj₀

/-- A maximum. -/
theorem addCap {p : PartialCode ([] : List (TangleEnd Unit)) (l ++ ([a, a.flip] ++ r))}
    (hP : P.Mem W) (hk : P.kind = Elementary.max) (hA : A.length = l.length)
    (h : Followed W dir p (A ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ B)) cs) :
    Followed W dir (p.addCap l r a) (A ++ B) cs := by
  have hlen := h.length
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hnum : (p.addCap l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  set pts := A ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ B) with hpts
  have keep : ∀ z, z ≠ .inr l.length → z ≠ .inr (l.length + 1) →
      placeTo dir (A ++ B) cs (capShift l.length z) = placeTo dir pts cs z ∧
        placeIn dir (A ++ B) cs (capShift l.length z) = placeIn dir pts cs z := by
    rintro (z | j) h₁ h₂
    · exact ⟨rfl, rfl⟩
    · simp only [ne_eq, Sum.inr.injEq] at h₁ h₂
      simp only [capShift, Sum.map_inr, placeTo, placeIn, pts, getD_beside, List.length_cons,
        List.length_nil]
      by_cases hj : j < l.length
      · simp [if_pos hj, hA, List.getElem?_append_left (hA ▸ hj : j < A.length)]
      · rw [if_neg hj, if_neg (by omega), if_neg (by omega),
          List.getD_append_right _ _ _ _ (by omega),
          show j - (A.length + (0 + 1 + 1)) = j - 2 - A.length by omega]
        exact ⟨rfl, rfl⟩
  have hends : ∀ i, i < 2 → i < P.kind.ends false := fun i hi => by
    simp [hk, Elementary.ends]; omega
  have hc : P.kind.isCross = false := by simp [hk, Elementary.isCross]
  have mid : Reach W (placeIn dir pts cs (.inr l.length)) (placeTo dir pts cs (.inr (l.length + 1)))
      ∧ Reach W (placeIn dir pts cs (.inr (l.length + 1)))
        (placeTo dir pts cs (.inr l.length)) := by
    have r₀ := hP.reach_endOf (hends 0 (by omega)) hc
    have r₁ := hP.reach_endOf (hends 1 (by omega)) hc
    simp only [hk, Elementary.through] at r₀ r₁
    simpa [placeTo, placeIn, hpts, getD_beside, hA, pointIn, pointOut, Piece.endOf,
      Piece.lowerPoint, Sliced.cross, List.getD_eq_getElem?_getD] using And.intro r₀ r₁
  have hplace : ∀ i, i ≤ 1 → p.IsPlace (.inr (l.length + i)) := fun i hi => by
    show l.length + i < (l ++ ([a, a.flip] ++ r)).length
    simp; omega
  have irrefl : ∀ x, ¬ p.Joins x x := fun x hxx => by
    have := hxx.placeOut_eq
    simp at this
  refine ⟨hnum.trans h.num, by simp [hA] at hlen ⊢; omega,
    (signs_addCap l r a p).trans h.signs, ?_⟩
  suffices key : ∀ x, p.IsPlace x → x ≠ .inr l.length → x ≠ .inr (l.length + 1) →
      ∃ y, (p.addCap l r a).Joins (capShift l.length x) y ∧
        Reach W (placeTo dir (A ++ B) cs (capShift l.length x)) (placeIn dir (A ++ B) cs y) by
    rintro (⟨c, q⟩ | j) hx
    · exact key (.inl (c, q)) (show c < p.1 by rw [← hnum]; exact hx) (by simp) (by simp)
    · change j < (l ++ ([] ++ r)).length at hx
      have := key (.inr (if j < l.length then j else j + 2))
        (show _ < (l ++ ([a, a.flip] ++ r)).length by simp at hx ⊢; split_ifs <;> omega)
        (by simp; split_ifs <;> omega) (by simp; split_ifs <;> omega)
      rwa [show capShift l.length (.inr (if j < l.length then j else j + 2)) = .inr j by
        simp [capShift]; split_ifs <;> omega] at this
  intro x hx hx₀ hx₁
  obtain ⟨y, hxy, hr⟩ := h.reach x hx
  rw [(keep x hx₀ hx₁).1]
  by_cases hy₀ : y = .inr l.length
  · subst hy₀
    obtain ⟨z, hz, hrz⟩ := h.reach (.inr (l.length + 1)) (hplace 1 le_rfl)
    have hz₀ : z ≠ .inr l.length := fun e => hx₁ (hxy.symm.unique (e ▸ hz).symm)
    have hz₁ : z ≠ .inr (l.length + 1) := fun e => irrefl _ (e ▸ hz)
    refine ⟨_, joins_addCap_of_bridge l r a hxy hz hx₀ hx₁ hz₀ hz₁, ?_⟩
    rw [(keep z hz₀ hz₁).2]
    exact (hr.trans mid.1).trans hrz
  by_cases hy₁ : y = .inr (l.length + 1)
  · subst hy₁
    obtain ⟨z, hz, hrz⟩ := h.reach (.inr l.length) (hplace 0 (by omega))
    have hz₀ : z ≠ .inr l.length := fun e => irrefl _ (e ▸ hz)
    have hz₁ : z ≠ .inr (l.length + 1) := fun e => hx₀ (hxy.symm.unique (e ▸ hz).symm)
    refine ⟨_, (joins_addCap_of_bridge l r a hz.symm hxy.symm hz₀ hz₁ hx₀ hx₁).symm, ?_⟩
    rw [(keep z hz₀ hz₁).2]
    exact (hr.trans mid.2).trans hrz
  refine ⟨_, joins_addCap_of_kept l r a hxy hx₀ hx₁ hy₀ hy₁, ?_⟩
  rw [(keep y hy₀ hy₁).2]
  exact hr

/-- The slices of a chain of pieces keep that the code follows the strands. -/
theorem addWord (hdir : ∀ P : Piece, P.Mem W → P.Oriented dir) :
    ∀ (l : List Piece) {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' → (∀ P ∈ l, P.Mem W) →
      ∀ {t u : List (TangleEnd Unit)} {w : List (Slice Unit (NoCoupon Unit))},
        t = L.map dir → w = toSlices dir l → ∀ (h : IsPath t w u)
          (p : PartialCode ([] : List (TangleEnd Unit)) t) {cs : List Piece},
          Followed W dir p L cs →
          Followed W dir (p.addWord w h) L' (cs ++ l.filter fun P => P.kind.isCross) := by
  intro l
  induction l with
  | nil =>
    intro L L' hL _ t u w _ hw h p cs hf
    obtain rfl : L = L' := hL
    obtain rfl : w = [] := hw
    obtain rfl : t = u := h
    rw [List.filter_nil, List.append_nil]
    exact hf
  | cons P l ih =>
    intro L L' hL hmem t u w ht hw h p cs hf
    obtain ⟨rfl, hL⟩ := hL
    have hP := hmem P List.mem_cons_self
    have hmem' : ∀ Q ∈ l, Q.Mem W := fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ)
    have hpath := P.isPath_slices (hdir P hP)
    have hlen : (P.leftPoints.map dir).length = P.leftPoints.length := by simp
    rcases hk : P.kind with _ | _ | _ | _ | _
    case id =>
      have hnone : P.slices dir = [] := by simp [Piece.slices, Piece.gen, hk]
      rw [hnone] at hpath
      have := ih hL hmem' (ht.trans hpath) (by rw [hw]; simp [toSlices, hnone]) h p
        (cs := cs) ?_
      · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
        exact this
      · have := id_piece (A := P.leftPoints) (B := P.rightPoints) hP hk
          (p := p) (cs := cs) (by simpa [Piece.below, hk, Elementary.ends] using hf)
        simpa [Piece.above, hk, Elementary.ends] using this
    case max =>
      have hone : P.slices dir = [⟨P.leftPoints.map dir, .cap (dir (P.lowerPoint 0)),
          P.rightPoints.map dir⟩] := by simp [Piece.slices, Piece.gen, hk]
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map dir, .cap (dir (P.lowerPoint 0)),
          P.rightPoints.map dir⟩ :: toSlices dir l := hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      have := ih hL hmem' hpath.2 rfl h₂ (PartialCode.addCap _ _ _ p) (cs := cs) ?_
      · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
        exact this
      · rw [show P.above = P.leftPoints ++ P.rightPoints by
          simp [Piece.above, hk, Elementary.ends]]
        rw [show P.below = P.leftPoints ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ P.rightPoints) by
          simp [Piece.below, hk, Elementary.ends, List.range_succ]] at hf
        exact addCap hP hk hlen.symm hf
    case min =>
      have hone : P.slices dir = [⟨P.leftPoints.map dir, .cup (dir (P.upperPoint 0)),
          P.rightPoints.map dir⟩] := by simp [Piece.slices, Piece.gen, hk]
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map dir, .cup (dir (P.upperPoint 0)),
          P.rightPoints.map dir⟩ :: toSlices dir l := hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      have := ih hL hmem' hpath.2 rfl h₂ (PartialCode.addCup _ _ _ p) (cs := cs) ?_
      · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
        exact this
      · rw [show P.above = P.leftPoints ++ ([P.upperPoint 0, P.upperPoint 1] ++ P.rightPoints) by
          simp [Piece.above, hk, Elementary.ends, List.range_succ]]
        rw [show P.below = P.leftPoints ++ P.rightPoints by
          simp [Piece.below, hk, Elementary.ends]] at hf
        exact addCup hP hk hlen.symm hf
    all_goals
      obtain ⟨o, hko⟩ : ∃ o : Bool,
          P.kind = if o then Elementary.crossPos else Elementary.crossNeg :=
        ⟨P.kind == Elementary.crossPos, by rw [hk]; rfl⟩
      have hone : P.slices dir = [⟨P.leftPoints.map dir,
          .crossing (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) o, P.rightPoints.map dir⟩] := by
        cases o <;> simp [Piece.slices, Piece.gen, hko]
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map dir,
          .crossing (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) o, P.rightPoints.map dir⟩ ::
          toSlices dir l := hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      have := ih hL hmem' hpath.2 rfl h₂ (PartialCode.addCrossing _ _ _ _ o p) (cs := cs ++ [P]) ?_
      · rw [List.filter_cons_of_pos (by simp [hk, Elementary.isCross]), List.append_cons]
        exact this
      · rw [show P.above = P.leftPoints ++ ([P.upperPoint 0, P.upperPoint 1] ++ P.rightPoints) by
          simp [Piece.above, hk, Elementary.ends, List.range_succ]]
        rw [show P.below = P.leftPoints ++ ([P.lowerPoint 0, P.lowerPoint 1] ++ P.rightPoints) by
          simp [Piece.below, hk, Elementary.ends, List.range_succ]] at hf
        exact addCrossing hko rfl rfl hlen.symm hf

/-- At the empty line the partner of a slot is the end at which the strand that leaves the slot
enters its next crossing. -/
theorem walk_eq {p : PartialCode ([] : List (TangleEnd Unit)) []} (h : Followed W dir p [] cs)
    (hW : IsSliced W 0 0) (hcs : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true)
    {x : ℕ × Fin 4} (hx : x.1 < cs.length) :
    ∃ y : ℕ × Fin 4, y.1 < cs.length ∧ p.Joins (.inl x) (.inl y) ∧
      walk W (allEnds W) (Sliced.cross (placeIn dir [] cs (.inl x))) =
        placeIn dir [] cs (.inl y) := by
  have hend : ∀ z : ℕ × Fin 4, z.1 < cs.length → IsEnd W (placeIn dir [] cs (.inl z)) ∧
      isCrossEnd W (placeIn dir [] cs (.inl z)) = true := by
    intro z hz
    obtain ⟨hm, hc⟩ := hcs _ (List.getElem_mem hz)
    have hl : ∀ side i, i < 2 → i < (cs[z.1].kind).ends side := fun side i hi => by
      revert hc
      cases cs[z.1].kind <;> simp [Elementary.isCross, Elementary.ends]
      all_goals cases side <;> omega
    obtain ⟨side, i, hi, he⟩ : ∃ side i, i < 2 ∧
        cs[z.1].slotEnd dir z.2 = cs[z.1].endOf side i := by
      unfold Piece.slotEnd
      generalize z.2 + cs[z.1].slotShift dir = q
      fin_cases q
      exacts [⟨false, 1, by omega, rfl⟩, ⟨true, 1, by omega, rfl⟩, ⟨true, 0, by omega, rfl⟩,
        ⟨false, 0, by omega, rfl⟩]
    simp only [placeIn, List.getD_eq_getElem _ _ (show z.1 < (cs.map _).length by simpa using hz),
      List.getElem_map, he]
    exact ⟨hm.isEnd (hl side i hi), (hm.isCrossEnd_endOf (hl side i hi)).trans hc⟩
  obtain ⟨y, hxy, k, hk, he⟩ := h.reach (.inl x) (show x.1 < p.1 by rw [h.num]; exact hx)
  obtain ⟨a', ha'⟩ := exists_place hxy.symm.isPlace
  rcases a' with a' | a' | a' <;> (try exact a'.elim0)
  subst ha'
  have hy : a'.1.1 < cs.length := h.num ▸ a'.1.2
  refine ⟨(a'.1.1, a'.2), hy, hxy, ?_⟩
  obtain ⟨h₁, h₂⟩ := hend x hx
  refine (firstCross_walk hW h₁ h₂).unique ⟨k, hk, ?_, he⟩
  have := (hend (a'.1.1, a'.2) hy).2
  exact (congrArg (isCrossEnd W) he).trans this

end Followed

end Sliced

end Diagram
