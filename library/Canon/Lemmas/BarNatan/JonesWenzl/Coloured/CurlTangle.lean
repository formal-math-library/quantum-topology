/-
A box on a cabled curl as the operation of one planar arc diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedStacks
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StrandDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs

/-!
# The tangle of a box on a cabled curl

A complex stacked on the complex of a cabled curl of `n` strands is, up to shifts, the operation
of one planar arc diagram with a hole for the complex and `n * n` crossings.  The crossing `(a, b)`
lies where the strand `a`, on its second pass, goes over the strand `b`, on its first pass; the
points of a crossing are numbered counterclockwise from the lower left one.

## Main definitions

* `BarNatan.curlBoxArcs`: the diagram.

## Main results

* `BarNatan.curlBoxArcs_pair_bottom`, `BarNatan.curlBoxArcs_pair_top`,
  `BarNatan.curlBoxArcs_pair_box`, `BarNatan.curlBoxArcs_pair_over`,
  `BarNatan.curlBoxArcs_pair_under`, `BarNatan.curlBoxArcs_pair_turn`: its arcs.
* `BarNatan.nonempty_stackComplex_curlComplex`: the operation.
-/

open CategoryTheory

namespace BarNatan

/-! ### Composite diagrams -/

namespace ArcDiagram

section Joined

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} {ks' : ι' → ℕ}

/-- A substituted diagram with its holes named along a bijection. -/
def joined (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c) :
    ArcDiagram ι' ks' k :=
  funext h ▸ (D.subst E).reindex e

variable {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {e : (Σ i, κ i) ≃ ι'}
  {h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c}

/-- Its arcs are those of the substitution. -/
theorem joined_pair (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    (joined D E e h).pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x) := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  exact congrArg (fun z => reindexEnd e ((D.subst E).pair z)) (reindexEndSymm_reindexEnd e x)

/-- An arc of the substitution is one of the renamed diagram. -/
theorem joined_pair_of_eq {x y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k}
    (hxy : (D.subst E).pair x = y) :
    (joined D E e h).pair (joinEnd e h x) = joinEnd e h y :=
  (joined_pair x).trans (congrArg (joinEnd e h) hxy)

/-- Its closed arcs are those of the substitution. -/
theorem joined_loops : (joined D E e h).loops = (D.subst E).loops := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  rfl

/-- It can be drawn when the pieces can. -/
theorem isDrawable_joined [Fintype ι'] [DecidableEq ι'] (hD : D.IsDrawable)
    (hE : ∀ i, (E i).IsDrawable) : (joined D E e h).IsDrawable :=
  IsDrawable.of_joinEnd hD hE e h _ joined_pair joined_loops

end Joined

end ArcDiagram

/-! ### The letters of a grid -/

variable {n : ℕ}

/-- The length of the word of a grid. -/
theorem length_gridWord (n : ℕ) : ∀ m, (gridWord n m).length = m * n
  | 0 => by simp [gridWord]
  | m + 1 => by simp [gridWord, length_gridWord n m, Nat.succ_mul, Nat.add_comm]

/-- The letters of the word of a grid, chain by chain. -/
theorem getElem?_gridWord : ∀ {m k b : ℕ}, k < m → b < n →
    (gridWord n m)[b + n * k]? = some (m - 1 - k + b)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | m + 1, 0, b, _, hb => by
    rw [gridWord, Nat.mul_zero, Nat.add_zero, List.getElem?_append_left (by simpa using hb),
      List.getElem?_range' hb]
    simp
  | m + 1, k + 1, b, hk, hb => by
    rw [gridWord, List.getElem?_append_right (by simp [Nat.mul_succ]; omega)]
    rw [show b + n * (k + 1) - (List.range' m n).length = b + n * k by
      simp [Nat.mul_succ]; omega, getElem?_gridWord (by omega) hb]
    congr 1
    omega

/-- The word of the crossings of a curl of `n` strands. -/
def gridLetters (n : ℕ) : List (Fin (n + n - 1)) := finWord (n + n - 1) (gridWord n n)

/-- The values of its letters. -/
theorem map_val_gridLetters (n : ℕ) : (gridLetters n).map Fin.val = gridWord n n :=
  map_val_finWord fun x hx => by have := lt_of_mem_gridWord x hx; omega

/-- There are `n * n` crossings. -/
theorem length_gridLetters (n : ℕ) : (gridLetters n).length = n * n := by
  rw [← List.length_map Fin.val, map_val_gridLetters, length_gridWord]

/-- The crossing of a letter: the chains come with falling number, and each runs upwards. -/
def gridCell (n : ℕ) : Fin (gridLetters n).length ≃ Fin (n * n) :=
  (finCongr (length_gridLetters n)).trans (finProdFinEquiv.symm.trans
    ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans finProdFinEquiv))

/-- The letter of a crossing. -/
def gridLetter (a b : Fin n) : Fin (gridLetters n).length :=
  (gridCell n).symm (finProdFinEquiv (a, b))

/-- Every letter is that of a crossing. -/
theorem exists_gridLetter_eq (p : Fin (gridLetters n).length) : ∃ a b, gridLetter a b = p :=
  ⟨_, _, (congrArg (gridCell n).symm
    (finProdFinEquiv.apply_symm_apply (gridCell n p))).trans ((gridCell n).symm_apply_apply p)⟩

/-- The place of a letter in the word. -/
theorem val_gridLetter (a b : Fin n) :
    (gridLetter a b : ℕ) = b + n * (n - (a + 1)) := by
  simp only [gridLetter, gridCell, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  simp [finProdFinEquiv, Fin.val_rev]

/-- The value of a letter. -/
theorem val_get_gridLetter (a b : Fin n) :
    (((gridLetters n).get (gridLetter a b) : Fin (n + n - 1)) : ℕ) = a + b := by
  have h := getElem?_gridWord (n := n) (show n - (a + 1 : ℕ) < n by omega) b.isLt
  rw [← map_val_gridLetters, ← val_gridLetter a b, List.getElem?_map,
    List.getElem?_eq_getElem (gridLetter a b).isLt, Option.map_some, Option.some_inj] at h
  refine h.trans ?_
  have := a.isLt
  omega

/-- The order of the letters. -/
theorem gridLetter_lt_iff {a b a' b' : Fin n} :
    gridLetter a b < gridLetter a' b' ↔
      (a' : ℕ) < a ∨ (a' : ℕ) = a ∧ (b : ℕ) < b' := by
  have key : ∀ {u v : Fin n} (x y : Fin n), (u : ℕ) < v →
      (gridLetter v x : ℕ) < gridLetter u y := fun {u v} x y huv => by
    rw [val_gridLetter, val_gridLetter]
    have h := Nat.mul_le_mul_left n (show n - (v + 1 : ℕ) + 1 ≤ n - (u + 1 : ℕ) by omega)
    rw [Nat.mul_succ] at h
    have := x.isLt
    omega
  rw [Fin.lt_def]
  constructor
  · intro h
    rcases lt_trichotomy (a' : ℕ) a with h' | h' | h'
    · exact Or.inl h'
    · obtain rfl : a' = a := Fin.ext h'
      rw [val_gridLetter, val_gridLetter] at h
      exact Or.inr ⟨rfl, by omega⟩
    · exact absurd (key b' b h') (by omega)
  · rintro (h | ⟨h, h'⟩)
    · exact key b b' h
    · obtain rfl : a' = a := Fin.ext h
      rw [val_gridLetter, val_gridLetter]
      omega

/-- The corner at the upper left or right of a letter. -/
theorem upperCorner_gridLetter (a b : Fin n) (c : ℕ) :
    upperCorner (N := n + n) ((gridLetters n).get (gridLetter a b)) c =
      if c = a + b then 3 else 2 := by
  rw [upperCorner, val_get_gridLetter]

/-- The corner at the lower left or right of a letter. -/
theorem lowerCorner_gridLetter (a b : Fin n) (c : ℕ) :
    lowerCorner (N := n + n) ((gridLetters n).get (gridLetter a b)) c =
      if c = a + b then 0 else 1 := by
  rw [lowerCorner, val_get_gridLetter]

/-- The columns of a letter. -/
theorem touches_gridLetter {a b : Fin n} {c : ℕ} :
    Touches (N := n + n) ((gridLetters n).get (gridLetter a b)) c ↔
      c = a + b ∨ c = a + b + 1 := by
  rw [Touches, val_get_gridLetter]

/-! ### The arcs of the grid -/

/-- A point of a crossing of the grid. -/
abbrev gridEnd (a b : Fin n) (q : Fin 4) :
    ArcEnd (Fin (gridLetters n).length) (fun _ => 4) ((n + n) + (n + n)) :=
  Sum.inr ⟨gridLetter a b, q⟩

/-- A low column starts in a letter of the first chain. -/
theorem gridArcs_pair_bottom_low (b : Fin n) {a : Fin n} (ha : (a : ℕ) = 0) :
    (wordArcs (gridLetters n)).pair
        (Sum.inl (boundaryEquiv (n + n) (n + n) (Sum.inl (b.castAdd n)))) = gridEnd a b 0 := by
  rw [wordArcs_pair_bottom (p := gridLetter a b)
    (touches_gridLetter.2 (Or.inl (by simp [ha]))) fun r hr ht => ?_, lowerCorner_gridLetter,
    if_pos (by simp [ha])]
  obtain ⟨a', b', rfl⟩ := exists_gridLetter_eq r
  rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_gridLetter.1 ht with e | e <;> rw [Fin.val_castAdd] at e <;> omega

/-- A low column ends in the first letter of a chain. -/
theorem gridArcs_pair_top_low (a : Fin n) {b : Fin n} (hb : (b : ℕ) = 0) :
    (wordArcs (gridLetters n)).pair
        (Sum.inl (boundaryEquiv (n + n) (n + n) (Sum.inr (a.castAdd n)))) = gridEnd a b 3 := by
  rw [wordArcs_pair_top (p := gridLetter a b)
    (touches_gridLetter.2 (Or.inl (by simp [hb]))) fun r hr ht => ?_, upperCorner_gridLetter,
    if_pos (by simp [hb])]
  obtain ⟨a', b', rfl⟩ := exists_gridLetter_eq r
  rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_gridLetter.1 ht with e | e <;> rw [Fin.val_castAdd] at e <;> omega

/-- A high column starts in the last letter of a chain. -/
theorem gridArcs_pair_bottom_high (t : Fin n) {b : Fin n} (hb : (b : ℕ) + 1 = n) :
    (wordArcs (gridLetters n)).pair
        (Sum.inl (boundaryEquiv (n + n) (n + n) (Sum.inl (t.natAdd n)))) = gridEnd t b 1 := by
  rw [wordArcs_pair_bottom (p := gridLetter t b)
    (touches_gridLetter.2 (Or.inr (by simp; omega))) fun r hr ht => ?_, lowerCorner_gridLetter,
    if_neg (by simp; omega)]
  obtain ⟨a', b', rfl⟩ := exists_gridLetter_eq r
  rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_gridLetter.1 ht with e | e <;> rw [Fin.val_natAdd] at e <;> omega

/-- A high column ends in a letter of the last chain. -/
theorem gridArcs_pair_top_high (t : Fin n) {a : Fin n} (ha : (a : ℕ) + 1 = n) :
    (wordArcs (gridLetters n)).pair
        (Sum.inl (boundaryEquiv (n + n) (n + n) (Sum.inr (t.natAdd n)))) = gridEnd a t 2 := by
  rw [wordArcs_pair_top (p := gridLetter a t)
    (touches_gridLetter.2 (Or.inr (by simp; omega))) fun r hr ht => ?_, upperCorner_gridLetter,
    if_neg (by simp; omega)]
  obtain ⟨a', b', rfl⟩ := exists_gridLetter_eq r
  rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_gridLetter.1 ht with e | e <;> rw [Fin.val_natAdd] at e <;> omega

/-- Consecutive letters of a chain are joined. -/
theorem gridArcs_pair_over (a : Fin n) {b b' : Fin n} (hb : (b' : ℕ) = b + 1) :
    (wordArcs (gridLetters n)).pair (gridEnd a b 1) = gridEnd a b' 3 := by
  have hc : (a : ℕ) + b + 1 < n + n := by omega
  have h := wordArcs_pair_between (c := ⟨a + b + 1, hc⟩) (p := gridLetter a b)
    (q := gridLetter a b') (gridLetter_lt_iff.2 (Or.inr ⟨rfl, by omega⟩))
    (touches_gridLetter.2 (Or.inr rfl))
    (touches_gridLetter.2 (Or.inl (by simp [hb]; omega))) fun r hr hr' ht => ?_
  · rwa [lowerCorner_gridLetter, upperCorner_gridLetter, if_neg (by simp),
      if_pos (by simp [hb]; omega)] at h
  · obtain ⟨x, y, rfl⟩ := exists_gridLetter_eq r
    rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
      rcases gridLetter_lt_iff.1 hr' with g | ⟨g, g'⟩ <;> omega

/-- The same places of consecutive chains are joined. -/
theorem gridArcs_pair_under (b : Fin n) {a a' : Fin n} (ha : (a' : ℕ) = a + 1) :
    (wordArcs (gridLetters n)).pair (gridEnd a b 2) = gridEnd a' b 0 := by
  have hc : (a : ℕ) + b + 1 < n + n := by omega
  have h := wordArcs_pair_between (c := ⟨a + b + 1, hc⟩) (p := gridLetter a' b)
    (q := gridLetter a b) (gridLetter_lt_iff.2 (Or.inl (by omega)))
    (touches_gridLetter.2 (Or.inl (by simp [ha]; omega)))
    (touches_gridLetter.2 (Or.inr rfl)) fun r hr hr' ht => ?_
  · rw [lowerCorner_gridLetter, upperCorner_gridLetter, if_pos (by simp [ha]; omega),
      if_neg (by simp)] at h
    exact (congrArg _ h.symm).trans ((wordArcs (gridLetters n)).pair_pair _)
  · obtain ⟨x, y, rfl⟩ := exists_gridLetter_eq r
    rcases gridLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
      rcases gridLetter_lt_iff.1 hr' with g | ⟨g, g'⟩ <;>
        rcases touches_gridLetter.1 ht with e | e <;> dsimp only at e <;> omega

/-- Every edge point of the grid runs into a letter. -/
theorem exists_gridArcs_pair (p : Fin ((n + n) + (n + n))) :
    ∃ y, (wordArcs (gridLetters n)).pair (Sum.inl p) = Sum.inr y := by
  obtain ⟨u | u, rfl⟩ := (boundaryEquiv (n + n) (n + n)).surjective p <;>
    obtain ⟨c | t, rfl⟩ := finSumFinEquiv.surjective u
  · exact ⟨_, gridArcs_pair_bottom_low c (a := ⟨0, c.pos⟩) rfl⟩
  · have := t.pos
    exact ⟨_, gridArcs_pair_bottom_high t (b := ⟨n - 1, by omega⟩) (by dsimp; omega)⟩
  · exact ⟨_, gridArcs_pair_top_low c (b := ⟨0, c.pos⟩) rfl⟩
  · have := t.pos
    exact ⟨_, gridArcs_pair_top_high t (a := ⟨n - 1, by omega⟩) (by dsimp; omega)⟩

/-! ### The grid closed on the right -/

/-- The holes of a word put into the one hole of a closure. -/
def closedSlots (L : ℕ) : (Σ _ : Fin 1, Fin L) ≃ Fin L :=
  (Equiv.sigmaEquivProd _ _).trans (Equiv.uniqueProd _ _)

/-- The grid with its right half closed. -/
def closedGridArcs (n : ℕ) : ArcDiagram (Fin (gridLetters n).length) (fun _ => 4) (n + n) :=
  ArcDiagram.joined (traceArcs n n n) (fun _ => wordArcs (gridLetters n)) (closedSlots _)
    fun _ => rfl

/-- It can be drawn. -/
theorem isDrawable_closedGridArcs (n : ℕ) : (closedGridArcs n).IsDrawable :=
  ArcDiagram.isDrawable_joined (isDrawable_traceArcs n n n) fun _ => isDrawable_wordArcs _

/-- It has no closed arc. -/
theorem loops_closedGridArcs (n : ℕ) : (closedGridArcs n).loops = 0 := by
  rw [closedGridArcs, ArcDiagram.joined_loops,
    ArcDiagram.subst_loops_of_forall_exists_inner fun _ p => exists_gridArcs_pair p]
  simp [traceArcs, loops_wordArcs]

/-- A point of a crossing of the closed grid. -/
abbrev closedEnd (a b : Fin n) (q : Fin 4) :
    ArcEnd (Fin (gridLetters n).length) (fun _ => 4) (n + n) :=
  Sum.inr ⟨gridLetter a b, q⟩

/-- An arc of the closure of the grid is one of the closed grid. -/
theorem closedGridArcs_pair_of_subst
    {x y : ArcEnd (Σ _ : Fin 1, Fin (gridLetters n).length) (fun _ => 4) (n + n)}
    (h : ((traceArcs n n n).subst fun _ => wordArcs (gridLetters n)).pair x = y) :
    (closedGridArcs n).pair
        (ArcDiagram.joinEnd (ls := fun (_ : Fin 1) (_ : Fin (gridLetters n).length) => 4)
          (closedSlots _) (fun _ => rfl) x) =
      ArcDiagram.joinEnd (ls := fun (_ : Fin 1) (_ : Fin (gridLetters n).length) => 4)
        (closedSlots _) (fun _ => rfl) y :=
  ArcDiagram.joined_pair_of_eq h

/-- A bottom point runs into the first chain. -/
theorem closedGridArcs_pair_bottom (b : Fin n) {a : Fin n} (ha : (a : ℕ) = 0) :
    (closedGridArcs n).pair (Sum.inl (boundaryEquiv n n (Sum.inl b))) = closedEnd a b 0 :=
  closedGridArcs_pair_of_subst (x := Sum.inl _) (y := Sum.inr ⟨⟨0, gridLetter a b⟩, (0 : Fin 4)⟩)
    (ArcDiagram.subst_pair_outer_inner (E := fun _ => wordArcs (gridLetters n))
      (y := ⟨gridLetter a b, (0 : Fin 4)⟩) (traceArcs_pair_outer_bottom n n n b)
      (gridArcs_pair_bottom_low b ha))

/-- A top point runs into the first letter of a chain. -/
theorem closedGridArcs_pair_top (a : Fin n) {b : Fin n} (hb : (b : ℕ) = 0) :
    (closedGridArcs n).pair (Sum.inl (boundaryEquiv n n (Sum.inr a))) = closedEnd a b 3 :=
  closedGridArcs_pair_of_subst (x := Sum.inl _) (y := Sum.inr ⟨⟨0, gridLetter a b⟩, (3 : Fin 4)⟩)
    (ArcDiagram.subst_pair_outer_inner (E := fun _ => wordArcs (gridLetters n))
      (y := ⟨gridLetter a b, (3 : Fin 4)⟩) (traceArcs_pair_outer_top n n n a)
      (gridArcs_pair_top_low a hb))

/-- Consecutive letters of a chain stay joined. -/
theorem closedGridArcs_pair_over (a : Fin n) {b b' : Fin n} (hb : (b' : ℕ) = b + 1) :
    (closedGridArcs n).pair (closedEnd a b 1) = closedEnd a b' 3 :=
  closedGridArcs_pair_of_subst (x := Sum.inr ⟨⟨0, gridLetter a b⟩, (1 : Fin 4)⟩)
    (y := Sum.inr ⟨⟨0, gridLetter a b'⟩, (3 : Fin 4)⟩)
    (ArcDiagram.subst_pair_inner_self (D := traceArcs n n n)
      (E := fun _ => wordArcs (gridLetters n)) (i := (0 : Fin 1)) (j := gridLetter a b)
      (y := ⟨gridLetter a b', (3 : Fin 4)⟩) (gridArcs_pair_over a hb))

/-- The same places of consecutive chains stay joined. -/
theorem closedGridArcs_pair_under (b : Fin n) {a a' : Fin n} (ha : (a' : ℕ) = a + 1) :
    (closedGridArcs n).pair (closedEnd a b 2) = closedEnd a' b 0 :=
  closedGridArcs_pair_of_subst (x := Sum.inr ⟨⟨0, gridLetter a b⟩, (2 : Fin 4)⟩)
    (y := Sum.inr ⟨⟨0, gridLetter a' b⟩, (0 : Fin 4)⟩)
    (ArcDiagram.subst_pair_inner_self (D := traceArcs n n n)
      (E := fun _ => wordArcs (gridLetters n)) (i := (0 : Fin 1)) (j := gridLetter a b)
      (y := ⟨gridLetter a' b, (0 : Fin 4)⟩) (gridArcs_pair_under b ha))

/-- The last chain turns back into the last letters of the chains. -/
theorem closedGridArcs_pair_turn (t : Fin n) {a b : Fin n} (ha : (a : ℕ) + 1 = n)
    (hb : (b : ℕ) + 1 = n) :
    (closedGridArcs n).pair (closedEnd a t 2) = closedEnd t b 1 := by
  refine closedGridArcs_pair_of_subst (x := Sum.inr ⟨⟨0, gridLetter a t⟩, (2 : Fin 4)⟩)
    (y := Sum.inr ⟨⟨0, gridLetter t b⟩, (1 : Fin 4)⟩)
    (ArcDiagram.subst_pair_inner_inner (D := traceArcs n n n)
      (E := fun _ => wordArcs (gridLetters n)) (i := (0 : Fin 1)) (i' := (0 : Fin 1))
      (j := gridLetter a t) (p := (2 : Fin 4))
      (r := boundaryEquiv (n + n) (n + n) (Sum.inr (t.natAdd n)))
      (y := ⟨gridLetter t b, (1 : Fin 4)⟩) ?_ (traceArcs_pair_closed' n n n t) ?_)
  · exact (congrArg _ (gridArcs_pair_top_high t ha).symm).trans
      ((wordArcs (gridLetters n)).pair_pair _)
  · exact gridArcs_pair_bottom_high t hb

/-! ### A box on the curl -/

/-- The sizes of the holes: the box, then the crossings. -/
abbrev curlBoxSizes (n : ℕ) : Fin (n * n + 1) → ℕ := Fin.cases (n + n) fun _ => 4

/-- The contents of the two holes of a stack: the box, and the closed grid below it. -/
def curlParts (n : ℕ) : ∀ s : Fin 2, ArcDiagram (Fin (![1, (gridLetters n).length] s))
    (fun _ => ![n + n, 4] s) (stackSizes n n n s)
  | ⟨0, _⟩ => ArcDiagram.radial (n + n)
  | ⟨1, _⟩ => closedGridArcs n

/-- The holes of the box on the curl. -/
def curlSlots (n : ℕ) :
    (Σ s : Fin 2, Fin (![1, (gridLetters n).length] s)) ≃ Fin (n * n + 1) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, p⟩ => (gridCell n p).succ
  invFun := Fin.cases ⟨0, (0 : Fin 1)⟩ fun c => ⟨1, (gridCell n).symm c⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, p⟩
    match s, hs, p with
    | 0, _, p =>
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | 1, _, p =>
      exact (Fin.cases_succ _).trans
        (congrArg (Sigma.mk (1 : Fin 2)) ((gridCell n).symm_apply_apply p))
  right_inv := Fin.cases rfl fun c => congrArg Fin.succ ((gridCell n).apply_symm_apply c)

/-- The holes keep their sizes. -/
theorem curlSlots_sizes (n : ℕ) (c : Fin (n * n + 1)) :
    ![n + n, 4] ((curlSlots n).symm c).1 = curlBoxSizes n c :=
  Fin.cases rfl (fun _ => rfl) c

/-- The **diagram of a box on a cabled curl**: hole `0` is the box, and hole
`(finProdFinEquiv (a, b)).succ` the crossing `(a, b)`. -/
def curlBoxArcs (n : ℕ) : ArcDiagram (Fin (n * n + 1)) (curlBoxSizes n) (n + n) :=
  ArcDiagram.joined (stackArcs n n n) (curlParts n) (curlSlots n) (curlSlots_sizes n)

/-- The pieces can be drawn. -/
theorem isDrawable_curlParts (n : ℕ) : ∀ s, (curlParts n s).IsDrawable
  | ⟨0, _⟩ => ArcDiagram.isDrawable_radial _
  | ⟨1, _⟩ => isDrawable_closedGridArcs n

/-- It can be drawn. -/
theorem isDrawable_curlBoxArcs (n : ℕ) : (curlBoxArcs n).IsDrawable :=
  ArcDiagram.isDrawable_joined (isDrawable_stackArcs n n n) (isDrawable_curlParts n)

/-- A point of the box. -/
abbrev curlBoxEnd (r : Fin (n + n)) : ArcEnd (Fin (n * n + 1)) (curlBoxSizes n) (n + n) :=
  Sum.inr ⟨0, r⟩

/-- A point of a crossing. -/
abbrev curlCrossEnd (a b : Fin n) (q : Fin 4) :
    ArcEnd (Fin (n * n + 1)) (curlBoxSizes n) (n + n) :=
  Sum.inr ⟨(finProdFinEquiv (a, b)).succ, q⟩

/-- The marked points of the two pieces as those of the box on the curl. -/
abbrev curlJoin (n : ℕ) :
    ArcEnd (Σ s : Fin 2, Fin (![1, (gridLetters n).length] s)) (fun x => ![n + n, 4] x.1) (n + n) →
      ArcEnd (Fin (n * n + 1)) (curlBoxSizes n) (n + n) :=
  ArcDiagram.joinEnd (ls := fun s (_ : Fin (![1, (gridLetters n).length] s)) => ![n + n, 4] s)
    (curlSlots n) (curlSlots_sizes n)

/-- An arc of the stack is one of the box on the curl. -/
theorem curlBoxArcs_pair_of_subst
    {x y : ArcEnd (Σ s : Fin 2, Fin (![1, (gridLetters n).length] s)) (fun x => ![n + n, 4] x.1)
      (n + n)}
    (h : ((stackArcs n n n).subst (curlParts n)).pair x = y) :
    (curlBoxArcs n).pair (curlJoin n x) = curlJoin n y :=
  ArcDiagram.joined_pair_of_eq h

/-- The name of a point of a crossing. -/
theorem joinEnd_gridLetter (a b : Fin n) (q : Fin 4) :
    curlJoin n (Sum.inr ⟨⟨1, gridLetter a b⟩, q⟩) = curlCrossEnd a b q := by
  have h : curlSlots n ⟨1, gridLetter a b⟩ = (finProdFinEquiv (a, b)).succ :=
    congrArg Fin.succ ((gridCell n).apply_symm_apply _)
  exact congrArg Sum.inr (Sigma.ext h ((Fin.heq_ext_iff (congrArg (curlBoxSizes n) h)).2 rfl))

/-- A bottom point runs into the first row. -/
theorem curlBoxArcs_pair_bottom (b : Fin n) {a : Fin n} (ha : (a : ℕ) = 0) :
    (curlBoxArcs n).pair (Sum.inl (boundaryEquiv n n (Sum.inl b))) = curlCrossEnd a b 0 :=
  (curlBoxArcs_pair_of_subst (x := Sum.inl _)
    (y := Sum.inr ⟨⟨1, gridLetter a b⟩, (0 : Fin 4)⟩)
    (ArcDiagram.subst_pair_outer_inner (E := curlParts n) (i := (1 : Fin 2))
      (y := ⟨gridLetter a b, (0 : Fin 4)⟩) (stackArcs_pair_outer_bottom n n n b)
      (closedGridArcs_pair_bottom b ha))).trans (joinEnd_gridLetter a b 0)

/-- A top point runs into the box. -/
theorem curlBoxArcs_pair_top (a : Fin n) :
    (curlBoxArcs n).pair (Sum.inl (boundaryEquiv n n (Sum.inr a))) =
      curlBoxEnd (boundaryEquiv n n (Sum.inr a)) :=
  curlBoxArcs_pair_of_subst (x := Sum.inl _)
    (y := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv n n (Sum.inr a)⟩)
    (ArcDiagram.subst_pair_outer_inner (E := curlParts n) (i := (0 : Fin 2))
      (y := ⟨(0 : Fin 1), boundaryEquiv n n (Sum.inr a)⟩) (stackArcs_pair_outer_top n n n a) rfl)

/-- The bottom of the box runs into the first column. -/
theorem curlBoxArcs_pair_box (a : Fin n) {b : Fin n} (hb : (b : ℕ) = 0) :
    (curlBoxArcs n).pair (curlBoxEnd (boundaryEquiv n n (Sum.inl a))) = curlCrossEnd a b 3 :=
  (curlBoxArcs_pair_of_subst
    (x := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv n n (Sum.inl a)⟩)
    (y := Sum.inr ⟨⟨1, gridLetter a b⟩, (3 : Fin 4)⟩)
    (ArcDiagram.subst_pair_inner_inner (E := curlParts n) (i := (0 : Fin 2)) (i' := (1 : Fin 2))
      (r := boundaryEquiv n n (Sum.inl a)) (y := ⟨gridLetter a b, (3 : Fin 4)⟩) rfl
      (stackArcs_pair_upper_bottom n n n a) (closedGridArcs_pair_top a hb))).trans
    (joinEnd_gridLetter a b 3)

/-- The over strand `a` runs through its row. -/
theorem curlBoxArcs_pair_over (a : Fin n) {b b' : Fin n} (hb : (b' : ℕ) = b + 1) :
    (curlBoxArcs n).pair (curlCrossEnd a b 1) = curlCrossEnd a b' 3 := by
  rw [← joinEnd_gridLetter, ← joinEnd_gridLetter]
  exact curlBoxArcs_pair_of_subst (ArcDiagram.subst_pair_inner_self
    (E := curlParts n) (i := (1 : Fin 2)) (closedGridArcs_pair_over a hb))

/-- The under strand `b` runs through its column. -/
theorem curlBoxArcs_pair_under (b : Fin n) {a a' : Fin n} (ha : (a' : ℕ) = a + 1) :
    (curlBoxArcs n).pair (curlCrossEnd a b 2) = curlCrossEnd a' b 0 := by
  rw [← joinEnd_gridLetter, ← joinEnd_gridLetter]
  exact curlBoxArcs_pair_of_subst (ArcDiagram.subst_pair_inner_self
    (E := curlParts n) (i := (1 : Fin 2)) (closedGridArcs_pair_under b ha))

/-- The strand `t` leaves its column and comes back along its row. -/
theorem curlBoxArcs_pair_turn (t : Fin n) {a b : Fin n} (ha : (a : ℕ) + 1 = n)
    (hb : (b : ℕ) + 1 = n) :
    (curlBoxArcs n).pair (curlCrossEnd a t 2) = curlCrossEnd t b 1 := by
  rw [← joinEnd_gridLetter, ← joinEnd_gridLetter]
  exact curlBoxArcs_pair_of_subst (ArcDiagram.subst_pair_inner_self
    (E := curlParts n) (i := (1 : Fin 2)) (closedGridArcs_pair_turn t ha hb))

/-- It has no closed arc. -/
theorem loops_curlBoxArcs (n : ℕ) : (curlBoxArcs n).loops = 0 := by
  rw [curlBoxArcs, ArcDiagram.joined_loops,
    ArcDiagram.subst_loops_of_forall_exists_inner fun s p => ?_]
  · simp [stackArcs, Fin.sum_univ_two, curlParts, ArcDiagram.radial, loops_closedGridArcs]
  · match s, p with
    | ⟨0, _⟩, p => exact ⟨_, rfl⟩
    | ⟨1, _⟩, p =>
      obtain ⟨u | v, rfl⟩ := (boundaryEquiv n n).surjective p
      · exact ⟨_, closedGridArcs_pair_bottom u (a := ⟨0, u.pos⟩) rfl⟩
      · exact ⟨_, closedGridArcs_pair_top v (b := ⟨0, v.pos⟩) rfl⟩

/-! ### The complex -/

noncomputable section

open ShiftedDotted (shiftBy)

attribute [local instance] additive_mapMat

section Moved

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u} [Category.{v} B] [Preadditive B]
  {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

/-- A functor applied to a moved complex moves it along the composite. -/
def mapShiftedComplexIso {Φ : A ⥤ B} [Φ.Additive] {Ψ : B ⥤ C} [Ψ.Additive] {Φ' : A ⥤ C}
    [Φ'.Additive] (η : Φ ⋙ Ψ ≅ Φ') (a : ℤ) (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ A) c) :
    (Ψ.mapMat_.mapHomologicalComplex c).obj (shiftedComplex Φ a hc K) ≅
      shiftedComplex Φ' a hc K :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _)
    (fun p x => η.app ((K.X (p - a)).X x))
    fun p q _ x y => η.hom.naturality (K.d (p - a) (q - a) x y)

end Moved

variable (R : Type) [CommRing R]

/-- Two moves are one. -/
def shiftByAddIso (k : ℕ) (s t : ℤ) : shiftBy R k s ⋙ shiftBy R k t ≅ shiftBy R k (s + t) :=
  NatIso.ofComponents
    (fun X => eqToIso (ShiftedDotted.eq_of_obj_eq rfl (add_assoc X.obj.shift s t)))
    fun {X Y} f => by
      simp only [eqToIso.hom]
      refine ShiftedDotted.eqToHom_square _ _ _ _ ?_
      exact HEq.rfl

/-- A complex in the box and one in every crossing. -/
def curlBoxFamily (n : ℕ) (X : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ) :
    ∀ c, CochainComplex (Mat_ (ShiftedDotted R (curlBoxSizes n c))) ℤ :=
  Fin.cases (motive := fun c => CochainComplex (Mat_ (ShiftedDotted R (curlBoxSizes n c))) ℤ) X
    fun _ => K

variable {R}

/-- They are bounded above. -/
theorem boundedAbove_curlBoxFamily {n : ℕ}
    {X : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
    {K : CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ} (hX : boundedAbove X)
    (hK : boundedAbove K) : ∀ c, boundedAbove (curlBoxFamily R n X K c) :=
  Fin.cases hX fun _ => hK

/-- The closed grid on the moved brackets is the traced complex of the grid. -/
theorem nonempty_traceWord_closedGridArcs (n : ℕ) :
    Nonempty (traceWord R n n (gridWord n n) ≅
      boundedAboveOperation ((closedGridArcs n).shiftedDotOp (isDrawable_closedGridArcs n))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_closedGridArcs n)) (Or.inl rfl)
        (fun _ => holeComplex R) fun _ => boundedAbove_holeComplex R) := by
  obtain ⟨eW⟩ := nonempty_braidWordComplex_wordArcs R (gridLetters n)
  let W := boundedAboveOperation
    ((wordArcs (gridLetters n)).shiftedDotOp (isDrawable_wordArcs (gridLetters n)))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs (gridLetters n)))
    (Or.inl rfl) (fun _ => holeComplex R) fun _ => boundedAbove_holeComplex R
  have hW : boundedAbove W := boundedAbove_boundedAboveOperation _ _ _ _ _
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R ((n + n) + (n + n)))) ⋙
      (traceArcs n n n).shiftedDotOp (isDrawable_traceArcs n n n)).Additive :=
    traceFunctor_additive n n n R
  obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_traceArcs n n n)) (Or.inl rfl) W hW
  obtain ⟨eT⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R)
    (sh := ComplexShape.up ℤ) (traceArcs n n n) (isDrawable_traceArcs n n n)
    (fun _ => wordArcs (gridLetters n)) (fun _ => isDrawable_wordArcs (gridLetters n))
    (closedSlots _) (fun _ => rfl) (closedGridArcs n) (isDrawable_closedGridArcs n)
    (fun _ => closedGridArcs_pair_of_subst rfl)
    (ArcDiagram.joined_loops (D := traceArcs n n n) (E := fun _ => wordArcs (gridLetters n))
      (e := closedSlots _) (h := fun _ => rfl)) (Or.inl rfl) (fun _ _ => holeComplex R)
    (fun _ _ => boundedAbove_holeComplex R) (fun _ => holeComplex R)
    (fun _ => boundedAbove_holeComplex R) fun _ => HEq.rfl
  exact ⟨((traceFunctor n n n R).mapMat_.mapHomologicalComplex _).mapIso eW ≪≫ eU.symm ≪≫
    eT.symm⟩

/-- A complex on the traced grid is the operation of the diagram on the moved brackets. -/
theorem nonempty_stackComplex_traceWord_curlBoxArcs (n : ℕ)
    (X : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) (hX : boundedAbove X) :
    Nonempty (stackComplex (Or.inl rfl) X (traceWord R n n (gridWord n n)) hX
        (boundedAbove_traceWord R n n _) ≅
      boundedAboveOperation ((curlBoxArcs n).shiftedDotOp (isDrawable_curlBoxArcs n))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_curlBoxArcs n)) (Or.inl rfl)
        (curlBoxFamily R n X (holeComplex R))
        (boundedAbove_curlBoxFamily hX (boundedAbove_holeComplex R))) := by
  let Ω : ∀ s : Fin 2, Fin (![1, (gridLetters n).length] s) →
      CochainComplex (Mat_ (ShiftedDotted R (![n + n, 4] s))) ℤ := fun s => match s with
    | ⟨0, _⟩ => fun _ => X
    | ⟨1, _⟩ => fun _ => holeComplex R
  have hΩ : ∀ s j, boundedAbove (Ω s j) := fun s => match s with
    | ⟨0, _⟩ => fun _ => hX
    | ⟨1, _⟩ => fun _ => boundedAbove_holeComplex R
  obtain ⟨eR⟩ := ArcDiagram.nonempty_boundedAboveOperation_radial
    (ArcDiagram.isDrawable_radial (n + n)) (Or.inl rfl) X hX
  obtain ⟨eG⟩ := nonempty_traceWord_closedGridArcs (R := R) n
  obtain ⟨eT⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R)
    (sh := ComplexShape.up ℤ) (stackArcs n n n) (isDrawable_stackArcs n n n)
    (curlParts n) (isDrawable_curlParts n) (curlSlots n) (curlSlots_sizes n) (curlBoxArcs n)
    (isDrawable_curlBoxArcs n) (fun _ => curlBoxArcs_pair_of_subst rfl)
    (ArcDiagram.joined_loops (D := stackArcs n n n) (E := curlParts n) (e := curlSlots n)
      (h := curlSlots_sizes n)) (Or.inl rfl) Ω hΩ
    (curlBoxFamily R n X (holeComplex R))
    (boundedAbove_curlBoxFamily hX (boundedAbove_holeComplex R))
    fun c => Fin.cases (motive := fun c => HEq (Ω ((curlSlots n).symm c).1
      ((curlSlots n).symm c).2) (curlBoxFamily R n X (holeComplex R) c))
      HEq.rfl (fun _ => HEq.rfl) c
  refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫ eT.symm⟩
  intro ⟨s, hs⟩
  match s, hs with
  | 0, _ => exact eR.symm
  | 1, _ => exact eG

/-- **A complex on a cabled curl** is, moved by `-(n + n * n)` and `-(n * n)`, the operation of
the diagram on it and on brackets of crossings. -/
theorem nonempty_stackComplex_curlComplex (n : ℕ)
    (X : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) (hX : boundedAbove X) :
    Nonempty (stackComplex (Or.inl rfl) X (curlComplex R n) hX (boundedAbove_curlComplex R n) ≅
      shiftedComplex (shiftBy R (n + n) (-((n : ℤ) + n * n))) (-((n : ℤ) * n)) (Or.inl rfl)
        (boundedAboveOperation ((curlBoxArcs n).shiftedDotOp (isDrawable_curlBoxArcs n))
          (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_curlBoxArcs n)) (Or.inl rfl)
          (curlBoxFamily R n X (crossingBracket R true))
          (boundedAbove_curlBoxFamily hX (boundedAbove_crossingBracket R true)))) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have hT := boundedAbove_traceWord R n n (gridWord n n)
  have hT' := boundedAbove_mapMat (shiftBy R (n + n) (-(n : ℤ))) hT
  obtain ⟨eC⟩ := nonempty_stackComplex_shiftedId_top (b := n) hc (-(n : ℤ)) hT
  obtain ⟨eB⟩ := nonempty_stackComplex_shiftBy_bot hc (-(n : ℤ)) hX hT hT'
  obtain ⟨eS⟩ := nonempty_stackComplex_traceWord_curlBoxArcs n X hX
  let s : Fin (n * n + 1) → ℤ := Fin.cases 0 fun _ => -1
  have hs : ∑ c, s c = -((n : ℤ) * n) := by simp [s, Fin.sum_univ_succ]
  obtain ⟨eM⟩ := nonempty_boundedAboveOperation_shift
    (fun c => shiftBy R (curlBoxSizes n c) (s c)) (shiftBy R (n + n) (∑ c, s c))
    ((curlBoxArcs n).shiftedDotOpShiftIso (isDrawable_curlBoxArcs n) s)
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_curlBoxArcs n))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_curlBoxArcs n)) hc s
    (curlBoxFamily R n X (crossingBracket R true))
    (boundedAbove_curlBoxFamily hX (boundedAbove_crossingBracket R true))
  obtain ⟨z⟩ := nonempty_shiftedComplex_zero (n + n) hc X
  have η : ∀ c, curlBoxFamily R n X (holeComplex R) c ≅
      shiftedComplex (shiftBy R (curlBoxSizes n c) (s c)) (s c) hc
        (curlBoxFamily R n X (crossingBracket R true) c) :=
    Fin.cases z.symm fun _ => Iso.refl _
  refine ⟨stackComplexMapIso hc hX (boundedAbove_curlComplex R n) hX hT' (Iso.refl X) eC ≪≫ eB ≪≫
    ((shiftBy R (n + n) (-(n : ℤ))).mapMat_.mapHomologicalComplex _).mapIso
      (eS ≪≫ boundedAboveMapIso (hF := ArcDiagram.isSlotAdditive_shiftedDotOp R _
        (isDrawable_curlBoxArcs n)) (hc := hc) _ _ η ≪≫ eM) ≪≫
    mapShiftedComplexIso (shiftByAddIso R (n + n) _ _) _ hc _ ≪≫ eqToIso ?_⟩
  simp only [hs, show -((n : ℤ) * n) + -(n : ℤ) = -((n : ℤ) + n * n) by ring]

end

end BarNatan
