/-
Gluing a closed boundary acts on the two cells separately.
-/
import Canon.Lemmas.ChainFactorization.Cellular.InsertComm

/-!
# Gluing a closed boundary, side by side

In a pair of cells the second one stands in front and contains all the corners of the glued
circle.  So gluing a closed boundary takes the annulus out of the first cell, moving its markers
to the front, and inserts them into the second cell.

* `ChainFactorization.CellList.HostsCorners`: the corners with room lie in the second part.
* `ChainFactorization.CellList.insertAnnulus`: the insertion into the second part.
* `ChainFactorization.CellList.glueClosed_split`: gluing a closed boundary is both together.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- An insertion loses no slot. -/
theorem mem_slots_insertAfter (d : ℤ) {x a : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (h : ∃ y ∈ g, a ∈ y.word.map Prod.fst) :
    ∃ y ∈ (insertAfter d x B g).2, a ∈ y.word.map Prod.fst := by
  induction g with
  | nil => simp at h
  | cons y g ih =>
    obtain ⟨z, hz, haz⟩ := h
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw hp]
      rcases List.mem_cons.1 hz with rfl | hz
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rw [CellItem.word_modifyWord (by rw [hw]; simp)]
        rw [hw] at haz
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at haz ⊢
        rcases haz with h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inr h))]
      · exact ⟨z, List.mem_cons_of_mem _ hz, haz⟩
    · rw [insertAfter_cons_of_notMem d B g hy]
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨z, List.mem_cons_self, haz⟩
      · obtain ⟨z', hz', h⟩ := ih ⟨z, hz, haz⟩
        exact ⟨z', List.mem_cons_of_mem _ hz', h⟩

/-- Blocks inserted at slots of the first of two lists stay in it. -/
theorem foldr_insertAfter_append (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g g' : List (CellItem L W CI OI OO)}
    (h : ∀ b ∈ blocks, b.2 = [] ∨ ∃ y ∈ g, b.1 ∈ y.word.map Prod.fst) :
    blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (e, g ++ g') =
      (e + (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).1,
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2 ++ g') ∧
      ∀ a, (∃ y ∈ g, a ∈ y.word.map Prod.fst) →
        ∃ y ∈ (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2, a ∈ y.word.map Prod.fst := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    obtain ⟨e₁, hkeep⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.foldr_cons, e₁]
    refine ⟨?_, fun a ha => mem_slots_insertAfter d _ (hkeep a ha)⟩
    rcases h b List.mem_cons_self with hb | hb
    · simp [hb, insertAfter_nil]
    · rw [insertAfter_append_left d _ (hkeep _ hb)]
      simp [add_assoc]

/-- The keys of a chain of corners are those of the blocks. -/
theorem cornerLabels_lookup_eq_none {cur : Option L} {blocks : List (ℕ × List (ℕ × Option L))}
    {a : ℕ} (h : a ∉ blocks.map Prod.fst) : (cornerLabels cur blocks).lookup a = none := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨x, B⟩ := b
    rw [cornerLabels, List.lookup_cons, beq_false_of_ne h.1]
    exact ih h.2

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- The corners along the glued circle `c` that have room lie on items of `g`. -/
def HostsCorners (g₀ g : List (PairItem α β γ)) (c : Fin β.numClosed) : Prop :=
  ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s → ∀ x ∈ circleCorners g₀ s,
    (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true →
      ∃ y ∈ g, x ∈ y.word.map Prod.fst

/-- The markers of an annulus with word `w` inserted along the glued circle `c` of `g`, the marked
point taking the name of its first slot. -/
def insertAnnulus (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (w : List (ℕ × Option L)) (g : List (PairItem α β γ)) :
    List (ℤ × List (PairItem α β γ)) :=
  match (g₀.filterMap CellItem.closedInIndex).lookup (.inr c), w with
  | some s, first :: rest =>
    let corners := circleCorners g₀ s
    let room := corners.map fun x => g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x
    (distributions room rest).map fun pieces =>
      let blocks := corners.zip pieces
      let inserted := blocks.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (0, g)
      let labels := cornerLabels first.2 blocks
      let relabel : ℕ × Option L → ℕ × Option L := fun z =>
        match labels.lookup z.1 with
        | some l => (if z.1 = s then first.1 else z.1, l)
        | none => z
      (inserted.1, (inserted.2.filter fun x =>
        (x.closedInIndex.map Prod.fst) != some (Sum.inr c)).map
          (CellItem.modifyWord (List.map relabel)))
  | _, _ => []

/-- An item out of the way of the gluing of `c`: it is neither its annulus nor its closed boundary
and none of its slots is a corner on its circle. -/
def IsAway (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed) (y : PairItem α β γ) : Prop :=
  y.annulusIndex ≠ some (.inr c) ∧ y.closedInIndex.map Prod.fst ≠ some (.inr c) ∧
    ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ z ∈ y.word, z.1 ∉ circleCorners g₀ s

/-- **Gluing a closed boundary of a pair**: the annulus leaves the first cell, its markers enter
the second. -/
theorem glueClosed_split (d : ℤ) {g₀ : List (PairItem α β γ)} {c : Fin β.numClosed} {e : ℤ}
    {g A C : List (PairItem α β γ)} {w : List (ℕ × Option L)}
    (hg : ∀ y ∈ g, y.annulusIndex ≠ some (.inr c)) (hhost : HostsCorners g₀ g c)
    (hA : ∀ y ∈ A, IsAway g₀ c y) (hC : ∀ y ∈ C, IsAway g₀ c y) :
    glueClosed d g₀ c (e, g ++ (A ++ .annulus (.inr c) w :: C)) =
      (insertAnnulus d g₀ c w g).map fun t =>
        (e + ((w.length - 1 : ℕ) : ℤ) * (itemsDegree d g + itemsDegree d A + 1) + t.1,
          t.2 ++ (A ++ C)) := by
  have hpre : ∀ y ∈ g ++ A, (y.annulusIndex != some (.inr c)) = true := fun y hy => by
    rw [bne_some_inr]
    exact (List.mem_append.1 hy).elim (hg y) fun h => (hA y h).1
  have htake : (g ++ (A ++ CellItem.annulus (.inr c) w :: C)).takeWhile
      (fun x => x.annulusIndex != some (.inr c)) = g ++ A := by
    rw [← List.append_assoc, List.takeWhile_append_of_pos hpre, List.takeWhile_cons_of_neg,
      List.append_nil]
    simp [(bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) w :
      PairItem α β γ).annulusIndex = some (.inr c))]
  have hdrop : (g ++ (A ++ CellItem.annulus (.inr c) w :: C)).drop (g ++ A).length =
      CellItem.annulus (.inr c) w :: C := by
    rw [← List.append_assoc]
    exact List.drop_left' rfl
  unfold glueClosed insertAnnulus
  simp only [htake, hdrop]
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => rfl
  | some s =>
    cases w with
    | nil => rfl
    | cons first rest =>
      simp only [List.map_map, Function.comp_def, List.length_cons, Nat.add_sub_cancel]
      refine List.map_congr_left fun pieces hp => ?_
      obtain ⟨hfit, -⟩ := mem_distributions.1 hp
      have hblocks : ∀ b ∈ (circleCorners g₀ s).zip pieces,
          b.2 = [] ∨ ∃ y ∈ g, b.1 ∈ y.word.map Prod.fst := by
        rintro ⟨x, B⟩ hb
        by_cases hx : (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
        · exact .inr (hhost s hl x (List.of_mem_zip hb).1 hx)
        · refine .inl (List.forall₂_zip hfit (a := g₀.any fun y => y.isStable &&
            y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
          rw [List.zip_map_left]
          exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
      rw [List.append_assoc, (foldr_insertAfter_append d ((circleCorners g₀ s).zip pieces) _
        hblocks).1]
      refine Prod.ext ?_ ?_
      · simp only [itemsDegree, List.map_append, List.sum_append]
        ring
      · simp only [List.filter_append, List.map_append]
        have haway : ∀ y ∈ A ++ C, IsAway g₀ c y := fun y hy =>
          (List.mem_append.1 hy).elim (hA y) (hC y)
        congr 1
        rw [← List.map_append, ← List.filter_append, List.filter_eq_self.2 fun y hy =>
          (bne_some_inr _ _).2 (haway y hy).2.1]
        refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
        rw [CellItem.modifyWord_eq_const, (List.map_congr_left fun z hz => ?_).trans
          (List.map_id y.word)]
        · cases y <;> rfl
        · rw [cornerLabels_lookup_eq_none fun h => (haway y hy).2.2 s hl z hz ?_]
          · rfl
          · obtain ⟨b, hb, hbz⟩ := List.mem_map.1 h
            exact hbz ▸ (List.of_mem_zip hb).1

end CellList

end ChainFactorization
