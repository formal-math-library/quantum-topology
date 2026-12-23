import Canon.CobordismProgram.Chains.Proofs.OuterParent
import Canon.CobordismProgram.Wall.Proofs.Values.OuterRegion

/-!
# The images of an outer cell

An outer parent read at its four cuts gives chains on the region of an outer cell.  On the old
faces these are earlier.  On the others they are the parent seen by all levels, or the child, alone
or next to a strand, seen by all levels but the top one; so there the cuts and the levels are
determined by the chain.

## Main definitions

* `CobordismProgram.Chains.outerLevels`, `outerCuts`: the levels and cuts of a map out of the
  index of an outer cell.
* `CobordismProgram.Chains.outerImage p u`: the components of the image of such a map.

## Main results

* `CobordismProgram.Chains.outerRegion_le_validFaces`: the parent is read on the region.
* `CobordismProgram.Chains.stage_lt_of_old`, `outerImage_cases`: old and new images.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent)
open CobordismProgram.Walls (outerIndex outerRegion outerOld IsLong upperLevels mem_upperLevels
  mem_outerFaces)

namespace CobordismProgram.Chains

variable {n c k : ℕ} {d : Local.Index 2} (p : Parent n c (c + 1))
  (u : Local.Index.mk 1 (outerIndex c) ⟶ d)

/-- The levels of a map out of the index of an outer cell, numbered from the top. -/
abbrev outerLevels : Fin ((d.2.unop 1).len + 1) →o Fin (c + 1 + 1) :=
  levels (u.2.unop 1)

/-- The cuts of a map out of the index of an outer cell. -/
abbrev outerCuts : Fin ((d.2.unop 0).len + 1) →o Fin 4 :=
  (u.2.unop 0).toOrderHom

/-- The components of the parent between the end cuts of a map, seen by its levels. -/
def outerImage : List (List (Crossing (d.2.unop 1).len Unit)) :=
  pieces (outerLevels u) ((parentCuts p).map
    (homOfLE ((outerCuts u).monotone (Fin.zero_le (Fin.last _))))).1

/-- A map of levels which meets all levels but perhaps the top one. -/
def Covers (θ : Fin (k + 1) →o Fin (c + 1 + 1)) : Prop :=
  ∀ j : Fin (c + 1 + 1), (j : ℕ) ≤ c → ∃ x, θ x = j

/-- The parent is read on the region of its cell. -/
theorem outerRegion_le_validFaces : outerRegion c ≤ validFaces (q := outerIndex c)
    (parentCuts p) := by
  intro G hG hl x hx
  obtain ⟨h2, h1⟩ := hG hl
  match (x : Fin 4), hx with
  | 0, _ =>
    rcases finish_isEnd (c + 1) true p.1 with e | e
    · exact Or.inr fun v _ ↦ (le_of_eq e).trans (Nat.zero_le _)
    · exact Or.inl fun v _ ↦ (Fin.rev (v : Fin (c + 2))).isLt.trans_le (le_of_eq e.symm)
  | 1, hx =>
    by_cases h : ∃ v ∈ (G.1 1 : Finset (Fin (c + 2))), 2 ≤ v.val
    · obtain ⟨w, hw, hw2⟩ := h
      refine Or.inl fun v hv ↦ ?_
      have hw' : (w : Fin (c + 2)).val < c + 1 + 1 := (w : Fin (c + 2)).isLt
      rw [h1 hx w hw hw2 v hv]
      change c + 1 + 1 - ((w : Fin (c + 2)).val + 1) < c
      omega
    · push Not at h
      refine Or.inr fun v hv ↦ ?_
      have := h v hv
      change c ≤ c + 1 + 1 - ((v : Fin (c + 2)).val + 1)
      omega
  | 2, hx =>
    by_cases h : (0 : Fin (c + 2)) ∈ (G.1 1 : Finset (Fin (c + 2)))
    · refine Or.inr fun v hv ↦ ?_
      rw [h2 hx h v hv]
      exact le_rfl
    · refine Or.inl fun v hv ↦ ?_
      have hv0 : (v : Fin (c + 2)) ≠ 0 := fun e ↦ h (e ▸ hv)
      have := Fin.pos_of_ne_zero hv0
      change c + 1 + 1 - ((v : Fin (c + 2)).val + 1) < c + 1
      omega
  | 3, _ => exact Or.inr fun v _ ↦ Nat.zero_le _

/-- The levels of a face are those of the map. -/
theorem mem_levels_face {v : Fin (c + 2)} :
    v ∈ ((Local.face (d := d) u).1 1 : Finset (Fin (c + 2))) ↔
      ∃ x, outerLevels u x = Fin.rev v := by
  constructor
  · intro h
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
    refine ⟨y.rev, ?_⟩
    change Fin.rev ((u.2.unop 1).toOrderHom y.rev.rev) = Fin.rev ((u.2.unop 1).toOrderHom y)
    rw [Fin.rev_rev]
  · rintro ⟨x, hx⟩
    exact Finset.mem_image.2 ⟨x.rev, Finset.mem_univ _, Fin.rev_injective hx⟩

/-- The cuts of a face are those of the map. -/
theorem mem_cuts_face {v : Fin 4} :
    v ∈ ((Local.face (d := d) u).1 0 : Finset (Fin 4)) ↔ ∃ i, outerCuts u i = v :=
  ⟨fun h ↦ (Finset.mem_image.1 h).imp fun _ h ↦ h.2,
    fun ⟨i, hi⟩ ↦ Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩⟩

/-- All upper levels are met when all levels but the top one are. -/
theorem upperLevels_eq_univ_iff :
    upperLevels ((Local.face (d := d) u).1 1) = Finset.univ ↔ Covers (outerLevels u) := by
  rw [Finset.eq_univ_iff_forall]
  refine ⟨fun h j hj ↦ ?_, fun h i ↦ mem_upperLevels.2 ((mem_levels_face u).2 ?_)⟩
  · obtain ⟨x, hx⟩ := (mem_levels_face u).1
      (mem_upperLevels.1 (h (⟨c - j, by omega⟩ : Fin (c + 1))))
    refine ⟨x, hx.trans (Fin.ext ?_)⟩
    simp only [Fin.val_rev, Fin.val_succ]
    omega
  · refine h _ ?_
    simp only [Fin.val_rev, Fin.val_succ]
    omega

variable {u}

section Region

variable (hu : Local.face (d := d) u ∈ outerRegion c) (hl : 0 ∈ Local.labels u)

include hu hl

/-- Over the top level alone the cut in the slab of the first turn is valid. -/
theorem levels_eq_of_cut_two {i : Fin ((d.2.unop 0).len + 1)} (hi : outerCuts u i = 2)
    {x : Fin ((d.2.unop 1).len + 1)} (hx : outerLevels u x = Fin.last (c + 1))
    (y : Fin ((d.2.unop 1).len + 1)) : outerLevels u y = Fin.last (c + 1) := by
  have hx' : (0 : Fin (c + 2)) ∈ (Local.face (d := d) u).1 1 :=
    (mem_levels_face u).2 ⟨x, hx.trans (Fin.rev_zero _).symm⟩
  have h := (hu hl).1 ((mem_cuts_face u).2 ⟨i, hi⟩) hx' (Fin.rev (outerLevels u y))
    ((mem_levels_face u).2 ⟨y, (Fin.rev_rev _).symm⟩)
  exact (Fin.rev_rev (outerLevels u y)).symm.trans ((congrArg Fin.rev h).trans (Fin.rev_zero _))

/-- Over a lower level the third cut is valid only if it is the only one. -/
theorem levels_eq_of_cut_one {i : Fin ((d.2.unop 0).len + 1)} (hi : outerCuts u i = 1)
    {x : Fin ((d.2.unop 1).len + 1)} (hx : (outerLevels u x : ℕ) < c)
    (y : Fin ((d.2.unop 1).len + 1)) : outerLevels u y = outerLevels u x := by
  refine Fin.rev_injective ((hu hl).2 ((mem_cuts_face u).2 ⟨i, hi⟩) (Fin.rev (outerLevels u x))
    ((mem_levels_face u).2 ⟨x, (Fin.rev_rev _).symm⟩) ?_ (Fin.rev (outerLevels u y))
    ((mem_levels_face u).2 ⟨y, (Fin.rev_rev _).symm⟩))
  change 2 ≤ c + 1 + 1 - ((outerLevels u x : ℕ) + 1)
  omega

/-- With all inner levels the cut below the first turn is not kept. -/
theorem cuts_ne_one (hc : 1 ≤ c) (hcov : Covers (outerLevels u))
    (i : Fin ((d.2.unop 0).len + 1)) : outerCuts u i ≠ 1 := by
  intro hi
  obtain ⟨x, hx⟩ := hcov ⟨0, by omega⟩ (Nat.zero_le c)
  obtain ⟨y, hy⟩ := hcov ⟨c, by omega⟩ le_rfl
  have hxv : (outerLevels u x : ℕ) = 0 := congrArg Fin.val hx
  have hyv : (outerLevels u y : ℕ) = c := congrArg Fin.val hy
  rw [levels_eq_of_cut_one hu hl hi (x := x) (by omega) y] at hyv
  omega

/-- With the top and an inner level the cut at the first turn is not kept. -/
theorem cuts_ne_two (hcov : Covers (outerLevels u)) {x : Fin ((d.2.unop 1).len + 1)}
    (hx : outerLevels u x = Fin.last (c + 1)) (i : Fin ((d.2.unop 0).len + 1)) :
    outerCuts u i ≠ 2 := by
  intro hi
  obtain ⟨y, hy⟩ := hcov ⟨0, by omega⟩ (Nat.zero_le c)
  have := congrArg Fin.val ((levels_eq_of_cut_two hu hl hi hx y).symm.trans hy)
  simp only [Fin.val_last] at this
  omega

/-- The cuts kept by a map into the region are outer. -/
theorem isOuterAt_parentCuts : IsOuterAt (q := outerIndex c) (parentCuts p) u.2 :=
  isOuterAt_of_face_mem (outerRegion_le_validFaces p hu) hl

/-- The image of a map is part of the parent's pieces. -/
theorem outerImage_infix : outerImage p u <:+: pieces (outerLevels u) p.list :=
  pieces_parentCuts_infix p _ _ (isOuterAt_parentCuts p hu hl 0)
    (isOuterAt_parentCuts p hu hl (Fin.last _))

omit hu hl in
/-- A map between equal cuts has no components. -/
theorem outerImage_eq_nil (h : outerCuts u 0 = outerCuts u (Fin.last _)) : outerImage p u = [] :=
  pieces_parentCuts_self p _ _ h

omit hu hl in
/-- A map with given end cuts sees the pieces between them. -/
theorem outerImage_eq {a b : Fin 4} (hab : a ≤ b) (ha : outerCuts u 0 = a)
    (hb : outerCuts u (Fin.last _) = b) :
    outerImage p u = pieces (outerLevels u) ((parentCuts p).map (homOfLE hab)).1 := by
  subst ha hb
  rfl

omit hu hl in
/-- The lowest stages are below an outer one. -/
theorem mkStage_zero_lt : mkStage 0 0 0 < mkStage n (c + 1) (c + 1) := by
  rw [mkStage_lt_iff]
  omega

/-- **The old faces give earlier chains.** -/
theorem stage_lt_of_old (hc : 1 ≤ c) (hold : Local.face (d := d) u ∈ outerOld c)
    {x : List (Crossing (d.2.unop 1).len Unit)} (hx : x ∈ outerImage p u) :
    stage x < mkStage n (c + 1) (c + 1) := by
  by_cases hcov : Covers (outerLevels u)
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hcov
    obtain ⟨hjc, hmiss⟩ := Classical.not_imp.1 hj
    exact stage_lt_of_missing p _ hjc (not_exists.1 hmiss) ((outerImage_infix p hu hl).subset hx)
  have hlong : ¬ IsLong (Local.face (d := d) u) := fun h ↦
    ((mem_outerFaces.1 hold).2 h).ne ((upperLevels_eq_univ_iff u).2 hcov)
  have hne := cuts_ne_one hu hl hc hcov
  have hle := (outerCuts u).monotone (Fin.zero_le (Fin.last (d.2.unop 0).len))
  have hcases : outerCuts u 0 = outerCuts u (Fin.last _) ∨
      outerCuts u 0 = 2 ∧ outerCuts u (Fin.last _) = 3 := by
    have key : ∀ a b : Fin 4, a ≤ b → a ≠ 1 → b ≠ 1 → ¬ (a = 0 ∧ (b = 2 ∨ b = 3)) →
        a = b ∨ a = 2 ∧ b = 3 := by decide
    refine key _ _ hle (hne 0) (hne _) fun ⟨h₀, h₁⟩ ↦ hlong ⟨hl, ?_, ?_⟩
    · exact (mem_cuts_face u).2 ⟨0, h₀⟩
    · exact h₁.imp (fun h ↦ (mem_cuts_face u).2 ⟨_, h⟩) fun h ↦ (mem_cuts_face u).2 ⟨_, h⟩
  rcases hcases with h | ⟨h₀, h₁⟩
  · simp [outerImage_eq_nil p h] at hx
  rw [outerImage_eq p (by decide) h₀ h₁] at hx
  have hend : IsEnd (d.2.unop 1).len (slabMap (outerLevels u) (c + 1)) := by
    have := isOuterAt_parentCuts p hu hl 0
    change IsEnd _ (slabMap (outerLevels u) ((parentCuts p).obj (outerCuts u 0)).slab) at this
    rwa [h₀] at this
  rcases pieces_parentCuts_strand p (outerLevels u) hend with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hx
  · simp at hx
  · rw [List.mem_singleton.1 hx, DimensionOne.Lists.stage_eq_of_turns_eq_nil
      (word_spec (t := []) trivial).2.2]
    exact mkStage_zero_lt

omit hl in
/-- A face which is not old has the label, all inner levels, the first cut and no second one. -/
theorem covers_of_new (hn : Local.face (d := d) u ∉ outerOld c) :
    0 ∈ Local.labels u ∧ Covers (outerLevels u) ∧ outerCuts u 0 = 0 ∧
      ∃ i, outerCuts u i = 2 ∨ outerCuts u i = 3 := by
  have h : IsLong (Local.face (d := d) u) ∧
      ¬ upperLevels ((Local.face (d := d) u).1 1) < Finset.univ :=
    Classical.not_imp.1 fun h ↦ hn (mem_outerFaces.2 ⟨hu, h⟩)
  obtain ⟨hl, h0, h23⟩ := h.1
  refine ⟨hl, (upperLevels_eq_univ_iff u).1 (by_contra fun e ↦ h.2 ?_), ?_, ?_⟩
  · exact lt_of_le_of_ne (Finset.subset_univ _) e
  · obtain ⟨i, hi⟩ := (mem_cuts_face u).1 h0
    exact le_antisymm (((outerCuts u).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
  · rcases h23 with h | h <;> obtain ⟨i, hi⟩ := (mem_cuts_face u).1 h
    exacts [⟨i, Or.inl hi⟩, ⟨i, Or.inr hi⟩]

end Region

/-- The pieces of the parent up to a cut. -/
def prefixPieces (θ : Fin (k + 1) →o Fin (c + 1 + 1)) (a : Fin 4) : List (List (Crossing k Unit)) :=
  pieces θ ((parentCuts p).map (homOfLE (Fin.zero_le a))).1

/-- There are no pieces up to the first cut. -/
theorem prefixPieces_zero (θ : Fin (k + 1) →o Fin (c + 1 + 1)) : prefixPieces p θ 0 = [] :=
  pieces_parentCuts_self p θ _ rfl

/-- Up to the last cut there are all pieces. -/
theorem prefixPieces_three (θ : Fin (k + 1) →o Fin (c + 1 + 1)) :
    prefixPieces p θ 3 = pieces θ p.list :=
  congrArg (pieces θ) (val_parentCuts p)

/-- When only the top level is missed the child's piece is all up to the cut at the first turn. -/
theorem prefixPieces_two {θ : Fin (k + 1) →o Fin (c + 1 + 1)}
    (htop : ∀ x, θ x ≠ Fin.last (c + 1)) {x : List (Crossing k Unit)}
    (h : pieces θ p.list = [word k true [], x]) : prefixPieces p θ 2 = [x] := by
  have hend : IsEnd k (slabMap θ (c + 1)) := Or.inr (slabMap_of_missing_top htop)
  have e := pieces_map_trans (parentCuts p) θ (Fin.zero_le (2 : Fin 4))
    (show (2 : Fin 4) ≤ 3 by decide) hend
  rw [show pieces θ ((parentCuts p).map (homOfLE ((Fin.zero_le (2 : Fin 4)).trans
    (show (2 : Fin 4) ≤ 3 by decide)))).1 = [word k true [], x] from
    (prefixPieces_three p θ).trans h] at e
  rcases pieces_parentCuts_strand p θ hend with ⟨h0, -⟩ | ⟨-, e'⟩
  · exact absurd h0 (by rw [slabMap_of_missing_top htop]; omega)
  · rw [e'] at e
    exact (List.cons.inj e).2.symm

/-- **Cuts are counted by components**: with all inner levels, the cuts a new image can keep
have different numbers of pieces up to them. -/
theorem eq_of_length_prefixPieces {θ : Fin (k + 1) →o Fin (c + 1 + 1)} (hcov : Covers θ)
    {a b : Fin 4} (ha₁ : a ≠ 1) (hb₁ : b ≠ 1)
    (ha₂ : ∀ x, θ x = Fin.last (c + 1) → a ≠ 2) (hb₂ : ∀ x, θ x = Fin.last (c + 1) → b ≠ 2)
    (h : (prefixPieces p θ a).length = (prefixPieces p θ b).length) : a = b := by
  by_cases htop : ∃ x, θ x = Fin.last (c + 1)
  · obtain ⟨x, hx⟩ := htop
    obtain ⟨e, he, -⟩ := pieces_list_top p θ fun j ↦
      (Nat.lt_or_ge c j).elim (fun hj ↦ ⟨x, hx.trans (Fin.ext (by rw [Fin.val_last]; omega))⟩)
        (hcov j)
    have key : ∀ a : Fin 4, a ≠ 1 → a ≠ 2 → a = 0 ∨ a = 3 := by decide
    rcases key a ha₁ (ha₂ x hx) with rfl | rfl <;> rcases key b hb₁ (hb₂ x hx) with rfl | rfl <;>
      first
        | rfl
        | (rw [prefixPieces_zero, prefixPieces_three, he] at h; simp at h)
  · obtain ⟨e, he, -⟩ := pieces_list_bottom p θ hcov (not_exists.1 htop)
    have key : ∀ a : Fin 4, a ≠ 1 → a = 0 ∨ a = 2 ∨ a = 3 := by decide
    rcases key a ha₁ with rfl | rfl | rfl <;> rcases key b hb₁ with rfl | rfl | rfl <;>
      simp [prefixPieces_zero, prefixPieces_three, prefixPieces_two p (not_exists.1 htop) he,
        he] at h ⊢

/-- **The new images**: the parent over all levels, or the child, alone or after a strand, over
all levels but the top one. -/
theorem outerImage_cases (hc : 1 ≤ c) (hu : Local.face (d := d) u ∈ outerRegion c)
    (hn : Local.face (d := d) u ∉ outerOld c) :
    ∃ x, stage x = mkStage n (c + 1) (c + 1) ∧
      ((startsUp x = true ∧ core x = (true, p.1) ∧ turns x = p.1.map (slabMap (outerLevels u)) ∧
          outerImage p u = [x]) ∨
        (startsUp x = false ∧ core x = p.child ∧
          turns x = p.1.tail.map (slabMap (outerLevels u)) ∧
          slabMap (outerLevels u) (c + 1) = (d.2.unop 1).len + 1 ∧
          (outerImage p u = [x] ∨ outerImage p u = [word (d.2.unop 1).len true [], x]))) := by
  obtain ⟨hl, hcov, h0, i, hi⟩ := covers_of_new hu hn
  have hne := cuts_ne_one hu hl hc hcov (Fin.last _)
  have hge : (2 : Fin 4) ≤ outerCuts u (Fin.last _) := by
    refine le_trans ?_ ((outerCuts u).monotone (Fin.le_last i))
    rcases hi with e | e
    · exact e.ge
    · rw [e]
      decide
  have hat : outerImage p u = prefixPieces p (outerLevels u) (outerCuts u (Fin.last _)) :=
    outerImage_eq p (Fin.zero_le _) h0 rfl
  by_cases htop : ∃ x, outerLevels u x = Fin.last (c + 1)
  · obtain ⟨x, hx⟩ := htop
    have hlast : outerCuts u (Fin.last _) = 3 := by
      have key : ∀ a : Fin 4, 2 ≤ a → a ≠ 2 → a = 3 := by decide
      exact key _ hge (cuts_ne_two hu hl hcov hx _)
    obtain ⟨e, he, hup, ht, hcore, hs⟩ := pieces_list_top p (outerLevels u) fun j ↦
      (Nat.lt_or_ge c j).elim (fun hj ↦ ⟨x, hx.trans (Fin.ext (by rw [Fin.val_last]; omega))⟩)
        (hcov j)
    exact ⟨e, hs, Or.inl ⟨hup, hcore, ht, by rw [hat, hlast, prefixPieces_three, he]⟩⟩
  · obtain ⟨e, he, hup, ht, hcore, hs⟩ :=
      pieces_list_bottom p (outerLevels u) hcov (not_exists.1 htop)
    refine ⟨e, hs, Or.inr ⟨hup, hcore, ht, slabMap_of_missing_top (not_exists.1 htop), ?_⟩⟩
    have key : ∀ a : Fin 4, 2 ≤ a → a = 2 ∨ a = 3 := by decide
    rcases key _ hge with h | h <;> rw [hat, h]
    · exact Or.inl (prefixPieces_two p (not_exists.1 htop) he)
    · exact Or.inr ((prefixPieces_three p _).trans he)

/-- **The images on the first grade are straight walks and caps.** -/
theorem stage_mem_capStages_of_apex (hu : Local.face (d := d) u ∈ Walls.outerFaces c
      (LowerSet.Iic {0})) (hl : 0 ∈ Local.labels u)
    {x : List (Crossing (d.2.unop 1).len Unit)} (hx : x ∈ outerImage p u) :
    stage x ∈ capStages := by
  obtain ⟨hreg, hgrade⟩ := mem_outerFaces.1 hu
  have hapex : (∀ y, c ≤ (outerLevels u y : ℕ)) → stage x ∈ capStages := fun h ↦
    pieces_list_apex p (outerLevels u) h ((outerImage_infix p hreg hl).subset hx)
  have hone : ∀ i, outerCuts u i = 1 → stage x ∈ capStages := fun i hi ↦ by
    by_cases h : ∃ y, (outerLevels u y : ℕ) < c
    · obtain ⟨y, hy⟩ := h
      have hconst : ∀ a b, outerLevels u a = outerLevels u b := fun a b ↦
        (levels_eq_of_cut_one hreg hl hi hy a).trans (levels_eq_of_cut_one hreg hl hi hy b).symm
      rw [LowerSet.mem_Iic_iff, DimensionOne.Lists.stage_eq_of_turns_eq_nil
        (turns_eq_nil_of_const hconst p.list_spec.1 ((outerImage_infix p hreg hl).subset hx))]
      exact DimensionOne.Lists.mkStage_zero_le _
    · exact hapex fun y ↦ not_lt.1 fun h' ↦ h ⟨y, h'⟩
  by_cases hlong : IsLong (Local.face (d := d) u)
  · refine hapex fun y ↦ not_lt.1 fun hy ↦ ?_
    have hmem : (⟨c - (outerLevels u y : ℕ), by omega⟩ : Fin (c + 1)) ∈
        upperLevels ((Local.face (d := d) u).1 1) := by
      refine mem_upperLevels.2 ((mem_levels_face u).2 ⟨y, Fin.ext ?_⟩)
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    have := congrArg Fin.val (Finset.mem_singleton.1 (hgrade hlong hmem))
    simp only [Fin.val_zero] at this
    omega
  have hle := (outerCuts u).monotone (Fin.zero_le (Fin.last (d.2.unop 0).len))
  have key : ∀ a b : Fin 4, a ≤ b → a = b ∨ a = 1 ∨ b = 1 ∨ (a = 2 ∧ b = 3) ∨
      (a = 0 ∧ (b = 2 ∨ b = 3)) := by decide
  rcases key _ _ hle with h | h | h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · simp [outerImage_eq_nil p h] at hx
  · exact hone 0 h
  · exact hone _ h
  · rw [outerImage_eq p (by decide) h₀ h₁] at hx
    have hend : IsEnd (d.2.unop 1).len (slabMap (outerLevels u) (c + 1)) := by
      have := isOuterAt_parentCuts p hreg hl 0
      change IsEnd _ (slabMap (outerLevels u) ((parentCuts p).obj (outerCuts u 0)).slab) at this
      rwa [h₀] at this
    rcases pieces_parentCuts_strand p (outerLevels u) hend with ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [e] at hx
    · simp at hx
    · exact List.mem_singleton.1 hx ▸ stage_word_mem_capStages (Or.inl rfl)
  · exact absurd ⟨hl, (mem_cuts_face u).2 ⟨0, h₀⟩,
      h₁.imp (fun h ↦ (mem_cuts_face u).2 ⟨_, h⟩) fun h ↦ (mem_cuts_face u).2 ⟨_, h⟩⟩ hlong

end CobordismProgram.Chains
