import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Pad
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketLevels
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes

/-!
# Every word of slabs is drawn

Moves of brackets lead from every bracketing of a word of signs to every other one, and a slab is
the picture of a level between suitable bracketings. So every word of slabs between the signs of
two bracketed words is the word of a diagram.

## Main results

* `FiniteTypeFoundations.exists_moves`: moves lead between any two bracketings of one word.
* `FiniteTypeFoundations.exists_slabWord_eq`: every word of slabs is drawn.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)

/-- The level is a move of brackets. -/
def IsMove (l : Level) : Prop :=
  ∃ (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit) (hi : i < t.length),
    l.shape = .move rev t i A B C (hi := hi)

theorem IsMove.levelSlab_eq {l : Level} (h : IsMove l) : levelSlab l = none := by
  obtain ⟨rev, t, i, A, B, C, hi, e⟩ := h
  rw [levelSlab, e]

/-- A level that is no move draws a slab. -/
theorem exists_levelSlab_eq_some {l : Level} (h : ¬ IsMove l) : ∃ s, levelSlab l = some s := by
  obtain ⟨sh, t, b, ht, hb, ho⟩ := l
  cases sh with
  | crossing p u i => exact ⟨_, rfl⟩
  | cap u i => exact ⟨_, rfl⟩
  | cup u i => exact ⟨_, rfl⟩
  | move rev u i A B C => exact absurd ⟨rev, u, i, A, B, C, _, rfl⟩ h

/-- The levels join the word `t` above to the word `b` below. -/
def IsChainOf (ls : List Level) (t b : NonAssocWord Bool) : Prop :=
  ls.map Level.top ++ [b] = t :: ls.map Level.bottom

theorem isChainOf_nil {t b : NonAssocWord Bool} : IsChainOf [] t b ↔ b = t := by
  simp [IsChainOf]

theorem isChainOf_cons {l : Level} {ls : List Level} {t b : NonAssocWord Bool} :
    IsChainOf (l :: ls) t b ↔ l.top = t ∧ IsChainOf ls l.bottom b := by
  simp [IsChainOf]

theorem isChainOf_append {ls ls' : List Level} {t b : NonAssocWord Bool} :
    IsChainOf (ls ++ ls') t b ↔ ∃ m, IsChainOf ls t m ∧ IsChainOf ls' m b := by
  induction ls generalizing t with
  | nil => simp [isChainOf_nil]
  | cons l ls ih => simp [isChainOf_cons, ih, and_assoc]

/-- A chain of moves leads from the word `t` to the word `b`. -/
def MovesTo (t b : NonAssocWord Bool) : Prop :=
  ∃ ls, IsChainOf ls t b ∧ ∀ l ∈ ls, IsMove l

theorem MovesTo.refl (t : NonAssocWord Bool) : MovesTo t t := ⟨[], isChainOf_nil.2 rfl, by simp⟩

theorem MovesTo.trans {t m b : NonAssocWord Bool} (h : MovesTo t m) (h' : MovesTo m b) :
    MovesTo t b := by
  obtain ⟨ls, hls, hm⟩ := h
  obtain ⟨ls', hls', hm'⟩ := h'
  refine ⟨ls ++ ls', isChainOf_append.2 ⟨m, hls, hls'⟩, fun l hl => ?_⟩
  rcases List.mem_append.1 hl with hl | hl
  exacts [hm l hl, hm' l hl]

/-- A chain mapped by a map of levels that maps words. -/
theorem MovesTo.map {F : Level → Level} {f : NonAssocWord Bool → NonAssocWord Bool}
    (hF : ∀ l, (F l).top = f l.top ∧ (F l).bottom = f l.bottom)
    (hM : ∀ l, IsMove l → IsMove (F l)) {t b : NonAssocWord Bool} (h : MovesTo t b) :
    MovesTo (f t) (f b) := by
  obtain ⟨ls, hls, hm⟩ := h
  refine ⟨ls.map F, ?_, fun l hl => ?_⟩
  · clear hm
    induction ls generalizing t with
    | nil => exact isChainOf_nil.2 (congrArg f (isChainOf_nil.1 hls))
    | cons l ls ih =>
      obtain ⟨rfl, h'⟩ := isChainOf_cons.1 hls
      exact isChainOf_cons.2 ⟨(hF l).1, (hF l).2 ▸ ih h'⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hM l' (hm l' hl')

theorem MovesTo.mul_left {t b : NonAssocWord Bool} (w : NonAssocWord Bool) (h : MovesTo t b) :
    MovesTo (w * t) (w * b) := by
  refine h.map (F := Level.onLeft w) (fun l => ⟨(l.onLeft_spec w).1, (l.onLeft_spec w).2.1⟩) ?_
  rintro l ⟨rev, u, i, A, B, C, hi, e⟩
  have := (l.onLeft_spec w).2.2
  rw [e] at this
  unfold IsMove
  generalize (l.onLeft w).shape = s at this ⊢
  cases this with
  | move _ _ _ _ ht => exact ⟨_, _, _, _, _, _, _, rfl⟩

theorem MovesTo.mul_right {t b : NonAssocWord Bool} (w : NonAssocWord Bool) (h : MovesTo t b) :
    MovesTo (t * w) (b * w) := by
  refine h.map (F := Level.onRight w) (f := (· * w))
    (fun l => ⟨(l.onRight_spec w).1, (l.onRight_spec w).2.1⟩) ?_
  rintro l ⟨rev, u, i, A, B, C, hi, e⟩
  have := (l.onRight_spec w).2.2
  rw [e] at this
  unfold IsMove
  generalize (l.onRight w).shape = s at this ⊢
  cases this with
  | move _ _ _ _ ht => exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- One move at the outermost brackets, in either direction. -/
theorem movesTo_assoc (u v w : FreeMagma Bool) (rev : Bool) :
    MovesTo (if rev then ((u * v * w : FreeMagma Bool) : NonAssocWord Bool)
        else ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool))
      (if rev then ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool)
        else ((u * v * w : FreeMagma Bool) : NonAssocWord Bool)) := by
  let M : FreeMagma Bool → FreeMagma Unit := FreeMagma.map fun _ => ()
  let l : Level :=
    { shape := .move rev (.of ()) 0 (M u) (M v) (M w) (hi := Nat.one_pos)
      top := if rev then ((u * v * w : FreeMagma Bool) : NonAssocWord Bool)
        else ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool)
      bottom := if rev then ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool)
        else ((u * v * w : FreeMagma Bool) : NonAssocWord Bool)
      unsigned_top := by cases rev <;> rfl
      unsigned_bottom := by cases rev <;> rfl
      oriented := by
        have e : Level.signList ((u * v * w : FreeMagma Bool) : NonAssocWord Bool) =
            Level.signList ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool) := by
          simp only [WithOne.coe_mul, Level.signList_mul, List.append_assoc]
        have hw : (Level.Shape.move rev (.of ()) 0 (M u) (M v) (M w) (hi := Nat.one_pos)).width =
            (Level.signList ((u * (v * w) : FreeMagma Bool) : NonAssocWord Bool)).length := by
          rw [← Level.length_map_eq, Level.Shape.width]
          cases rev
          · rfl
          · exact add_assoc _ _ _
        show Diagram.Sliced.orientedRow (List.replicate (Level.Shape.move rev (.of ()) 0 (M u) (M v)
          (M w) (hi := Nat.one_pos)).width .id) _ _ = true
        rw [hw]
        cases rev <;> simp only [if_true, Bool.false_eq_true, if_false, e] <;>
          exact orientedRow_replicate _ }
  exact ⟨[l], isChainOf_cons.2 ⟨rfl, isChainOf_nil.2 rfl⟩, by
    rintro _ hl
    rw [List.mem_singleton] at hl
    exact hl ▸ ⟨rev, _, _, _, _, _, _, rfl⟩⟩

/-- Every bracketing is joined by moves to the left-normed one of its word. -/
theorem movesTo_standard (u : FreeMagma Bool) :
    ∀ {w : List Bool}, Level.signList (u : NonAssocWord Bool) = w →
      MovesTo (u : NonAssocWord Bool) (NonAssocWord.standard (FreeMonoid.ofList w)) ∧
        MovesTo (NonAssocWord.standard (FreeMonoid.ofList w)) (u : NonAssocWord Bool) := by
  have key : ∀ (b : FreeMagma Bool) (p : NonAssocWord Bool),
      let s := (Level.signList (b : NonAssocWord Bool)).foldl (fun w x => w * NonAssocWord.of x) p
      MovesTo (p * b) s ∧ MovesTo s (p * b) := by
    intro b
    induction b using FreeMagma.recOnMul with
    | ih1 x => exact fun p => ⟨MovesTo.refl _, MovesTo.refl _⟩
    | ih2 b c ihb ihc =>
      intro p s
      have hs : s = (Level.signList (c : NonAssocWord Bool)).foldl
          (fun w x => w * NonAssocWord.of x)
          ((Level.signList (b : NonAssocWord Bool)).foldl (fun w x => w * NonAssocWord.of x) p) :=
        by
        simp only [s, WithOne.coe_mul, Level.signList_mul, List.foldl_append]
      rw [hs]
      obtain ⟨hb, hb'⟩ := ihb p
      obtain ⟨hc, hc'⟩ := ihc ((Level.signList (b : NonAssocWord Bool)).foldl
        (fun w x => w * NonAssocWord.of x) p)
      have hassoc : MovesTo (p * ((b * c : FreeMagma Bool) : NonAssocWord Bool))
          (p * (b : NonAssocWord Bool) * (c : NonAssocWord Bool)) ∧
          MovesTo (p * (b : NonAssocWord Bool) * (c : NonAssocWord Bool))
            (p * ((b * c : FreeMagma Bool) : NonAssocWord Bool)) := by
        refine WithOne.cases_on p ?_ fun a => ⟨movesTo_assoc a b c false, movesTo_assoc a b c true⟩
        rw [WithOne.coe_mul, one_mul, one_mul]
        exact ⟨MovesTo.refl _, MovesTo.refl _⟩
      exact ⟨(hassoc.1.trans (hb.mul_right _)).trans hc,
        hc'.trans ((hb'.mul_right _).trans hassoc.2)⟩
  rintro w rfl
  have h := key u 1
  rw [one_mul] at h
  exact h

/-- **Moves lead between any two bracketings of one word of signs.** -/
theorem exists_moves {t b : NonAssocWord Bool} (h : Level.signList t = Level.signList b) :
    ∃ ls, IsChainOf ls t b ∧ ∀ l ∈ ls, IsMove l := by
  revert h
  refine WithOne.cases_on t (fun h => ?_) fun u => WithOne.cases_on b (fun h => ?_) fun v h => ?_
  · obtain rfl := NonAssocWord.eq_one_of_toList_toFreeMonoid_eq_nil (w := b) h.symm
    exact MovesTo.refl _
  · rw [show ((u : FreeMagma Bool) : NonAssocWord Bool) = 1 from
      NonAssocWord.eq_one_of_toList_toFreeMonoid_eq_nil h]
    exact MovesTo.refl _
  · exact (movesTo_standard u rfl).1.trans (movesTo_standard v h.symm).2

/-- Every slab is the picture of a level between some bracketings. -/
theorem exists_level_levelSlab_eq (s : Slab RibbonCat.sig) :
    ∃ l : Level, levelSlab l = some s ∧
      boundarySigns l.top = s.tgt ∧ boundarySigns l.bottom = s.src := by
  obtain ⟨hla, hlb, -, -, ho, -⟩ := draws₁_nodeLevel s
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  obtain ⟨ht, ht'⟩ := hf (nodeLevel s).above (s.tgt.map not) (by rw [List.length_map, hla])
  obtain ⟨hb, hb'⟩ := hf (nodeLevel s).below (s.src.map not) (by rw [List.length_map, hlb])
  generalize f (nodeLevel s).above (s.tgt.map not) = T at ht ht'
  generalize f (nodeLevel s).below (s.src.map not) = B at hb hb'
  refine ⟨⟨nodeLevel s, T, B, ht, hb, by rw [ht', hb']; exact ho⟩, ?_, ?_, ?_⟩
  · obtain ⟨L, g, R⟩ := s
    rcases g with ⟨p, u, v⟩ | x | x <;>
      simp only [levelSlab, nodeLevel, ht', hb', List.map_map, Bool.not_not, Function.comp_def,
        List.map_id'] <;>
      simp [Slab.tgt, Slab.src, Gen.dom, Gen.cod, List.getD_eq_getElem?_getD,
        List.drop_append]
  · simp [boundarySigns, ht', Function.comp_def]
  · simp [boundarySigns, hb', Function.comp_def]

theorem flatten_slabs_append (ls ls' : List Level) :
    ((ls ++ ls').map fun l => (levelSlab l).toList).reverse.flatten =
      (ls'.map fun l => (levelSlab l).toList).reverse.flatten ++
        (ls.map fun l => (levelSlab l).toList).reverse.flatten := by
  rw [List.map_append, List.reverse_append, List.flatten_append]

theorem flatten_slabs_moves {ls : List Level} (h : ∀ l ∈ ls, IsMove l) :
    (ls.map fun l => (levelSlab l).toList).reverse.flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro w hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hw)
  rw [(h l hl).levelSlab_eq]
  rfl

/-- Levels that draw a word of slabs between two bracketed words. -/
theorem exists_levels_slabs : ∀ {W : List (Slab RibbonCat.sig)} {t b : NonAssocWord Bool},
    IsPath (boundarySigns b) W (boundarySigns t) →
      ∃ ls, IsChainOf ls t b ∧ (ls.map fun l => (levelSlab l).toList).reverse.flatten = W
  | [], t, b, h => by
    have h' : Level.signList t = Level.signList b :=
      (List.map_injective_iff.2 fun _ _ => Bool.not_inj) 
        (show boundarySigns t = boundarySigns b from h.symm)
    obtain ⟨ls, hls, hm⟩ := exists_moves h'
    exact ⟨ls, hls, flatten_slabs_moves hm⟩
  | s :: W, t, b, h => by
    obtain ⟨hs, hW⟩ := h
    obtain ⟨l, hl, hlt, hlb⟩ := exists_level_levelSlab_eq s
    obtain ⟨ls, hls, hls'⟩ := exists_levels_slabs (t := t) (b := l.top) (W := W) (hlt.symm ▸ hW)
    obtain ⟨ms, hms, hm⟩ := exists_moves (t := l.bottom) (b := b)
      ((List.map_injective_iff.2 fun _ _ => Bool.not_inj) (hlb.trans hs.symm))
    refine ⟨ls ++ l :: ms, isChainOf_append.2 ⟨l.top, hls, isChainOf_cons.2 ⟨rfl, hms⟩⟩, ?_⟩
    rw [flatten_slabs_append, hls', ← List.singleton_append (l := ms), flatten_slabs_append,
      flatten_slabs_moves hm]
    simp [hl]

open QTangleDecomposition in
/-- **Every word of slabs is drawn.** -/
theorem exists_slabWord_eq {t b : NonAssocWord Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath (boundarySigns b) W (boundarySigns t)) :
    ∃ (n : ℕ) (D : QTangleDecomposition (Fin n)), D.slabWord = W ∧ D.top = t ∧ D.bottom = b := by
  obtain ⟨ls, hls, hW⟩ := exists_levels_slabs h
  obtain ⟨n, D, hD, ht, hb⟩ := exists_of_levels t b ls hls
  exact ⟨n, D, by rw [slabWord, hD, hW], ht, hb⟩

end FiniteTypeFoundations

end
