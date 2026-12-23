/-
Tests of diagrams with folds: the fold of a concatenation, rotations, examples and non-examples.
-/
import Canon.DefectTQFT.Gray.DualDiagram
import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnOver
import Canon.Lemmas.DefectTQFT.Gray.NoSurfaces
import Mathlib.Combinatorics.Quiver.Symmetric

/-!
# Tests of diagrams with folds
-/

namespace DefectTQFT.DualDiagramSanity

open CategoryTheory

universe u

variable {D : DefectData₃.{u}} {a b c d : D.D3}

/-- The number of steps of a sequence. -/
def size {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b}, StepSequence G f g → ℕ
  | _, .nil => 0
  | _, .cons X _ => size X + 1

theorem size_comp {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h), size (X.comp Y) = size X + size Y
  | _, .nil => rfl
  | _, .cons Y _ => by simp [StepSequence.comp, size, size_comp X Y, add_assoc]

theorem size_copy {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    size (X.copy hf hg) = size X := by
  subst hf; subst hg; rfl

/-- A fold has one bend for each surface. -/
theorem size_coev (f : SurfaceWord D a b) :
    size (FoldedSequence.coev f) = f.letters.length := by
  obtain ⟨l, h⟩ := f
  change size (FoldedSequence.coevList l h) = l.length
  induction l generalizing a with
  | nil => cases h; rfl
  | cons x l ih =>
      rw [FoldedSequence.coevList, size_comp, size_copy, ih]
      simp [size, StepSequence.single]

theorem size_whiskerLeft {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g), size (X.whiskerLeft e) = size X
  | _, .nil => rfl
  | _, .cons X _ => by simp [StepSequence.whiskerLeft, size, size_whiskerLeft e X]

theorem size_whiskerRight {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f : SurfaceWord D b c} (e : SurfaceWord D c d) :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g), size (X.whiskerRight e) = size X
  | _, .nil => rfl
  | _, .cons X _ => by simp [StepSequence.whiskerRight, size, size_whiskerRight e X]

theorem size_dagger {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g), size (FoldedSequence.dagger X) = size X
  | _, .nil => rfl
  | _, .cons X s => by
      rw [FoldedSequence.dagger, size_comp, size_dagger X]
      simp [size, StepSequence.single, add_comm]

/-- The Z has two bends for each surface, so it is not the straight word: zigzags of bends do not
cancel in the diagrams, the triangulator is needed. -/
theorem size_zorro (f : SurfaceWord D a b) :
    size (FoldedSequence.zorro f) = 2 * f.letters.length :=
  (size_comp _ _).trans <| (congrArg₂ (· + ·)
    ((size_whiskerLeft f _).trans (size_coev f))
    ((size_copy _ _ _).trans <| (size_whiskerRight f _).trans <| (size_copy _ _ _).trans <|
      (size_dagger _).trans <| (size_coev f.reverse).trans (by simp [SurfaceWord.reverse]))).trans
    (two_mul _).symm

/-- An evaluation has one bend for each surface. -/
theorem size_ev (f : SurfaceWord D a b) : size (FoldedSequence.ev f) = f.letters.length :=
  (size_copy _ _ _).trans <| (size_dagger _).trans <|
    (size_coev f.reverse).trans (by simp [SurfaceWord.reverse])

theorem zorro_ne_straight (f : SurfaceWord D a b) (h : f.letters ≠ []) :
    FoldedSequence.zorro f ≠ FoldedSequence.straight f := fun e => by
  have h' : 2 * f.letters.length = 0 :=
    (size_zorro f).symm.trans ((congrArg size e).trans (size_copy _ _ _))
  simp [h] at h' 

/-- The fold of the empty word is the identity, and so is its Z. -/
theorem coev_id (a : D.D3) :
    FoldedSequence.coev (SurfaceWord.id a) = StepSequence.nil := rfl

theorem zorro_id (a : D.D3) :
    FoldedSequence.zorro (SurfaceWord.id a) = FoldedSequence.straight (SurfaceWord.id a) := rfl

theorem copy_nil_eq {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g : SurfaceWord D a b} (X : StepSequence G f g) : X.copy rfl rfl = X := rfl

/-- Steps with the same blocks, surroundings and generator agree. -/
theorem step_heq {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (hf : f = f') (hg : g = g') {start finish : D.D3}
    {l l' : SurfaceWord D a start} {r r' : SurfaceWord D finish b}
    {src tgt : SurfaceWord D start finish} (gen : G src tgt) (hl : l = l') (hr : r = r')
    (h₁ : f = l.comp (src.comp r)) (h₂ : g = l.comp (tgt.comp r))
    (h₃ : f' = l'.comp (src.comp r')) (h₄ : g' = l'.comp (tgt.comp r')) :
    HEq (Step.mk (G := G) start finish l src tgt r gen h₁ h₂)
      (Step.mk (G := G) start finish l' src tgt r' gen h₃ h₄) := by
  subst hf; subst hg; subst hl; subst hr; rfl

theorem cons_heq {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g h f' g' h' : SurfaceWord D a b} {X : StepSequence G f g} {X' : StepSequence G f' g'}
    {s : Step G g h} {s' : Step G g' h'} (hf : f = f') (hg : g = g') (hh : h = h')
    (hX : HEq X X') (hs : HEq s s') :
    HEq (StepSequence.cons X s) (StepSequence.cons X' s') := by
  subst hf; subst hg; subst hh; cases hX; cases hs; rfl

theorem copy_heq {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    HEq (X.copy hf hg) X := by
  subst hf; subst hg; rfl

theorem gens_comp {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h), (X.comp Y).gens = X.gens ++ Y.gens
  | _, .nil => (List.append_nil _).symm
  | _, .cons Y _ => by simp [StepSequence.comp, StepSequence.gens, gens_comp X Y]

theorem gens_copy {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    (X.copy hf hg).gens = X.gens := by
  subst hf; subst hg; rfl

theorem coevList_gens : ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)) (h : IsChainFrom D a l b),
    (FoldedSequence.coevList l h).gens.map (fun g => (g.2.1.letters, g.2.2.1.letters)) =
      l.reverse.map fun x => ([], [(x.1, -x.2), x])
  | _, _, [], h => by cases h; rfl
  | _, _, x :: l, h => by
      rw [FoldedSequence.coevList, gens_comp, gens_copy, List.map_append,
        coevList_gens l h.2, List.reverse_cons, List.map_append]
      rfl

/-- The fold of the two surfaces `x`, then `y`: the bend of `y` comes first and is the outer one,
the bend of `x` is born inside it, between the two pieces of `y`. -/
theorem coev_two (x : D.D2 × ℤˣ) (y : D.D2 × ℤˣ)
    (h : IsChainFrom D a [x, y] b) :
    (StepSequence.gens (FoldedSequence.coev ⟨[x, y], h⟩)).map
      (fun g => (g.2.1.letters, g.2.2.1.letters)) =
      [([], [(y.1, -y.2), y]), ([], [(x.1, -x.2), x])] :=
  coevList_gens [x, y] h

theorem comp_single_copy {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g h h' : SurfaceWord D a b} (X : StepSequence G f g) (s : Step G g h) (e : h = h') :
    HEq (X.comp ((StepSequence.single s).copy rfl e)) (X.cons s) := by
  subst e; rfl

theorem coevList_append : ∀ {a b c : D.D3} (l : List (D.D2 × ℤˣ)) (hl : IsChainFrom D a l b)
    (m : List (D.D2 × ℤˣ)) (hm : IsChainFrom D b m c),
    HEq (FoldedSequence.coevList (l ++ m) (hl.append hm))
      ((FoldedSequence.coevList m hm).comp
        (((FoldedSequence.coevList l hl).whiskerRight ⟨m, hm⟩).whiskerLeft
          (⟨m, hm⟩ : SurfaceWord D b c).reverse))
  | _, _, _, [], hl, m, hm => by cases hl; rfl
  | _, _, c, x :: l, hl, m, hm => by
      obtain ⟨hx, hl'⟩ := hl
      subst hx
      refine (comp_single_copy _ _ _).trans ?_
      refine cons_heq rfl ?_ ?_ (coevList_append l hl' m hm) (step_heq ?_ ?_ _ ?_ ?_ _ _ _ _) <;>
        first
          | exact SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.reverse,
              SurfaceWord.single, FoldedSequence.birth, Step.whiskerRight])

/-- The fold of a concatenation: the fold of the last word, inside which the fold of the first is
born, between the reversed and the straight copy of the last. -/
theorem coev_comp (f : SurfaceWord D a b) (g : SurfaceWord D b c) :
    HEq (FoldedSequence.coev (f.comp g))
      ((FoldedSequence.coev g).comp
        (((FoldedSequence.coev f).whiskerRight g).whiskerLeft g.reverse)) :=
  coevList_append f.letters f.isChain g.letters g.isChain

/-- In the fold of `x`, then `y`, the second bend has the reversed `y` on one side and `y` on the
other. -/
theorem coev_two_sides (x : D.D2 × ℤˣ) (y : D.D2 × ℤˣ) (h : IsChainFrom D a [x, y] b) :
    ((⟨[x, y], h⟩ : SurfaceWord D a b).reverse.comp ⟨[x, y], h⟩).letters =
      [(y.1, -y.2), (x.1, -x.2), x, y] := rfl

/-- The dagger of a line is the same vertex with the opposite orientation, from target to
source. -/
theorem dagger_line {src tgt : SurfaceWord D a b} (v : LineVertex src tgt)
    (w : LineVertex tgt src) :
    FoldedLabel.dagger (.inl (.inl v) : FoldedLabel src tgt) = .inl (.inr v) ∧
      FoldedLabel.dagger (.inl (.inr w) : FoldedLabel src tgt) = .inl (.inl w) :=
  ⟨rfl, rfl⟩

theorem whiskerLeft_comp {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    (e : SurfaceWord D a b) {f g : SurfaceWord D b c} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D b c} (Y : StepSequence G g h),
      (X.comp Y).whiskerLeft e = (X.whiskerLeft e).comp (Y.whiskerLeft e)
  | _, .nil => rfl
  | _, .cons Y t => congrArg (StepSequence.cons · (t.whiskerLeft e)) (whiskerLeft_comp e X Y)

/-- The dagger commutes with putting further surfaces before all surfaces: whiskering is strictly
pivotal. -/
theorem dagger_whiskerLeft (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : FoldedSequence f g),
      FoldedSequence.dagger (StepSequence.whiskerLeft e X) =
        StepSequence.whiskerLeft e (FoldedSequence.dagger X)
  | _, .nil => rfl
  | _, .cons X s => by
      rw [StepSequence.whiskerLeft, FoldedSequence.dagger, dagger_whiskerLeft e X,
        FoldedSequence.dagger, whiskerLeft_comp]
      rfl

/-- The dagger exchanges the order of two steps. -/
theorem dagger_pair {f g h : SurfaceWord D a b} (s : Step FoldedLabel f g)
    (t : Step FoldedLabel g h) :
    FoldedSequence.dagger ((StepSequence.single s).cons t) =
      (StepSequence.single t.dagger).cons s.dagger := rfl

/-- One bulk, one surface from it to itself, and a line on which that surface ends. -/
def endingSurface : DefectData₃.{0} where
  D3 := Unit
  D2 := Unit
  D1 := Unit
  source _ := ()
  target _ := ()
  fold _ := .inr ([((), 1)] : List (Unit × ℤˣ))
  fold_chain x c h := by
    obtain rfl := Sum.inr_injective h
    exact ⟨fun h' => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 h'),
      Cycle.chain_of_pairwise fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The surface of `endingSurface`, positively oriented. -/
def sheet : SurfaceWord endingSurface () () := ⟨[((), 1)], rfl, rfl⟩

/-- A bend is no boundary: a single surface cannot end in a bend. -/
theorem isEmpty_foldLabel_sheet :
    IsEmpty (FoldLabel sheet (SurfaceWord.id (D := endingSurface) ())) :=
  ⟨fun x => by rcases x.ends_eq with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [sheet] at h⟩

/-- A line that points down and on which the sheet begins. -/
def beginning : LineVertex (SurfaceWord.id (D := endingSurface) ()) sheet := ⟨(), rfl⟩

/-- No line that points down can have the sheet end on it: that line points up. -/
theorem isEmpty_ending : IsEmpty (LineVertex sheet (SurfaceWord.id (D := endingSurface) ())) := by
  refine ⟨fun v => ?_⟩
  have h : ([((), (1 : ℤˣ))] : Cycle (Unit × ℤˣ)) = [((), (-1 : ℤˣ))] := Sum.inr_injective v.fold_eq
  have := Cycle.mem_coe_iff.1 (h ▸ Cycle.mem_coe_iff.2 (List.mem_singleton_self ((), (1 : ℤˣ))))
  exact absurd (congrArg Prod.snd (List.mem_singleton.1 this)) (by decide : ¬((1 : ℤˣ) = -1))

/-- A 2-morphism with one line. -/
def endingSequence : FoldedSequence sheet (SurfaceWord.id (D := endingSurface) ()) :=
  StepSequence.single
    { start := (), finish := (), left := SurfaceWord.id _, src := sheet, tgt := SurfaceWord.id _
      right := SurfaceWord.id _, gen := .inl (.inr beginning), src_eq := rfl, tgt_eq := rfl }

theorem size_dagger_endingSequence :
    size (FoldedSequence.dagger endingSequence) = 1 := rfl

/-- A line is a 2-morphism: the sheet may end on its line. -/
theorem nonempty_sheet_end :
    Nonempty (FoldedSequence sheet (SurfaceWord.id (D := endingSurface) ())) :=
  ⟨endingSequence⟩

/-- The sheet with the opposite orientation, then the sheet. -/
def sheetPair : SurfaceWord endingSurface () () := ⟨[((), -1), ((), 1)], rfl, rfl, rfl⟩

/-- The sheet twice with the same orientation. -/
def sheetTwice : SurfaceWord endingSurface () () := ⟨[((), 1), ((), 1)], rfl, rfl, rfl⟩

/-- A bent sheet is born from nothing and dies into nothing as two pieces of opposite
orientations, never as two pieces of the same one. -/
theorem bend_of_sheet :
    Nonempty (FoldLabel (SurfaceWord.id (D := endingSurface) ()) sheetPair) ∧
      Nonempty (FoldLabel sheetPair (SurfaceWord.id (D := endingSurface) ())) ∧
      IsEmpty (FoldLabel (SurfaceWord.id (D := endingSurface) ()) sheetTwice) :=
  ⟨⟨⟨((), 1), .inl ⟨rfl, rfl⟩⟩⟩, ⟨⟨((), 1), .inr ⟨rfl, rfl⟩⟩⟩, ⟨fun x => by
    rcases x.ends_eq with ⟨-, h⟩ | ⟨h, -⟩
    · simp [sheetTwice] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₂] at h₁
      exact absurd (congrArg Prod.snd h₁) (by decide : ¬((1 : ℤˣ) = -1))
    · simp [sheetTwice] at h⟩⟩

/-- A bend makes two pieces of surface out of none or none out of two: it is no saddle, which would
lead from two pieces to two pieces. -/
theorem length_of_bend {src tgt : SurfaceWord D a b} (x : FoldLabel src tgt) :
    tgt.letters.length = src.letters.length + 2 ∨
      src.letters.length = tgt.letters.length + 2 := by
  rcases x.ends_eq with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']

/-- There is at most one bend between two words. -/
theorem bend_unique {src tgt : SurfaceWord D a b} (x y : FoldLabel src tgt) : x = y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  congr
  rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hy with ⟨k, k'⟩ | ⟨k, k'⟩ <;> simp_all

/-- The bends born in a bulk are the oriented surfaces with this bulk behind them. -/
theorem exists_equiv_births (b : D.D3) :
    ∃ e : (Σ w : SurfaceWord D b b, FoldLabel (SurfaceWord.id b) w) ≃
        {x : D.D2 × ℤˣ // DefectData₃.signedEnd D.target D.source x = b},
      ∀ p, (e p).1 = p.2.letter := by
  have key : ∀ {w : SurfaceWord D b b} (x : FoldLabel (SurfaceWord.id b) w),
      w.letters = [(x.letter.1, -x.letter.2), x.letter] := fun x =>
    x.ends_eq.elim And.right fun h => absurd h.2.symm (List.cons_ne_nil _ _)
  refine ⟨⟨fun p => ⟨p.2.letter, ?_⟩, fun x => ⟨⟨[(x.1.1, -x.1.2), x.1],
    (signedEnd_neg _ _ _ _).trans x.2, (signedEnd_neg _ _ _ _).symm, x.2⟩, x.1, .inl ⟨rfl, rfl⟩⟩,
    fun p => ?_, fun x => rfl⟩, fun p => rfl⟩
  · have h := p.1.isChain
    rw [key] at h
    exact (signedEnd_neg _ _ _ _).symm.trans h.1
  · have : Subsingleton (FoldLabel (SurfaceWord.id b) p.1) := ⟨bend_unique⟩
    refine Sigma.ext (SurfaceWord.ext' (key p.2).symm) (Subsingleton.helim ?_ _ _).symm
    exact congrArg _ (SurfaceWord.ext' (key p.2))

/-- The fold of the sheet is one bend. -/
theorem coev_sheet :
    (StepSequence.gens (FoldedSequence.coev sheet)).map
      (fun g => (g.2.1.letters, g.2.2.1.letters)) = [([], [((), -1), ((), 1)])] :=
  (coevList_gens sheet.letters sheet.isChain).trans rfl

/-- The two ways to bend a loop surface are different bends. -/
theorem bends_distinct (x : D.D2) (u v : ℤˣ) (huv : u ≠ v) {src tgt : SurfaceWord D a b}
    (p q : FoldLabel src tgt) (hp : p.letter = (x, u)) (hq : q.letter = (x, v)) : p ≠ q :=
  fun h => by
  rw [h, hq] at hp
  exact huv (Prod.mk.inj hp).2.symm

/-- Turning a step upside down exchanges its blocks and keeps the surfaces on either side. -/
theorem step_dagger_sides {f g : SurfaceWord D a b} (s : Step FoldedLabel f g) :
    s.dagger.left = s.left ∧ s.dagger.right = s.right ∧ s.dagger.src = s.tgt ∧
      s.dagger.tgt = s.src :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- One bulk and two surfaces from it to itself. -/
def twoSheets : DefectData₃.{0} where
  D3 := Unit
  D2 := Bool
  D1 := Empty
  source _ := ()
  target _ := ()
  fold x := x.elim
  fold_chain x := x.elim

/-- The first surface with the opposite orientation, then the second. -/
def mixedPair : SurfaceWord twoSheets () () := ⟨[(false, -1), (true, 1)], rfl, rfl, rfl⟩

/-- The first surface with the opposite orientation, then the same surface. -/
def samePair : SurfaceWord twoSheets () () := ⟨[(false, -1), (false, 1)], rfl, rfl, rfl⟩

/-- A bend joins two pieces of one surface: two different surfaces of opposite orientations are
neither born nor die in a bend. -/
theorem bend_one_surface :
    IsEmpty (FoldLabel (SurfaceWord.id (D := twoSheets) ()) mixedPair) ∧
      IsEmpty (FoldLabel mixedPair (SurfaceWord.id (D := twoSheets) ())) ∧
      Nonempty (FoldLabel (SurfaceWord.id (D := twoSheets) ()) samePair) := by
  refine ⟨⟨fun x => ?_⟩, ⟨fun x => ?_⟩, ⟨⟨(false, 1), .inl ⟨rfl, rfl⟩⟩⟩⟩ <;>
    rcases x.ends_eq with ⟨h₀, h⟩ | ⟨h₀, h⟩
  all_goals first
    | simp [mixedPair] at h₀
    | simp [mixedPair] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₂] at h₁
      exact Bool.noConfusion (congrArg Prod.fst h₁)

/-- One bulk, one surface from it to itself, and a line in the middle of that surface. -/
def seamData : DefectData₃.{0} where
  D3 := Unit
  D2 := Unit
  D1 := Unit
  source _ := ()
  target _ := ()
  fold _ := .inr ([((), 1), ((), -1)] : List (Unit × ℤˣ))
  fold_chain x c h := by
    obtain rfl := Sum.inr_injective h
    exact ⟨fun h' => List.cons_ne_nil _ _ ((Cycle.coe_eq_nil _).1 h'),
      Cycle.chain_of_pairwise fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The surface of `seamData`. -/
def seamSheet : SurfaceWord seamData () () := ⟨[((), 1)], rfl, rfl⟩

/-- The seam, oriented upwards, as a 2-morphism from the surface to itself. -/
def seamSequence : FoldedSequence seamSheet seamSheet :=
  StepSequence.single
    { start := (), finish := (), left := SurfaceWord.id _, src := seamSheet, tgt := seamSheet
      right := SurfaceWord.id _, gen := .inl (.inr ⟨(), rfl⟩)
      src_eq := rfl, tgt_eq := rfl }

/-- The orientations of the lines of a sequence, in the order in which they are met. -/
def lineSigns {f g : SurfaceWord D a b} (X : FoldedSequence f g) : List ℤˣ :=
  (StepSequence.gens X).filterMap fun e =>
    match e.2.2.2 with
    | .inl (.inl _) => some (-1)
    | .inl (.inr _) => some 1
    | .inr _ => none

/-- The dagger flips the orientation of the seam, so it is not the same 2-morphism although
source and target are, and a second dagger flips it back. -/
theorem dagger_seam :
    lineSigns seamSequence = [1] ∧ lineSigns (FoldedSequence.dagger seamSequence) = [-1] ∧
      FoldedSequence.dagger seamSequence ≠ seamSequence ∧
      FoldedSequence.dagger (FoldedSequence.dagger seamSequence) = seamSequence :=
  ⟨rfl, rfl, fun h => absurd (congrArg lineSigns h) (by decide),
    FoldedSequence.dagger_dagger _⟩

/-- The Z of the sheet: first a bend is born behind it, its pieces oriented against the sheet and
with it, then the sheet and the first of those pieces die in the opposite bend. -/
theorem zorro_sheet :
    (StepSequence.gens (FoldedSequence.zorro sheet)).map
      (fun g => (g.2.1.letters, g.2.2.1.letters)) =
        [([], [((), -1), ((), 1)]), ([((), 1), ((), -1)], [])] := rfl

/-- Between no surfaces and no surfaces there are no bends, only the lines whose label is folded to
the bulk, with either orientation. -/
theorem exists_equiv_bulkLabel (a : D.D3) :
    ∃ e : FoldedLabel (SurfaceWord.id (D := D) a) (SurfaceWord.id a) ≃
        {X : D.D1 // D.fold X = .inl a} × ℤˣ,
      ∀ v, e (.inl (.inl v)) = (⟨v.label, v.fold_eq⟩, -1) ∧
        e (.inl (.inr v)) = (⟨v.label, v.fold_eq⟩, 1) := by
  have : IsEmpty (FoldLabel (SurfaceWord.id (D := D) a) (SurfaceWord.id a)) :=
    ⟨fun y => y.ends_eq.elim (fun h => List.cons_ne_nil _ _ h.2.symm)
      fun h => List.cons_ne_nil _ _ h.2.symm⟩
  refine ⟨(Equiv.sumEmpty _ _).trans
    ⟨Sum.elim (fun v => (⟨v.label, v.fold_eq⟩, -1)) fun v => (⟨v.label, v.fold_eq⟩, 1),
      fun x => if x.2 = 1 then .inr ⟨x.1.1, x.1.2⟩ else .inl ⟨x.1.1, x.1.2⟩, ?_, ?_⟩,
    fun _ => ⟨rfl, rfl⟩⟩
  · rintro (v | v) <;> rfl
  · rintro ⟨X, ε⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- One bulk without surfaces and one line label folded to it. -/
def bulkLineData : DefectData₃.{0} where
  D3 := Unit
  D2 := Empty
  D1 := Unit
  source := Empty.elim
  target := Empty.elim
  fold _ := .inl ()
  fold_chain _ _ h := nomatch h

/-- Without surface labels the 2-morphisms are the finite sequences of the line in the bulk, each
time with one of its two orientations. -/
theorem lineSigns_bijective : Function.Bijective
    (lineSigns (f := SurfaceWord.id (D := bulkLineData) ()) (g := SurfaceWord.id _)) := by
  obtain ⟨e, he⟩ := exists_equiv_bulkLabel (D := bulkLineData) ()
  have : IsEmpty bulkLineData.D2 := inferInstanceAs (IsEmpty Empty)
  let F := e.trans ⟨Prod.snd, fun ε => (⟨(), rfl⟩, ε), fun _ => rfl, fun _ => rfl⟩
  refine (Function.Bijective.of_comp_iff _ StepSequence.ofList_bijective).1 ?_
  convert F.listEquivOfEquiv.bijective
  funext l
  refine (congrArg (List.filterMap _) (StepSequence.gens_ofList l)).trans ?_
  rw [List.filterMap_map]
  refine (List.filterMap_congr fun x _ => ?_).trans (congrFun (List.filterMap_eq_map (f := F)) l)
  rcases x with (x | x) | y
  · exact congrArg (fun u => some u.2) (he x).1.symm
  · exact congrArg (fun u => some u.2) (he x).2.symm
  · exact y.letter.1.elim

/-- Where the steps of a sequence sit: the numbers of surfaces in front of the changed blocks, in
the order in which the steps are met. -/
def positions {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f : SurfaceWord D a b} : ∀ {g : SurfaceWord D a b}, StepSequence G f g → List ℕ
  | _, .nil => []
  | _, .cons X s => positions X ++ [s.left.letters.length]

/-- No two vertices pass each other: for two steps in neighbouring blocks of surfaces, of which `s`
meets a surface, first `s` and then `t` is never the 2-morphism first `t` and then `s`. So the
interchange law fails in every such case. -/
theorem interchange_ne {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
    (s : Step FoldedLabel f f') (t : Step FoldedLabel g g')
    (hne : s.src.letters ≠ [] ∨ s.tgt.letters ≠ []) :
    StepSequence.box (StepSequence.single s) (StepSequence.single t) ≠
      (StepSequence.whiskerLeft f (StepSequence.single t)).comp
        (StepSequence.whiskerRight (StepSequence.single s) g') := fun e => by
  have h : [s.left.letters.length, f'.letters.length + t.left.letters.length] =
      [f.letters.length + t.left.letters.length, s.left.letters.length] := by
    simpa [StepSequence.box, StepSequence.single, StepSequence.comp, StepSequence.whiskerLeft,
      StepSequence.whiskerRight, positions, Step.whiskerLeft, Step.whiskerRight,
      SurfaceWord.comp] using congrArg positions e
  obtain ⟨h₁, h₂⟩ : s.left.letters.length = f.letters.length + t.left.letters.length ∧
      f'.letters.length + t.left.letters.length = s.left.letters.length := by simpa using h
  have hf := congrArg (fun w => List.length w.letters) s.src_eq
  have hf' := congrArg (fun w => List.length w.letters) s.tgt_eq
  simp only [SurfaceWord.comp, List.length_append] at hf hf'
  have hs : s.src.letters = [] := List.length_eq_zero_iff.1 (by omega)
  have ht : s.tgt.letters = [] := List.length_eq_zero_iff.1 (by omega)
  exact hne.elim (fun k => k hs) fun k => k ht

/-- The birth of the bent sheet in the empty bulk, as a step. -/
def sheetBend : Step FoldedLabel (SurfaceWord.id (D := endingSurface) ()) sheetPair where
  start := ()
  finish := ()
  left := SurfaceWord.id _
  src := SurfaceWord.id _
  tgt := sheetPair
  right := SurfaceWord.id _
  gen := .inr ⟨((), 1), .inl ⟨rfl, rfl⟩⟩
  src_eq := rfl
  tgt_eq := rfl

/-- Two bends born side by side have the same source, target and vertices, yet they are two
2-morphisms, told apart by which of them comes first. -/
theorem two_bends_ordered :
    (StepSequence.box (StepSequence.single sheetBend) (StepSequence.single sheetBend) ≠
      (StepSequence.whiskerLeft (SurfaceWord.id (D := endingSurface) ())
          (StepSequence.single sheetBend)).comp
        (StepSequence.whiskerRight (StepSequence.single sheetBend) sheetPair)) ∧
    (StepSequence.gens
        (StepSequence.box (StepSequence.single sheetBend) (StepSequence.single sheetBend))).map
        (fun x => (x.2.1.letters, x.2.2.1.letters)) =
      (StepSequence.gens
        ((StepSequence.whiskerLeft (SurfaceWord.id (D := endingSurface) ())
            (StepSequence.single sheetBend)).comp
          (StepSequence.whiskerRight (StepSequence.single sheetBend) sheetPair))).map
        (fun x => (x.2.1.letters, x.2.2.1.letters)) :=
  ⟨interchange_ne sheetBend sheetBend (.inr (List.cons_ne_nil _ _)), rfl⟩

/-- A bend that is born and dies at once, a bubble, is not the empty diagram. -/
theorem bubble_ne_nil {f g : SurfaceWord D a b} (s : Step FoldedLabel f g) :
    (StepSequence.single s).cons s.dagger ≠ StepSequence.nil := fun e => by
  cases congrArg positions e

/-- The rotation by half a turn is an involution on all 2-morphisms. -/
theorem dagger_involutive (f g : SurfaceWord D a b) :
    Function.LeftInverse (FoldedSequence.dagger (f := g) (g := f))
      (FoldedSequence.dagger (f := f) (g := g)) :=
  FoldedSequence.dagger_dagger

/-- The 2-morphisms are Mathlib's paths in the quiver of words and steps, and their rotation by half
a turn is the reverse of such a path, each step being turned upside down. -/
theorem exists_equiv_reverse :
    letI : Quiver (SurfaceWord D a b) := ⟨Step FoldedLabel⟩
    letI : Quiver.HasReverse (SurfaceWord D a b) := ⟨Step.dagger⟩
    ∃ e : ∀ f g : SurfaceWord D a b, FoldedSequence f g ≃ Quiver.Path f g,
      (∀ f g (s : Step FoldedLabel f g), e f g (.single s) = Quiver.Hom.toPath s) ∧
        ∀ f g (X : FoldedSequence f g), e g f X.dagger = (e f g X).reverse := by
  let : Quiver (SurfaceWord D a b) := ⟨Step FoldedLabel⟩
  let : Quiver.HasReverse (SurfaceWord D a b) := ⟨Step.dagger⟩
  let F : ∀ {f g : SurfaceWord D a b}, FoldedSequence f g → Quiver.Path f g := fun X =>
    StepSequence.rec (motive := fun g _ => Quiver.Path _ g) .nil (fun _ s p => p.cons s) X
  let B : ∀ {f g : SurfaceWord D a b}, Quiver.Path f g → FoldedSequence f g := fun p =>
    Quiver.Path.rec (motive := fun g _ => FoldedSequence _ g) .nil (fun _ s X => .cons X s) p
  have hF : ∀ {f g h : SurfaceWord D a b} (X : FoldedSequence f g) (Y : FoldedSequence g h),
      F (X.comp Y) = (F X).comp (F Y) := fun X Y => by
    induction Y with
    | nil => rfl
    | cons Y s ih => exact congrArg (Quiver.Path.cons · s) ih
  refine ⟨fun f g => ⟨F, B, fun X => ?_, fun p => ?_⟩, fun _ _ _ => rfl, fun f g X => ?_⟩
  · induction X with
    | nil => rfl
    | cons X s ih => exact congrArg (StepSequence.cons · s) ih
  · induction p with
    | nil => rfl
    | cons p s ih => exact congrArg (Quiver.Path.cons · s) ih
  · induction X with
    | nil => rfl
    | cons X s ih => exact (hF _ _).trans (congrArg _ ih)

/-- The rotation is contravariant in all composites and fixes the identities. -/
theorem dagger_contravariant {f g h : SurfaceWord D a b} (X : FoldedSequence f g)
    (Y : FoldedSequence g h) :
    FoldedSequence.dagger (StepSequence.comp X Y) =
        StepSequence.comp (FoldedSequence.dagger Y) (FoldedSequence.dagger X) ∧
      FoldedSequence.dagger (.nil : FoldedSequence f f) = .nil :=
  ⟨FoldedSequence.dagger_comp X Y, rfl⟩

theorem whiskerRight_comp {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    (e : SurfaceWord D b c) {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h),
      (X.comp Y).whiskerRight e = (X.whiskerRight e).comp (Y.whiskerRight e)
  | _, .nil => rfl
  | _, .cons Y t => congrArg (StepSequence.cons · (t.whiskerRight e)) (whiskerRight_comp e X Y)

/-- The dagger commutes with putting further surfaces behind all surfaces. -/
theorem dagger_whiskerRight (e : SurfaceWord D b c) {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g),
      FoldedSequence.dagger (StepSequence.whiskerRight X e) =
        StepSequence.whiskerRight (FoldedSequence.dagger X) e
  | _, .nil => rfl
  | _, .cons X s => by
      rw [StepSequence.whiskerRight, FoldedSequence.dagger, dagger_whiskerRight e X,
        FoldedSequence.dagger, whiskerRight_comp]
      rfl

theorem positions_comp {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g : SurfaceWord D a b} (X : StepSequence G f g) :
    ∀ {h : SurfaceWord D a b} (Y : StepSequence G g h),
      positions (X.comp Y) = positions X ++ positions Y
  | _, .nil => (List.append_nil _).symm
  | _, .cons Y _ => by simp [StepSequence.comp, positions, positions_comp X Y]

/-- In the rotated diagram the vertices are met in the opposite order, each at its old place
among the surfaces. -/
theorem positions_dagger {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g),
      positions (FoldedSequence.dagger X) = (positions X).reverse
  | _, .nil => rfl
  | _, .cons X s => by
      rw [FoldedSequence.dagger, positions_comp, positions_dagger X]
      simp [positions, StepSequence.single, Step.dagger]

/-- The rotation exchanges the two blocks of each vertex: births become deaths. -/
theorem blocks_dagger {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g),
      (StepSequence.gens (FoldedSequence.dagger X)).map
          (fun x => (x.2.1.letters, x.2.2.1.letters)) =
        ((StepSequence.gens X).map (fun x => (x.2.2.1.letters, x.2.1.letters))).reverse
  | _, .nil => rfl
  | _, .cons X s => by
      rw [FoldedSequence.dagger, gens_comp, List.map_append, blocks_dagger X]
      simp [StepSequence.gens, StepSequence.single, Step.dagger]

/-- In a rotated diagram all lines have the opposite orientation, also those with equal words on
their two sides, and are met in the opposite order. -/
theorem lineSigns_dagger {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : FoldedSequence f g),
      lineSigns (FoldedSequence.dagger X) = ((lineSigns X).map fun u => -u).reverse
  | _, .nil => rfl
  | _, .cons X s => by
      have ih := lineSigns_dagger X
      simp only [lineSigns] at ih ⊢
      rw [FoldedSequence.dagger, gens_comp, List.filterMap_append, ih]
      obtain ⟨st, fi, le, sr, tg, ri, x, h₁, h₂⟩ := s
      rcases x with (v | v) | y <;>
        simp [StepSequence.gens, StepSequence.single, Step.dagger, FoldedLabel.dagger]

/-- **The dagger is the half turn of the cube** about the direction in which the surfaces are
stacked: this carries the surfaces and lines of the cube over `X`, with their orientations, to those
of the cube over the dagger of `X`. -/
theorem keepsMarks_turnOver {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
    {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) :
    KeepsMarks turnOver Set.univ (productMark FoldedLabel.glyph X)
      (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) :=
  DefectTQFT.keepsMarks_turnOver X

/-- The drawing of the dagger is the old one upside down, with all lines reversed. -/
theorem drawing_dagger {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
    {f g : SurfaceWord A.data a b} (X : FoldedSequence f g) (x y : ℝ) :
    StepSequence.drawing FoldedLabel.glyph (FoldedSequence.dagger X) x y =
      (X.drawing FoldedLabel.glyph x (1 - y)).reverseLine :=
  FoldedSequence.drawing_dagger_flip X x y

/-- Without surfaces the diagrams that are their own dagger are the sequences of lines that read
the same backwards with all arrows turned round: an upward line and then a downward one, but not two
upward ones and no line alone. -/
theorem dagger_eq_self_iff
    (X : FoldedSequence (SurfaceWord.id (D := bulkLineData) ()) (SurfaceWord.id _)) :
    FoldedSequence.dagger X = X ↔ ((lineSigns X).map fun u => -u).reverse = lineSigns X :=
  ⟨fun h => (lineSigns_dagger X).symm.trans (congrArg lineSigns h),
    fun h => lineSigns_bijective.1 ((lineSigns_dagger X).trans h)⟩

theorem blocks_whiskerLeft {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      (X.whiskerLeft e).gens.map (fun x => (x.2.1.letters, x.2.2.1.letters)) =
        X.gens.map fun x => (x.2.1.letters, x.2.2.1.letters)
  | _, .nil => rfl
  | _, .cons X s => by
      simp [StepSequence.whiskerLeft, StepSequence.gens, Step.whiskerLeft, blocks_whiskerLeft e X]

theorem blocks_whiskerRight {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f : SurfaceWord D b c} (e : SurfaceWord D c d) :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      (X.whiskerRight e).gens.map (fun x => (x.2.1.letters, x.2.2.1.letters)) =
        X.gens.map fun x => (x.2.1.letters, x.2.2.1.letters)
  | _, .nil => rfl
  | _, .cons X s => by
      simp [StepSequence.whiskerRight, StepSequence.gens, Step.whiskerRight,
        blocks_whiskerRight e X]

/-- In the Z of any word all bends are born before the first one dies, and both the births and the
deaths run from the last surface to the first: the Z is not the surface-by-surface one. -/
theorem zorro_blocks (f : SurfaceWord D a b) :
    (StepSequence.gens (FoldedSequence.zorro f)).map
        (fun g => (g.2.1.letters, g.2.2.1.letters)) =
      (f.letters.reverse.map fun x => ([], [(x.1, -x.2), x])) ++
        f.letters.reverse.map fun x => ([x, (x.1, -x.2)], []) := by
  unfold FoldedSequence.zorro FoldedSequence.ev
  rw [gens_comp, List.map_append, blocks_whiskerLeft, gens_copy, blocks_whiskerRight, gens_copy,
    blocks_dagger]
  obtain ⟨l, h⟩ := f
  change (FoldedSequence.coevList l h).gens.map _ ++ _ = _
  rw [coevList_gens]
  congr 1
  have := congrArg (List.map fun p : List (D.D2 × ℤˣ) × List (D.D2 × ℤˣ) => (p.2, p.1))
    (coevList_gens _ (SurfaceWord.reverse ⟨l, h⟩).isChain)
  simp only [List.map_map, Function.comp_def] at this
  refine (congrArg List.reverse this).trans ?_
  simp [SurfaceWord.reverse, List.map_reverse, Function.comp_def]

theorem positions_copy {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    positions (X.copy hf hg) = positions X := by
  subst hf; subst hg; rfl

theorem positions_whiskerLeft {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      positions (X.whiskerLeft e) = (positions X).map (e.letters.length + ·)
  | _, .nil => rfl
  | _, .cons X s => by
      simp [StepSequence.whiskerLeft, positions, Step.whiskerLeft, SurfaceWord.comp]
      exact positions_whiskerLeft e X

theorem positions_whiskerRight {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
    {f : SurfaceWord D b c} (e : SurfaceWord D c d) :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      positions (X.whiskerRight e) = positions X
  | _, .nil => rfl
  | _, .cons X s => by
      simp [StepSequence.whiskerRight, positions, Step.whiskerRight, positions_whiskerRight e X]

theorem positions_coev : ∀ {a b : D.D3} (l : List (D.D2 × ℤˣ)) (h : IsChainFrom D a l b),
    positions (FoldedSequence.coevList l h) = List.range l.length
  | _, _, [], h => by cases h; rfl
  | _, _, x :: l, h => by
      rw [FoldedSequence.coevList, positions_comp, positions_copy, positions_coev l h.2,
        List.length_cons, List.range_succ]
      simp [positions, StepSequence.single, FoldedSequence.birth, SurfaceWord.reverse]

/-- In the Z the births move inwards and the deaths outwards. -/
theorem positions_zorro (f : SurfaceWord D a b) :
    positions (FoldedSequence.zorro f) =
      (List.range f.letters.length).map (f.letters.length + ·) ++
        (List.range f.letters.length).reverse := by
  unfold FoldedSequence.zorro FoldedSequence.ev
  rw [positions_comp, positions_whiskerLeft, positions_copy, positions_whiskerRight,
    positions_copy, positions_dagger]
  obtain ⟨l, h⟩ := f
  refine congrArg₂ (· ++ ·) (congrArg _ (positions_coev l h))
    (congrArg List.reverse ((positions_coev _ (SurfaceWord.reverse ⟨l, h⟩).isChain).trans ?_))
  simp [SurfaceWord.reverse]

/-- The Z of `x`, then `y`: the bend of `y` is born behind both, the bend of `x` inside it, then
`y` dies and only then `x`. -/
theorem zorro_two (x y : D.D2 × ℤˣ) (h : IsChainFrom D a [x, y] b) :
    positions (FoldedSequence.zorro ⟨[x, y], h⟩) = [2, 3, 1, 0] ∧
      (StepSequence.gens (FoldedSequence.zorro ⟨[x, y], h⟩)).map
        (fun g => (g.2.1.letters, g.2.2.1.letters)) =
      [([], [(y.1, -y.2), y]), ([], [(x.1, -x.2), x]), ([y, (y.1, -y.2)], []),
        ([x, (x.1, -x.2)], [])] := by
  refine ⟨(positions_zorro _).trans rfl, zorro_blocks _⟩

end DefectTQFT.DualDiagramSanity
