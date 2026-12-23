/-
A window of a slice and the bimodules of crossings in it, by finite computations.
-/
import Canon.BorderedKnot.Crossing

/-!
# Crossings in a window

A window is a run of `w` points of a slice with the `w + 1` intervals next to them.  A state is
seen there as `w + 1` bits, a term of an element of the two algebras as the doubled weights and
exterior generators at the `w` points.  The matrices of words of crossings tensored with the
canonical bimodule are computed on this data by the rules of the crossing bimodule, so that
identities between them can be decided.

This file contains auxiliary definitions only.

## Main definitions

* `BorderedKnot.DDWindow.letterTab`: the letters in a window.
* `BorderedKnot.DDWindow.push`: one more crossing.
* `BorderedKnot.DDWindow.isZero`: a matrix vanishes modulo two.
-/

namespace BorderedKnot.DDWindow

/-- A bit of a list, `false` beyond its end. -/
def bit (b : List Bool) (a : ℕ) : Bool := b.getD a false

/-- The doubled weight at the point `t` of a window, which is numbered from one. -/
def wtAt (l : List ℕ) (t : ℕ) : ℕ := if t = 0 then 0 else l.getD (t - 1) 0

/-- Whether the exterior generator of the point `t` of a window is in a set. -/
def genAt (l : List Bool) (t : ℕ) : Bool := if t = 0 then false else l.getD (t - 1) false

/-- A term: total doubled weights and exterior generators in the two algebras. -/
structure Data where
  /-- The weights in the outgoing algebra. -/
  wt : List ℕ
  /-- The exterior generators in the outgoing algebra. -/
  gens : List Bool
  /-- The weights in the algebra of the complementary states. -/
  wt' : List ℕ
  /-- The exterior generators in the algebra of the complementary states. -/
  gens' : List Bool
  deriving DecidableEq

/-- The number of occupied intervals of a window from `a` on. -/
def count (w : ℕ) (b : List Bool) (a : ℕ) : ℕ :=
  ((List.range (w + 1)).filter fun t => decide (a ≤ t) && bit b t).length

/-- Closeness in a window. -/
def isClose (w : ℕ) (x y : List Bool) : Bool :=
  (List.range (w + 1)).all fun a =>
    decide (count w x (a + 1) ≤ count w y a) && decide (count w y (a + 1) ≤ count w x a)

/-- Whether the monomial weights make a run between free intervals of a window. -/
def hasRun (w : ℕ) (x y : List Bool) (T : List ℕ) (J : List Bool) : Bool :=
  (List.range (w + 1)).any fun i => (List.range (w + 1)).any fun j =>
    decide (i < j) && !(bit x i && bit y i) && !(bit x j && bit y j) &&
      (List.range (w + 1)).all fun t => !(decide (i < t) && decide (t ≤ j)) ||
        (decide (count w x t = count w y t) &&
          decide (2 + (if genAt J t then 2 else 0) ≤ wtAt T t))

/-- Whether data give a pure element between two states of a window that survives. -/
def isPure (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) : Bool :=
  decide (count w x 0 = count w y 0) && isClose w x y &&
    ((List.range w).all fun s =>
      let t := s + 1
      let c := if genAt J t then 2 else 0
      let g := ((count w x t : ℤ) - count w y t).natAbs
      decide (c + g ≤ wtAt T t) && decide ((wtAt T t - c - g) % 2 = 0) &&
        (!genAt J t || genAt up t)) &&
    !hasRun w x y T J

/-- A crossing in a window: its kind and the left one of its two points. -/
abbrev Cross : Type := Bool × ℕ

/-- The two positions of a crossing change places. -/
def swapAt (c t : ℕ) : ℕ := if t = c then c + 1 else if t = c + 1 then c else t

/-- The upward points below a crossing. -/
def upBelow (w c : ℕ) (up : List Bool) : List Bool :=
  (List.range w).map fun s => genAt up (swapAt c (s + 1))

/-- The upward points below crossings, the last one first. -/
def upBelowAll (w : ℕ) : List Cross → List Bool → List Bool
  | [], up => up
  | x :: st, up => upBelow w x.2 (upBelowAll w st up)

/-- Whether a corner fits a state of the window above its crossing. -/
def fits (c : ℕ) (b : List Bool) : Corner → Bool
  | .north => bit b c
  | .south => !bit b c
  | .west => !bit b c && bit b (c - 1)
  | .east => !bit b c && bit b (c + 1)

/-- The state below a crossing. -/
def lowerBits (w c : ℕ) (b : List Bool) (q : Corner) : List Bool :=
  match q with
  | .west => (List.range (w + 1)).map fun a =>
      if a = c then true else if a = c - 1 then false else bit b a
  | .east => (List.range (w + 1)).map fun a =>
      if a = c then true else if a = c + 1 then false else bit b a
  | _ => b

/-- A generator of a word of crossings in a window: the corners, the last one first, and the
states above and below. -/
structure Gen where
  /-- The corners. -/
  corners : List Corner
  /-- The state above. -/
  top : List Bool
  /-- The state below. -/
  bot : List Bool
  deriving DecidableEq

/-- All lists of bits of a length. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun b => [false :: b, true :: b]

/-- The generators of a word of crossings, the last one first. -/
def gensOf (w : ℕ) : List Cross → List Gen
  | [] => (allBits (w + 1)).map fun b => ⟨[], b, b⟩
  | x :: st => (gensOf w st).flatMap fun g =>
      ([Corner.north, .south, .west, .east].filter (fits x.2 g.bot)).map fun q =>
        ⟨q :: g.corners, g.top, lowerBits w x.2 g.bot q⟩

/-- A matrix: for each generator, by its number, the terms that start there. -/
abbrev Tab : Type := List (List (ℕ × Data))

/-- The row of a generator. -/
def rowAt (X : Tab) (i : ℕ) : List (ℕ × Data) := X.getD i []

/-- The generator of a number. -/
def genNum (G : List Gen) (i : ℕ) : Gen := G.getD i ⟨[], [], []⟩

/-- The state of the complement. -/
def complBits (w : ℕ) (b : List Bool) : List Bool :=
  (List.range (w + 1)).map fun a => !bit b a

/-- Whether a term survives between two generators in both algebras. -/
def survives (w : ℕ) (upA upB : List Bool) (g h : Gen) (d : Data) : Bool :=
  isPure w upA g.bot h.bot d.wt d.gens &&
    isPure w upB (complBits w g.top) (complBits w h.top) d.wt' d.gens'

/-- The weight concentrated at one point. -/
def single (w t v : ℕ) : List ℕ := (List.range w).map fun s => if s + 1 = t then v else 0

/-- The set of one point. -/
def point (w t : ℕ) : List Bool := (List.range w).map fun s => decide (s + 1 = t)

/-- The empty set. -/
def noGens (w : ℕ) : List Bool := List.replicate w false

/-- The letters at one point with their partners, between generators with the same corners. -/
def pointTab (w : ℕ) (upA upB : List Bool) (G : List Gen) (t : ℕ) : Tab :=
  G.map fun g => (List.range G.length).flatMap fun j =>
    let shift : Data := ⟨single w t 1, noGens w, single w t 1, noGens w⟩
    let double : Data :=
      if genAt upA t then ⟨single w t 2, point w t, single w t 2, noGens w⟩
      else ⟨single w t 2, noGens w, single w t 2, point w t⟩
    if (genNum G j).corners = g.corners then
      ([shift, double].filter fun d => survives w upA upB g (genNum G j) d).map fun d => (j, d)
    else []

/-- The letters of a window with their partners. -/
def letterTab (w : ℕ) (up : List Bool) : Tab :=
  let G := gensOf w []
  (List.range G.length).map fun i => (List.range w).flatMap fun s =>
    rowAt (pointTab w up (up.map fun b => !b) G (s + 1)) i

/-- The changes of the weights of a corner at the two positions of a crossing. -/
def shiftAt (c t : ℕ) (X Y : Corner) : ℤ :=
  if t = c then (X.grading.1 - Y.grading.1) / 2
  else if t = c + 1 then (X.grading.2 - Y.grading.2) / 2 else 0

/-- The output weights and generators of a crossing; `drop` is zero or a consumed point. -/
def output (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (drop : ℕ) :
    Option (List ℕ × List Bool) :=
  let J' := (List.range w).map fun s =>
    let t := swapAt c (s + 1)
    decide (t ≠ drop) && genAt J t
  let T' := (List.range w).map fun s => (wtAt T (swapAt c (s + 1)) : ℤ) + shiftAt c (s + 1) X Y
  if T'.all fun v => decide (0 ≤ v) then some (T'.map Int.toNat, J') else none

/-- The monomial part of a weight. -/
def monomial (T : List ℕ) (J : List Bool) (t : ℕ) : ℕ :=
  wtAt T t - if genAt J t then 2 else 0

/-- The corners that single inputs join away from south. -/
def moves (p q : ℕ) : Corner → Corner → Bool
  | .north, .south => false
  | .north, _ => true
  | .west, .west => decide (q ≤ p)
  | .west, .east => decide (q + 2 ≤ p)
  | .west, .north => decide (q < p)
  | .east, .east => decide (p ≤ q)
  | .east, .west => decide (p + 2 ≤ q)
  | .east, .north => decide (p < q)
  | _, _ => false

/-- The outputs of a positive crossing on one input. -/
def oneInput (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) :
    List (List ℕ × List Bool) :=
  let p := monomial T J c
  let q := monomial T J (c + 1)
  if X = .south then
    if Y = .south then if p = q then (output w c X Y T J 0).toList else []
    else
      (if genAt J (c + 1) && (decide (Y = .west) && decide (p = q) ||
          decide (Y = .north) && decide (p = q + 1) ||
          decide (Y = .east) && decide (p = q + 2))
        then (output w c X Y T J (c + 1)).toList else []) ++
      (if genAt J c && (decide (Y = .east) && decide (q = p) ||
          decide (Y = .north) && decide (q = p + 1) ||
          decide (Y = .west) && decide (q = p + 2))
        then (output w c X Y T J c).toList else [])
  else if moves p q X Y then (output w c X Y T J 0).toList else []

/-- The sum of two weights. -/
def addWt (w : ℕ) (T T' : List ℕ) : List ℕ :=
  (List.range w).map fun s => wtAt T (s + 1) + wtAt T' (s + 1)

/-- The union of two sets. -/
def unionGens (w : ℕ) (J J' : List Bool) : List Bool :=
  (List.range w).map fun s => genAt J (s + 1) || genAt J' (s + 1)

/-- Whether two sets are disjoint. -/
def disjointGens (w : ℕ) (J J' : List Bool) : Bool :=
  (List.range w).all fun s => !(genAt J (s + 1) && genAt J' (s + 1))

/-- The outputs of a positive crossing on two inputs. -/
def twoInputs (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (T' : List ℕ)
    (J' : List Bool) : List (List ℕ × List Bool) :=
  let p := monomial T J c
  let q := monomial T J (c + 1)
  let first := compare p q
  let both := compare (p + monomial T' J' c) (q + monomial T' J' (c + 1))
  if X = .south ∧ Y ≠ .south ∧ disjointGens w J J' ∧ first ≠ .eq ∧
      ((both ≠ .eq ∧ both ≠ first) ∨ (both = .eq ∧
        ((first = .gt ∧ Y = .east) ∨ (first = .lt ∧ Y = .west)))) then
    (output w c X Y (addWt w T T') (unionGens w J J') 0).toList
  else []

/-- The product of two terms. -/
def mulData (w : ℕ) (d e : Data) : Option Data :=
  if disjointGens w d.gens e.gens && disjointGens w d.gens' e.gens' then
    some ⟨addWt w d.wt e.wt, unionGens w d.gens e.gens, addWt w d.wt' e.wt',
      unionGens w d.gens' e.gens'⟩
  else none

/-- The outputs of a crossing on the outgoing algebra from one corner to another. -/
def crossOne (w : ℕ) (x : Cross) (X Y : Corner) (d : Data) : List Data :=
  (if x.1 then oneInput w x.2 X Y d.wt d.gens else oneInput w x.2 Y X d.wt d.gens).map
    fun o => ⟨o.1, o.2, d.wt', d.gens'⟩

/-- The outputs of a crossing on two consecutive terms. -/
def crossTwo (w : ℕ) (x : Cross) (X Y : Corner) (d e : Data) : List Data :=
  if disjointGens w d.gens' e.gens' then
    (if x.1 then twoInputs w x.2 X Y d.wt d.gens e.wt e.gens
      else twoInputs w x.2 Y X e.wt e.gens d.wt d.gens).map fun o =>
        ⟨o.1, o.2, addWt w d.wt' e.wt', unionGens w d.gens' e.gens'⟩
  else []

/-- The outputs of a crossing without input. -/
def crossNone (w : ℕ) (x : Cross) (X Y : Corner) : List Data :=
  let A := if x.1 then X else Y
  let B := if x.1 then Y else X
  if (A = .west ∨ A = .east) ∧ B = .south then
    (output w x.2 A B (List.replicate w 0) (noGens w) 0).toList.map fun o =>
      ⟨o.1, o.2, List.replicate w 0, noGens w⟩
  else []

/-- One more crossing below a word of crossings. -/
def push (w : ℕ) (up : List Bool) (st : List Cross) (x : Cross) (X : Tab) : Tab :=
  let G₀ := gensOf w st
  let G := gensOf w (x :: st)
  let upA := upBelowAll w (x :: st) up
  let upB := up.map fun b => !b
  let corner := fun g : Gen => g.corners.headD .north
  let old := fun g : Gen => G₀.findIdx fun h => h.corners == g.corners.tail && h.top == g.top
  let above := G.map fun g => (old g, corner g)
  G.map fun g =>
    let i := old g
    (List.range G.length).flatMap fun j =>
      let h := genNum G j
      let jh := (above.getD j (0, .north)).1
      let outs :=
        (if i = jh then crossNone w x (corner g) (corner h) else []) ++
        (rowAt X i).flatMap fun t =>
          (if t.1 = jh then crossOne w x (corner g) (corner h) t.2 else []) ++
          (rowAt X t.1).flatMap fun u =>
            if u.1 = jh then crossTwo w x (corner g) (corner h) t.2 u.2 else []
      (outs.filter fun d => survives w upA upB g h d).map fun d => (j, d)

/-- The matrix of a word of crossings, the last one first. -/
def crossTab (w : ℕ) (up : List Bool) : List Cross → Tab
  | [] => letterTab w up
  | x :: st => push w up st x (crossTab w up st)

/-- A product of two matrices, from the generators `G` to the generators `H`. -/
def mulTab (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X Y : Tab) : Tab :=
  (List.range G.length).map fun i => (rowAt X i).flatMap fun t =>
    (rowAt Y t.1).flatMap fun u =>
      ((mulData w t.2 u.2).toList.filter fun d =>
        survives w upA upB (genNum G i) (genNum H u.1) d).map fun d => (u.1, d)

/-- The differential of a matrix from the generators `G` to the generators `H`. -/
def diffTab (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) : Tab :=
  (List.range G.length).map fun i => (rowAt X i).flatMap fun t => (List.range w).flatMap fun s =>
    let off := fun J : List Bool =>
      (List.range w).map fun r => decide (r ≠ s) && genAt J (r + 1)
    let a := if genAt t.2.gens (s + 1) then [{ t.2 with gens := off t.2.gens }] else []
    let b := if genAt t.2.gens' (s + 1) then [{ t.2 with gens' := off t.2.gens' }] else []
    ((a ++ b).filter fun d => survives w upA upB (genNum G i) (genNum H t.1) d).map
      fun d => (t.1, d)

/-- Whether a list of rows is a matrix of surviving terms from `G` to `H`. -/
def isTab (w : ℕ) (upA upB : List Bool) (G H : List Gen) (X : Tab) : Bool :=
  decide (X.length ≤ G.length) && (List.range G.length).all fun i =>
    (rowAt X i).all fun t =>
      decide (t.1 < H.length) && survives w upA upB (genNum G i) (genNum H t.1) t.2

/-- The identity. -/
def idTab (w : ℕ) (G : List Gen) : Tab :=
  (List.range G.length).map fun i =>
    [(i, ⟨List.replicate w 0, noGens w, List.replicate w 0, noGens w⟩)]

/-- The sum of two matrices. -/
def addTab (n : ℕ) (X Y : Tab) : Tab :=
  (List.range n).map fun i => rowAt X i ++ rowAt Y i

/-- Adding a term modulo two. -/
def toggle (t : ℕ × Data) (l : List (ℕ × Data)) : List (ℕ × Data) :=
  if t ∈ l then l.erase t else t :: l

/-- The terms with odd multiplicity. -/
def reduceRow (l : List (ℕ × Data)) : List (ℕ × Data) := l.foldr toggle []

/-- Whether a matrix vanishes modulo two. -/
def isZero (X : Tab) : Bool := X.all fun l => (reduceRow l).isEmpty

/-- The Maurer–Cartan equation of a word of crossings. -/
def isFlat (w : ℕ) (up : List Bool) (st : List Cross) : Bool :=
  let G := gensOf w st
  let upA := upBelowAll w st up
  let upB := up.map fun b => !b
  let X := crossTab w up st
  isZero (addTab G.length (diffTab w upA upB G G X) (mulTab w upA upB G G X X))

end BorderedKnot.DDWindow
