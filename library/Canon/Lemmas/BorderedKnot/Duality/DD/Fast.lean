/-
Computations in a window in a form that the kernel evaluates quickly.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Tables

/-!
# Fast computations in a window

The computations of a window are repeated by direct recursion on lists and on natural numbers,
with purity decided in one pass over the window, so that the kernel can evaluate them.

This file contains auxiliary definitions only.

## Main definitions

* `BorderedKnot.DDWindow.Kernel.pure`, `BorderedKnot.DDWindow.Kernel.crossTab`,
  `BorderedKnot.DDWindow.Kernel.mulTab`, `BorderedKnot.DDWindow.Kernel.isZero`.
-/

namespace BorderedKnot.DDWindow.Kernel

/-- An entry of a list, with a default. -/
noncomputable def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (fun _ => d) (fun h _ r i => Nat.rec h (fun p _ => r p) i) l

/-- The images of a list. -/
noncomputable def map {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec [] (fun h _ r => f h :: r) l

/-- One list after another. -/
noncomputable def append {α : Type} (a b : List α) : List α :=
  List.rec b (fun h _ r => h :: r) a

/-- The lists of a list, one after another. -/
noncomputable def bind {α β : Type} (f : α → List β) (l : List α) : List β :=
  List.rec [] (fun h _ r => append (f h) r) l

/-- The members with a property. -/
noncomputable def filter {α : Type} (f : α → Bool) (l : List α) : List α :=
  List.rec [] (fun h _ r => cond (f h) (h :: r) r) l

/-- Whether all members have a property. -/
noncomputable def all {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec true (fun h _ r => cond (f h) r false) l

/-- The first `n` numbers from `a` on. -/
noncomputable def numbers (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ r a => a :: r (a + 1)) n

/-- Equality of bits. -/
def beqBool (a b : Bool) : Bool := cond a b (!b)

/-- Equality of corners. -/
def beqCorner (q q' : Corner) : Bool := Nat.beq q.ctorIdx q'.ctorIdx

/-- Equality of lists. -/
noncomputable def beqList {α : Type} (e : α → α → Bool) (a : List α) : List α → Bool :=
  List.rec (fun b => List.rec true (fun _ _ _ => false) b)
    (fun h _ r b => List.rec false (fun h' t' _ => cond (e h h') (r t') false) b) a

/-- Equality of data. -/
noncomputable def beqData (d e : Data) : Bool :=
  cond (beqList Nat.beq d.wt e.wt) (cond (beqList Nat.beq d.wt' e.wt')
    (cond (beqList beqBool d.gens e.gens) (beqList beqBool d.gens' e.gens') false) false) false

/-- The weight at a point. -/
noncomputable def wtAt (l : List ℕ) (t : ℕ) : ℕ := Nat.rec 0 (fun p _ => nth 0 l p) t

/-- The generator at a point. -/
noncomputable def genAt (l : List Bool) (t : ℕ) : Bool := Nat.rec false (fun p _ => nth false l p) t

/-- The checks at the interval `t`, after `px` and `py` occupied intervals, with `op` whether a
run of full weights ends there. -/
noncomputable def intervalOk (x y : List Bool) (t px py : ℕ) (op : Bool) : Bool :=
  let a := nth false x t
  let b := nth false y t
  cond (Nat.ble py (px + cond a 1 0)) (cond (Nat.ble px (py + cond b 1 0))
    (cond op (cond a b false) true) false) false

/-- Purity from the interval `t` on, with `n` points left. -/
noncomputable def scan (up x y : List Bool) (T : List ℕ) (J : List Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → Bool → Bool :=
  Nat.rec
    (fun t px py op => cond (intervalOk x y t px py op)
      (Nat.beq (px + cond (nth false x t) 1 0) (py + cond (nth false y t) 1 0)) false)
    (fun _ r t px py op => cond (intervalOk x y t px py op)
      (let qx := px + cond (nth false x t) 1 0
      let qy := py + cond (nth false y t) 1 0
      let j := nth false J t
      let v := nth 0 T t
      let need := cond j 2 0 + (qx - qy + (qy - qx))
      cond (Nat.ble need v) (cond (Nat.beq ((v - need) % 2) 0) (cond (cond j (nth false up t) true)
        (r (t + 1) qx qy (cond (Nat.beq qx qy) (cond (Nat.ble (2 + cond j 2 0) v)
          (cond (cond (nth false x t) (nth false y t) false) op true) false) false))
        false) false) false) false) n

/-- Purity, in one pass. -/
noncomputable def pure (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) : Bool :=
  scan up x y T J w 0 0 0 false

/-- The state of the complement. -/
noncomputable def complBits (w : ℕ) (b : List Bool) : List Bool :=
  map (fun a => !nth false b a) (numbers (w + 1) 0)

/-- Whether a term survives. -/
noncomputable def survives (w : ℕ) (upA upB : List Bool) (g h : Gen) (d : Data) : Bool :=
  cond (pure w upA g.bot h.bot d.wt d.gens)
    (pure w upB (complBits w g.top) (complBits w h.top) d.wt' d.gens') false

/-- The generator of a number. -/
noncomputable def genNum (G : List Gen) (i : ℕ) : Gen := nth ⟨[], [], []⟩ G i

/-- The row of a number. -/
noncomputable def rowAt (X : Tab) (i : ℕ) : List (ℕ × Data) := nth [] X i

/-- The two positions of a crossing change places. -/
noncomputable def swapAt (c t : ℕ) : ℕ :=
  cond (Nat.beq t c) (c + 1) (cond (Nat.beq t (c + 1)) c t)

/-- Whether the first of the gradings of a corner is positive. -/
def firstHigh : Corner → Bool
  | .north | .west => true
  | _ => false

/-- Whether the second of the gradings of a corner is positive. -/
def secondHigh : Corner → Bool
  | .north | .east => true
  | _ => false

/-- The output of a crossing. -/
noncomputable def output (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (drop : ℕ) :
    List (List ℕ × List Bool) :=
  let side := fun t : ℕ => fun p q : Corner =>
    cond (Nat.beq t c) (cond (firstHigh p) (cond (firstHigh q) 0 1) 0)
      (cond (Nat.beq t (c + 1)) (cond (secondHigh p) (cond (secondHigh q) 0 1) 0) 0)
  let ts := map (fun s => s + 1) (numbers w 0)
  cond (all (fun t => Nat.ble (side t Y X) (wtAt T (swapAt c t) + side t X Y)) ts)
    [(map (fun t => wtAt T (swapAt c t) + side t X Y - side t Y X) ts,
      map (fun t => cond (Nat.beq (swapAt c t) drop) false (genAt J (swapAt c t))) ts)] []

/-- The monomial part of a weight. -/
noncomputable def monomial (T : List ℕ) (J : List Bool) (t : ℕ) : ℕ :=
  wtAt T t - cond (genAt J t) 2 0

/-- The corners that single inputs join away from south. -/
noncomputable def moves (p q : ℕ) : Corner → Corner → Bool
  | .north, .south => false
  | .north, _ => true
  | .west, .west => Nat.ble q p
  | .west, .east => Nat.ble (q + 2) p
  | .west, .north => Nat.ble (q + 1) p
  | .east, .east => Nat.ble p q
  | .east, .west => Nat.ble (p + 2) q
  | .east, .north => Nat.ble (p + 1) q
  | _, _ => false

/-- The outputs of a positive crossing on one input. -/
noncomputable def oneInput (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) :
    List (List ℕ × List Bool) :=
  let p := monomial T J c
  let q := monomial T J (c + 1)
  cond (beqCorner X .south)
    (cond (beqCorner Y .south) (cond (Nat.beq p q) (output w c X Y T J 0) [])
      (append
        (cond (genAt J (c + 1))
          (cond (match Y with
            | .west => Nat.beq p q
            | .north => Nat.beq p (q + 1)
            | .east => Nat.beq p (q + 2)
            | .south => false) (output w c X Y T J (c + 1)) []) [])
        (cond (genAt J c)
          (cond (match Y with
            | .east => Nat.beq q p
            | .north => Nat.beq q (p + 1)
            | .west => Nat.beq q (p + 2)
            | .south => false) (output w c X Y T J c) []) [])))
    (cond (moves p q X Y) (output w c X Y T J 0) [])

/-- The sum of two weights. -/
noncomputable def addWt (w : ℕ) (T T' : List ℕ) : List ℕ :=
  map (fun s => nth 0 T s + nth 0 T' s) (numbers w 0)

/-- The union of two sets. -/
noncomputable def unionGens (w : ℕ) (J J' : List Bool) : List Bool :=
  map (fun s => cond (nth false J s) true (nth false J' s)) (numbers w 0)

/-- Whether two sets are disjoint. -/
noncomputable def disjointGens (w : ℕ) (J J' : List Bool) : Bool :=
  all (fun s => !cond (nth false J s) (nth false J' s) false) (numbers w 0)

/-- The outputs of a positive crossing on two inputs. -/
noncomputable def twoInputs (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (T' : List ℕ)
    (J' : List Bool) : List (List ℕ × List Bool) :=
  let p := monomial T J c
  let q := monomial T J (c + 1)
  let p' := p + monomial T' J' c
  let q' := q + monomial T' J' (c + 1)
  cond (beqCorner X .south) (cond (beqCorner Y .south) [] (cond (disjointGens w J J')
    (cond (cond (Nat.blt q p) (cond (Nat.blt p' q') true (cond (Nat.beq p' q') (beqCorner Y .east) false))
      (cond (Nat.blt p q) (cond (Nat.blt q' p') true (cond (Nat.beq p' q') (beqCorner Y .west) false))
        false))
      (output w c X Y (addWt w T T') (unionGens w J J') 0) []) [])) []

/-- The outputs of a crossing on the outgoing algebra from one corner to another. -/
noncomputable def crossOne (w : ℕ) (x : Cross) (X Y : Corner) (d : Data) : List Data :=
  map (fun o => ⟨o.1, o.2, d.wt', d.gens'⟩)
    (cond x.1 (oneInput w x.2 X Y d.wt d.gens) (oneInput w x.2 Y X d.wt d.gens))

/-- The outputs of a crossing on two consecutive terms. -/
noncomputable def crossTwo (w : ℕ) (x : Cross) (X Y : Corner) (d e : Data) : List Data :=
  cond (disjointGens w d.gens' e.gens')
    (map (fun o => ⟨o.1, o.2, addWt w d.wt' e.wt', unionGens w d.gens' e.gens'⟩)
      (cond x.1 (twoInputs w x.2 X Y d.wt d.gens e.wt e.gens)
        (twoInputs w x.2 Y X e.wt e.gens d.wt d.gens))) []

/-- The outputs of a crossing without input. -/
noncomputable def crossNone (w : ℕ) (x : Cross) (X Y : Corner) : List Data :=
  let A := cond x.1 X Y
  let B := cond x.1 Y X
  let zero := map (fun _ => 0) (numbers w 0)
  let empty := map (fun _ => false) (numbers w 0)
  cond (cond (beqCorner B .south) (cond (beqCorner A .west) true (beqCorner A .east)) false)
    (map (fun o => ⟨o.1, o.2, zero, empty⟩) (output w x.2 A B zero empty 0)) []

/-- A set of numbers as the bits of a number. -/
noncomputable def bitSet (l : List ℕ) : ℕ := List.rec 0 (fun h _ r => Nat.lor (2 ^ h) r) l

/-- Whether a number is in a set given by bits. -/
noncomputable def inBitSet (s a : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s a) 1) 1

/-- One more crossing below a word, looking only at the generators that can be reached. -/
noncomputable def push (w : ℕ) (upA upB : List Bool) (G : List Gen) (above : List ℕ) (x : Cross)
    (X : Tab) : Tab :=
  let corner := fun g : Gen => nth Corner.north g.corners 0
  let ends := List.zip (numbers G.length 0) (List.zip above G)
  map (fun p : ℕ × ℕ × Gen =>
    let g := p.2.2
    let a := p.2.1
    let row := rowAt X a
    let reach := bitSet (a :: bind (fun t : ℕ × Data => t.1 :: map (fun u : ℕ × Data => u.1)
      (rowAt X t.1)) row)
    bind (fun q : ℕ × ℕ × Gen =>
      let jh := q.2.1
      cond (inBitSet reach jh)
        (let h := q.2.2
        map (fun d => (q.1, d)) (filter (fun d => survives w upA upB g h d)
          (append (cond (Nat.beq a jh) (crossNone w x (corner g) (corner h)) [])
            (bind (fun t : ℕ × Data =>
              append (cond (Nat.beq t.1 jh) (crossOne w x (corner g) (corner h) t.2) [])
                (bind (fun u : ℕ × Data =>
                  cond (Nat.beq u.1 jh) (crossTwo w x (corner g) (corner h) t.2 u.2) [])
                  (rowAt X t.1))) row))))
        []) ends) ends

/-- The numbers of the generators above. -/
noncomputable def aboveOf (G₀ G : List Gen) : List ℕ :=
  map (fun g => List.rec 0 (fun h _ r =>
    cond (cond (beqList beqCorner h.corners g.corners.tail) (beqList beqBool h.top g.top) false) 0
      (r + 1)) G₀) G

/-- The data of the shift at a point. -/
noncomputable def shiftData (w t : ℕ) : Data :=
  let one := map (fun s => cond (Nat.beq (s + 1) t) 1 0) (numbers w 0)
  let none := map (fun _ => false) (numbers w 0)
  ⟨one, none, one, none⟩

/-- The data of the double at a point. -/
noncomputable def doubleData (w t : ℕ) (up : Bool) : Data :=
  let two := map (fun s => cond (Nat.beq (s + 1) t) 2 0) (numbers w 0)
  let none := map (fun _ => false) (numbers w 0)
  let pt := map (fun s => Nat.beq (s + 1) t) (numbers w 0)
  cond up ⟨two, pt, two, none⟩ ⟨two, none, two, pt⟩

/-- The letters of a window with their partners. -/
noncomputable def letterTab (w : ℕ) (up : List Bool) : Tab :=
  let G := gensOf w []
  let upB := map (fun b => !b) up
  let ends := List.zip (numbers G.length 0) G
  map (fun p : ℕ × Gen => bind (fun s => bind (fun q : ℕ × Gen =>
      map (fun d => (q.1, d)) (filter (fun d => survives w up upB p.2 q.2 d)
        [shiftData w (s + 1), doubleData w (s + 1) (genAt up (s + 1))])) ends)
    (numbers w 0)) ends

/-- The matrix of a word of crossings. -/
noncomputable def crossTab (w : ℕ) (up : List Bool) : List Cross → Tab
  | [] => letterTab w up
  | x :: st => push w (upBelowAll w (x :: st) up) (map (fun b => !b) up) (gensOf w (x :: st))
      (aboveOf (gensOf w st) (gensOf w (x :: st))) x (crossTab w up st)

/-- The data of a listed term. -/
noncomputable def entryData (w : ℕ) (e : Entry) : Data :=
  ⟨e.2.2.1, map (fun _ => false) (numbers w 0), e.2.2.2.1,
    map (fun s => List.rec false (fun h _ r => cond (Nat.beq h (s + 1)) true r) e.2.2.2.2)
      (numbers w 0)⟩

/-- Whether a point is stuck, looking at the weight first. -/
noncomputable def stuckAt (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) (t : ℕ) :
    Bool :=
  cond (Nat.ble 2 (wtAt T t)) (cond (genAt up t) (isStuckAt w up x y T J t) false) false

/-- The listed terms that survive and have no stuck point. -/
noncomputable def selectTab (w : ℕ) (upA upB : List Bool) (G H : List Gen) (L : List Entry) :
    Tab :=
  map (fun i => bind (fun e : Entry =>
    cond (Nat.beq e.1 i)
      (let g := genNum G i
      let h := genNum H e.2.1
      let d := entryData w e
      cond (cond (Nat.blt e.2.1 H.length) (cond (survives w upA upB g h d)
          (all (fun s => !stuckAt w upB (complBits w g.top) (complBits w h.top) d.wt' d.gens' (s + 1))
            (numbers w 0)) false) false)
        [(e.2.1, d)] [])
      []) L) (numbers G.length 0)

/-- The products of two matrices in a row, surviving or not. -/
noncomputable def mulRow (w : ℕ) (X Y : Tab) (i : ℕ) : List (ℕ × Data) :=
  bind (fun t : ℕ × Data => bind (fun u : ℕ × Data =>
    cond (cond (disjointGens w t.2.gens u.2.gens) (disjointGens w t.2.gens' u.2.gens') false)
      [(u.1, ⟨addWt w t.2.wt u.2.wt, unionGens w t.2.gens u.2.gens, addWt w t.2.wt' u.2.wt',
        unionGens w t.2.gens' u.2.gens'⟩)] []) (rowAt Y t.1)) (rowAt X i)

/-- The differentials in a row, surviving or not. -/
noncomputable def diffRow (w : ℕ) (X : Tab) (i : ℕ) : List (ℕ × Data) :=
  bind (fun t : ℕ × Data => bind (fun s =>
    let off := fun J : List Bool =>
      map (fun r => cond (Nat.beq r s) false (nth false J r)) (numbers w 0)
    map (fun d => (t.1, d))
      (append (cond (nth false t.2.gens s) [{ t.2 with gens := off t.2.gens }] [])
        (cond (nth false t.2.gens' s) [{ t.2 with gens' := off t.2.gens' }] [])))
    (numbers w 0)) (rowAt X i)

/-- A term of the identity. -/
noncomputable def idTerm (w i : ℕ) : ℕ × Data :=
  let zero := map (fun _ => 0) (numbers w 0)
  let none := map (fun _ => false) (numbers w 0)
  (i, ⟨zero, none, zero, none⟩)

/-- Adding a term modulo two. -/
noncomputable def toggle (t : ℕ × Data) (l : List (ℕ × Data)) : List (ℕ × Data) :=
  cond (List.rec false (fun h _ r => cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) true r) l)
    (List.rec [] (fun h s r => cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) s (h :: r)) l)
    (t :: l)

/-- The terms with odd multiplicity. -/
noncomputable def reduceRow (l : List (ℕ × Data)) : List (ℕ × Data) :=
  List.rec [] (fun h _ r => toggle h r) l

/-- Whether rows vanish modulo two among the surviving terms. -/
noncomputable def vanishes (w : ℕ) (upA upB : List Bool) (G H : List Gen)
    (row : ℕ → List (ℕ × Data)) : Bool :=
  all (fun i => all (fun t : ℕ × Data => !survives w upA upB (genNum G i) (genNum H t.1) t.2)
    (reduceRow (row i))) (numbers G.length 0)

/-- Whether the identity consists of surviving terms. -/
noncomputable def idSurvives (w : ℕ) (upA upB : List Bool) (G : List Gen) : Bool :=
  all (fun i => survives w upA upB (genNum G i) (genNum G i) (idTerm w i).2) (numbers G.length 0)

/-- The five equations of a certificate. -/
noncomputable def certifies (w : ℕ) (upA upB : List Bool) (G H : List Gen) (C D f a b c e : Tab) :
    Bool :=
  let M := mulRow w
  let d := diffRow w
  cond (idSurvives w upA upB G) (cond (idSurvives w upA upB H)
  (cond (vanishes w upA upB G H fun i => append (d f i) (append (M C f i) (M f D i)))
  (cond (vanishes w upA upB G G fun i => append (d a i)
    (idTerm w i :: append (append (M C a i) (M f c i)) (M a C i)))
  (cond (vanishes w upA upB G H fun i => append (d b i)
    (append (append (M C b i) (M f e i)) (append (M a f i) (M b D i))))
  (cond (vanishes w upA upB H G fun i => append (d c i) (append (M D c i) (M c C i)))
  (vanishes w upA upB H H fun i => append (d e i)
    (idTerm w i :: append (M D e i) (append (M c f i) (M e D i))))
  false) false) false) false) false) false

end BorderedKnot.DDWindow.Kernel
