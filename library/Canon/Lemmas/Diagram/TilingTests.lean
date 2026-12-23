/-
Tests for the cases of a search through tilings.
-/
import Batteries.Data.List.Basic
import Canon.Lemmas.Diagram.FourEndShapes
import Canon.Lemmas.Diagram.TilingWalk

/-!
# Tests for the cases of a search through tilings

In each case of a search through the tilings of a diagram some parts with four ends are known, but
not how many crossings they have.  A list of alternatives settles the case if one of them holds for
all sizes of the parts:

* known parts can be added to the part `0`, one after the other, or all at once in a given shape;
* a closed curve runs outside the part `0`, so that the diagram is not one of a knot;
* few arcs lead out of parts that have many crossings together.

Sizes are only distinguished where they matter: the number `E` has the sizes that have been asked
for as digits, and all the other parts have `x` crossings more than there are parts.

All functions here are made for quick evaluation by the kernel.  Parts are given by their places in
the list `P` of their codes and ends.

## Main definition

* `RefinedNotions.TilingSearch.leaf`: the test.
-/

namespace RefinedNotions.TilingSearch

/-- The digit of `E` to the base `16` at the place `v`. -/
def digit (E v : ℕ) : ℕ := Nat.land (Nat.shiftRight E (Nat.mul 4 v)) 15

/-- Goes through the sizes of the part at the place `v`, if its size is not a digit of `E`.  It has
at most `c` crossings more than one, and all parts whose sizes are not known have `x` crossings more
than there are parts. -/
def ask (c v E x : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  (digit E v).rec
    ((Nat.succ ((Nat.ble x c).rec c x)).rec true fun i h =>
      (f (Nat.succ i) (Nat.lor E (Nat.shiftLeft (Nat.succ i) (Nat.mul 4 v))) (Nat.sub x i)).rec
        false h)
    fun s _ => f (Nat.succ s) E x

/-- Whether the parts at some places have given numbers of crossings, and `f` holds.  If they have
others, then `g` decides. -/
def exactly (c : ℕ) (g f : ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  l.rec f fun a _ h E x => ask c a.1 E x fun s E x => (Nat.beq s a.2).rec (g E x) (h E x)

/-- Whether some parts have more than `r` crossings together.  If not, then `g` decides. -/
def exceeds (c : ℕ) (g : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  l.rec (fun _ => g) fun v _ h r E x => ask c v E x fun s E x =>
    (Nat.ble s r).rec true (h (Nat.sub r s) E x)

/-- The number of the known parts. -/
def count (P : List (ℕ × List ℕ)) : ℕ := P.rec 0 fun _ _ h => Nat.succ h

/-- Whether more crossings are left than the parts whose sizes are not known can have. -/
def tooMany (M c k E x : ℕ) : Bool :=
  (Nat.ble x (Nat.mul c (k.rec M fun i h => (digit E i).rec h fun _ _ => Nat.pred h))).rec true
    false

/-- Known parts are added to a part with the code `A`, one after the other, so that at most eight
arcs lead out each time, until `r` crossings have been added.  The binary digits of `q`, five at a
time, are the places of the parts, and the binary digits of `m` are the places of the parts that
have been added.  The next part may have `s` crossings if `ok r s` holds. -/
def chain (ok : ℕ → ℕ → Bool) (c : ℕ) (P : List (ℕ × List ℕ)) (g : ℕ → ℕ → Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  n.rec (fun _ _ _ _ E x => g E x) fun _ h A m r q E x =>
    (P.drop (Nat.land q 31)).rec false fun e _ _ =>
      (Nat.beq (Nat.land (Nat.shiftRight m (Nat.land q 31)) 1) 0).rec false
        ((Nat.ble (Nat.mod (Nat.xor A e.1) 127) 8).rec false
          (ask c (Nat.land q 31) E x fun s E x => (ok r s).rec (g E x)
            ((Nat.ble r s).rec (h (Nat.xor A e.1) (Nat.lor m (Nat.shiftLeft 1 (Nat.land q 31)))
              (Nat.sub r s) (Nat.div q 32) E x) true)))

/-- The parts with the binary digits `q`: the exclusive disjunction of their codes and their
places. -/
def gather (f : ℕ → List ℕ → Bool) (P : List (ℕ × List ℕ)) : ℕ → ℕ → ℕ → List ℕ → Bool :=
  P.rec (fun _ _ A l => f A l) fun e _ h i q A l => (Nat.beq (Nat.land q 1) 0).rec
    (h (Nat.succ i) (Nat.div q 2) (Nat.xor A e.1) (i :: l)) (h (Nat.succ i) (Nat.div q 2) A l)

/-- Of four things the first and the third one, the second and the fourth one, or all of them. -/
def pass {α : Type*} (q : ℕ) (l : List α) : List α :=
  (Nat.beq (Nat.land q 1) 0).rec (l.take 1) [] ++ ((Nat.beq (Nat.land q 2) 0).rec
    ((l.drop 1).take 1) [] ++ ((Nat.beq (Nat.land q 1) 0).rec ((l.drop 2).take 1) [] ++
      (Nat.beq (Nat.land q 2) 0).rec (l.drop 3) []))

/-- Two or four things from each list, as the binary digits of `q` say. -/
def passes {α : Type*} (L : List (List α)) : ℕ → List α :=
  L.rec (fun _ => []) fun l _ h q => pass q l ++ h (Nat.div q 4)

/-- The places from which two of four things are taken. -/
def halves (n : ℕ) : ℕ → ℕ → List (ℕ × ℕ) :=
  n.rec (fun _ _ => []) fun _ h i q => (Nat.beq (Nat.land (Nat.succ (Nat.land q 3)) 2) 0).rec
    ((i, 1) :: h (Nat.succ i) (Nat.div q 4)) (h (Nat.succ i) (Nat.div q 4))

/-- Whether parts with the codes `C`, one after the other, are joined as `F` says, so that there are
at most `e` ends each time. -/
def fits (e : ℕ) (F : List (List ℕ × ℕ)) (C : List ℕ) : Bool :=
  (List.range F.length).all fun i => Nat.ble (Nat.mod ((C.take (i + 2)).foldl Nat.xor 0) 127) e &&
    (List.range (i + 1)).all fun j => Nat.beq (Nat.add
      (Nat.mod (Nat.xor (C.getD j 0) (C.getD (i + 1) 0)) 127)
        (cond ((F.getD i ([], 0)).1.contains j) 2 0)) (Nat.add (Nat.mod (C.getD j 0) 127) 4)

/-- Whether a part with `s` crossings may be added if `r` crossings are left: first all but two of
them, then at least the last two, by parts with at most two crossings. -/
def mayAdd (r s : ℕ) : Bool :=
  (Nat.ble (Nat.add s 2) r).rec ((Nat.ble r 2).rec false (Nat.ble s 2)) true

/-- The binary digits of `q`, five at a time. -/
def places (n : ℕ) : ℕ → List ℕ :=
  n.rec (fun _ => []) fun _ h q => Nat.land q 31 :: h (Nat.div q 32)

/-- The code of the part `0`, which has six ends. -/
def start : ℕ := 34630287489

/-- An alternative: known parts are added to the part `0`, one after the other. -/
def chainLeaf (N M c : ℕ) (P : List (ℕ × List ℕ)) (h : ℕ → ℕ → ℕ → Bool) (q E x : ℕ) : Bool :=
  (Nat.ble (Nat.add (Nat.land q 15) 3) M).rec false
    (chain mayAdd c P (h (Nat.shiftRight q (Nat.add 4 (Nat.mul 5 (Nat.land q 15))))) (Nat.land q 15)
      start 0 (Nat.sub N 9) (Nat.div q 16) E x)

/-- An alternative: a closed curve runs through known parts. -/
def circleLeaf (c : ℕ) (P : List (ℕ × List ℕ)) (h : ℕ → ℕ → ℕ → Bool) (q E x : ℕ) : Bool :=
  (passes (P.map Prod.snd) q).rec false fun a l _ =>
    (Nat.beq ((a :: l).foldr Nat.xor 0) 0).rec false
      (exactly c (h (Nat.shiftRight q (Nat.mul 2 (count P)))) (fun _ _ => true)
        (halves (count P) 0 q) E x)

/-- An alternative: at most six arcs lead out of parts that have more than `b` crossings. -/
def boundLeaf (M b c : ℕ) (P : List (ℕ × List ℕ)) (h : ℕ → ℕ → ℕ → Bool) (q E x : ℕ) : Bool :=
  gather (fun A l => (Nat.ble (Nat.mod A 127) 6).rec false ((Nat.ble M l.length).rec
    (exceeds c (h (Nat.shiftRight q (count P))) l b E x) false)) P 0 q 0 []

/-- The codes of the part `0` and of known parts. -/
def codes (P : List (ℕ × List ℕ)) (l : List ℕ) : List ℕ :=
  start :: l.map fun v => (P.getD v (0, [])).1

/-- An alternative: the known parts at the places `l` have the shape `F`, and then at most `n`
further ones are added. -/
def shapeLeaf (N M b c : ℕ) (P : List (ℕ × List ℕ)) (g : ℕ → ℕ → Bool) (F : List (List ℕ × ℕ))
    (l : List ℕ) (n q E x : ℕ) : Bool :=
  Nat.ble (Nat.add F.length (Nat.add n 3)) M && (l.all fun v => Nat.ble (Nat.succ v) (count P)) &&
    Nat.ble (Nat.add (F.map Prod.snd).sum 9) N && Nat.ble N (Nat.add (F.map Prod.snd).sum 11) &&
      Nat.ble (Nat.mod ((codes P l).foldl Nat.xor 0) 127) 8 &&
        fits ((Nat.ble (Nat.succ (Nat.add F.length b)) M).rec 8 10) F (codes P l) &&
          exactly c g (fun E x => (Nat.sub N (Nat.add (F.map Prod.snd).sum 9)).rec true fun r _ =>
            chain mayAdd c P g n ((codes P l).foldl Nat.xor 0)
              (l.foldr (fun v m => Nat.lor m (Nat.shiftLeft 1 v)) 0) (Nat.succ r) q E x)
            (l.zip (F.map Prod.snd)) E x

/-- An alternative: a shape.  The binary digits of `q` are the places of its parts, the number of
the further ones and their places. -/
def shapeLeaves (N M b c : ℕ) (P : List (ℕ × List ℕ)) (h : ℕ → ℕ → ℕ → Bool)
    (F : List (List ℕ × ℕ)) (q : ℕ) : ℕ → ℕ → Bool :=
  (fun q' => shapeLeaf N M b c P (h (Nat.shiftRight q' (Nat.add 2 (Nat.mul 5 (Nat.land q' 3))))) F
    (places F.length q) (Nat.land q' 3) (Nat.div q' 4)) (Nat.shiftRight q (Nat.mul 5 F.length))

/-- The first `n` alternatives with the binary digits `q`, one of which must hold for all sizes of
the parts. -/
def alternatives (N M b : ℕ) (P : List (ℕ × List ℕ)) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  n.rec (fun _ => tooMany M (Nat.sub b 2) (count P)) fun _ h q => (Nat.land q 3).rec
    (chainLeaf N M (Nat.sub b 2) P h (Nat.div q 4)) fun k _ => k.rec
      (circleLeaf (Nat.sub b 2) P h (Nat.div q 4)) fun k _ => k.rec
        (shapeLeaves N M b (Nat.sub b 2) P h (shapes.getD (Nat.land (Nat.div q 4) 31) [])
          (Nat.div q 128)) fun _ _ => boundLeaf M b (Nat.sub b 2) P h (Nat.div q 4)

/-- Of two numbers with as many digits to the base `16` the one with the larger first digit is
larger. -/
def weigh (l : List ℕ) : ℕ := l.rec (fun z => z) (fun a _ h z => h (Nat.add (Nat.mul 16 z) a)) 0

/-- The code of the known part at the end `i` of the part `0`. -/
def codeAt (P : List (ℕ × List ℕ)) (i : ℕ) : ℕ :=
  P.rec 0 fun e _ h => (Nat.beq (Nat.land (Nat.shiftRight e.1 (Nat.mul 7 i)) 1) 0).rec e.1 h

/-- The numbers of arcs that lead out of two parts that follow each other round the part `0`, from
the codes of the known parts. -/
def ringCode (e : ℕ) (P : List (ℕ × List ℕ)) : List ℕ :=
  List.zipWith (fun x y => Nat.mod (Nat.xor x y) 127) ((List.range e).map (codeAt P))
    (((List.range e).map (codeAt P)).rotate 1)

/-- The numbers round the part `0` are larger if they are read from its end `r` on. -/
def turnLeaf (P : List (ℕ × List ℕ)) (r : ℕ) : Bool :=
  ((List.range 6).all fun i => (Nat.beq (codeAt P i) 0).rec true false) &&
    Nat.ble (Nat.succ (weigh (ringCode 6 P))) (weigh ((ringCode 6 P).rotate r))

/-- What is tested in each case, where `N` crossings lie outside the part `0`: one of some
alternatives holds, or the case is a picture of another one. -/
def leaf (N M b : ℕ) (P : List (ℕ × List ℕ)) (q : ℕ) : Bool :=
  (Nat.land q 1).rec (alternatives N M b P (Nat.land (Nat.div q 2) 15) (Nat.div q 32) 0
    (Nat.sub N M)) fun _ _ => turnLeaf P (Nat.land (Nat.div q 2) 7)

/-- The bound for `n` or more parts: more than two arcs lead out of them, from two parts on more
than four, and from `b + 1` on more than six. -/
def bound (b n : ℕ) : ℕ := (Nat.ble n b).rec 6 ((Nat.ble n 1).rec 4 2)

/-- The search through the cases with `N` crossings in `M` parts outside the part `0`, up to the
states `X`. -/
def search (N M b : ℕ) (X : List (List (List ℕ) × List (List ℕ))) (p : List ℕ) : Bool :=
  run (bound (min b (M - 2))) M 6 (resume X (leaf N M b)) [] [List.range 6] p

/-- The search from one of these states on. -/
def searchFrom (N M b : ℕ) (x : List (List ℕ) × List (List ℕ)) (p : List ℕ) : Bool :=
  run (bound (min b (M - 2))) M 6 (fun P _ => leaf N M b P) x.1 x.2 p

end RefinedNotions.TilingSearch
