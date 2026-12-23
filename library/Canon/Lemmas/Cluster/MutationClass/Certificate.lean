import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Logic.Basic

/-!
# Certificates for sets of quivers closed under mutation

A quiver on at most `16` vertices without loops and oriented two-cycles is stored as a natural
number whose base `1024` digits are its arcs. A finite set of quivers is stored in a binary trie.
This file gives the Boolean test that a certificate shows such a set to be closed under mutation,
up to relabelling of the vertices and reversal of all arrows. The functions are written with
recursors and the primitive operations on natural numbers, so that the kernel evaluates them
quickly.

## Main definitions

* `Cluster.MutationClass.checkQuiver`: the test of the mutations of one quiver.
* `Cluster.MutationClass.checkTrie`: the test of all quivers of a part of a trie.
-/

namespace Cluster.MutationClass

/-- An arc with its multiplicity: tail, head, number of parallel arrows. -/
abbrev Arc := ℕ × ℕ × ℕ

/-- The arcs coded by the base `1024` digits of `c`, at most `fuel` many of them: the lowest two
bits of a digit are the multiplicity, the next four the tail and the last four the head. -/
noncomputable def arcs (fuel : ℕ) : ℕ → List Arc :=
  Nat.rec (fun _ => []) (fun _ r c => bif c.beq 0 then []
    else ((c.div 4).mod 16, (c.div 64).mod 16, c.mod 4) :: r (c.div 1024)) fuel

/-- A finite family of numbers indexed by binary words. -/
inductive Trie where
  | leaf : ℕ → Trie
  | node : Trie → Trie → Trie

/-- The entry of a trie at the word given by the binary digits of an index, lowest first. -/
noncomputable def Trie.get (T : Trie) : ℕ → ℕ :=
  Trie.rec (fun c _ => c)
    (fun _ _ l r i => bif (i.mod 2).beq 0 then l (i.div 2) else r (i.div 2)) T

/-- The total weight of a family of arcs, each placed in the base `1024` digit of its ends. -/
noncomputable def weight (n : ℕ) (l : List Arc) : ℕ :=
  List.rec 0 (fun x _ r => (x.2.2.shiftLeft (Nat.mul 10 ((n.mul x.1).add x.2.1))).add r) l

/-- The arcs with their ends exchanged. -/
noncomputable def rev (l : List Arc) : List Arc :=
  List.rec [] (fun x _ r => (x.2.1, x.1, x.2.2) :: r) l

/-- The image of a vertex under the map coded by the base `16` digits of `τ`. -/
def act (τ a : ℕ) : ℕ := (τ.shiftRight (Nat.mul 4 a)).mod 16

/-- The arcs moved by the map coded by `τ`. -/
noncomputable def move (τ : ℕ) (l : List Arc) : List Arc :=
  List.rec [] (fun x _ r => (act τ x.1, act τ x.2.1, x.2.2) :: r) l

/-- The arcs `i → j` made by an arc `i → k` of multiplicity `p` and the arcs of `all` leaving
`k`, put in front of `acc`. -/
noncomputable def through (i p k : ℕ) (all acc : List Arc) : List Arc :=
  List.rec acc (fun x _ r => bif x.1.beq k then (i, x.2.1, p.mul x.2.2) :: r else r) all

/-- The arcs that a mutation at `k` adds to those of `all`, computed from the part `l`. -/
noncomputable def delta (k : ℕ) (all l : List Arc) : List Arc :=
  List.rec [] (fun x _ r =>
    bif x.2.1.beq k then (k, x.1, Nat.mul 2 x.2.2) :: through x.1 x.2.2 k all r
    else bif x.1.beq k then (x.2.1, k, Nat.mul 2 x.2.2) :: r
    else r) l

/-- Evaluates the number `x` before it is handed to `f`. -/
noncomputable def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- The union of the images of the vertices below `m` under the map coded by `τ`, as a mask. -/
noncomputable def mask (τ m : ℕ) : ℕ :=
  Nat.rec 0 (fun i r => Nat.lor (Nat.shiftLeft 1 (act τ i)) r) m

/-- The arcs `D`, added to a quiver of weight `w` with reversed weight `w'`, give the quiver `Q`
moved by the bijection coded by `τ`, or its opposite if the lowest bit of `σ` is set. -/
noncomputable def checkImage (n w w' : ℕ) (D : List Arc) (σ τ : ℕ) (Q : List Arc) : Bool :=
  (mask τ n).beq ((Nat.shiftLeft 1 n).sub 1) &&
    bif σ.beq 0 then
      ((w.add (weight n D)).add (weight n (rev (move τ Q)))).beq
        ((w'.add (weight n (rev D))).add (weight n (move τ Q)))
    else
      ((w.add (weight n D)).add (weight n (move τ Q))).beq
        ((w'.add (weight n (rev D))).add (weight n (rev (move τ Q))))

/-- The check at the vertex `k` for the quiver `P` with weights `w`, `w'`, by the digit `d` of
its certificate: the lowest `13` bits of `d` are the index of the mutated quiver, the next one
says whether it is reversed, and the others give the bijection of vertices. -/
noncomputable def checkDigit (n : ℕ) (T : Trie) (P : List Arc) (w w' k d : ℕ) : Bool :=
  force d fun d => force (d.div 16384) fun τ => force (T.get (d.mod 8192)) fun q =>
    checkImage n w w' (delta k P P) ((d.div 8192).mod 2) τ (arcs 32 q)

/-- The checks at the vertices below `k` for the quiver `P`, whose certificate `cert` has a
digit of `56` bits for each vertex. -/
noncomputable def checkSteps (n : ℕ) (T : Trie) (P : List Arc) (w w' cert k : ℕ) : Bool :=
  Nat.rec true
    (fun i r => checkDigit n T P w w' i
      ((cert.shiftRight (Nat.mul 56 i)).mod 72057594037927936) && r) k

/-- No arc of `l` goes from `b` to `a`. -/
noncomputable def noArc (b a : ℕ) (l : List Arc) : Bool :=
  List.rec true (fun x _ r => !(x.1.beq b && x.2.1.beq a) && r) l

/-- The ends of the arcs of `l` are distinct vertices below `n`, and none of them is opposite to
an arc of `all`. -/
noncomputable def wellFormed (n : ℕ) (all l : List Arc) : Bool :=
  List.rec true (fun x _ r =>
    (((Nat.ble x.1.succ n && Nat.ble x.2.1.succ n) && !(x.1.beq x.2.1)) &&
      noArc x.2.1 x.1 all) && r) l

/-- The total multiplicity of the arcs. -/
noncomputable def total (l : List Arc) : ℕ :=
  List.rec 0 (fun x _ r => x.2.2.add r) l

/-- The arcs form a quiver on the vertices below `n` with at most `24` arrows. -/
noncomputable def validArcs (n : ℕ) (P : List Arc) : Bool :=
  wellFormed n P P && Nat.ble (total P) 24

/-- The whole certificate of one quiver. -/
noncomputable def checkQuiver (n : ℕ) (T : Trie) (P : List Arc) (cert : ℕ) : Bool :=
  validArcs n P && force (weight n P) fun w => force (weight n (rev P)) fun w' =>
    checkSteps n T P w w' cert n

/-- The certificates of all quivers of the part `S` of the trie `T`. -/
noncomputable def checkTrie (n : ℕ) (T : Trie) (S : Trie) : Trie → Bool :=
  Trie.rec (fun c S' => Trie.rec (fun cert => checkQuiver n T (arcs 32 c) cert)
      (fun _ _ _ _ => false) S')
    (fun _ _ f g S' => Trie.rec (fun _ => false) (fun l r _ _ => f l && g r) S') S

end Cluster.MutationClass
