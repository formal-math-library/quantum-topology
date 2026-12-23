/-
Moves between braid words with marked letters.
-/
import Canon.Lemmas.Braid.MarkedWord

/-!
# Moves between marked braid words

The closures of two braid words are isotopic when the words are joined by braid relations,
conjugations and stabilisations. This file lists the corresponding moves for words with marked
letters, together with the change of sign of a letter without a mark (a crossing change, which
does not alter the alternating sum of a Vassiliev invariant of order at most the number of marks
over the braid words of the marked word).

## Main definitions

* `Braid.MarkedWord.Rel`: the local relations.
* `Braid.MarkedWord.LocStep`: a local relation applied inside a word.
* `Braid.MarkedWord.lift`, `Braid.MarkedWord.rename`: one more strand; renumbering the marks.
* `Braid.MarkedWord.Step`: a local relation, a rotation, a stabilisation or a renumbering.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The local relations between marked braid words on `n` strands with `k` marks: the change of
sign of a letter without a mark; the cancellation of a generator against its inverse; the
commutation of two letters, marked or not, whose generators are not neighbours; the braid
relation, in which the first letter may carry any sign or a mark; and the commutation of a marked
letter with a letter of the same generator. -/
inductive Rel (n k : ℕ) : MarkedWord n k → MarkedWord n k → Prop
  | flip (i : Fin (n - 1)) (b : Bool) : Rel n k [(i, Sum.inl b)] [(i, Sum.inl !b)]
  | cancel (i : Fin (n - 1)) : Rel n k [(i, Sum.inl true), (i, Sum.inl false)] []
  | far (i j : Fin (n - 1)) (x y : Bool ⊕ Fin k) (h : i.val + 2 ≤ j.val) :
      Rel n k [(i, x), (j, y)] [(j, y), (i, x)]
  | braid (i j : Fin (n - 1)) (x : Bool ⊕ Fin k) (h : i.val + 1 = j.val) :
      Rel n k [(i, x), (j, Sum.inl true), (i, Sum.inl true)]
        [(j, Sum.inl true), (i, Sum.inl true), (j, x)]
  | same (i : Fin (n - 1)) (b : Bool) (j : Fin k) :
      Rel n k [(i, Sum.inr j), (i, Sum.inl b)] [(i, Sum.inl b), (i, Sum.inr j)]

/-- One local relation applied inside a word. -/
def LocStep (a b : MarkedWord n k) : Prop :=
  ∃ (u v x y : MarkedWord n k), Rel n k x y ∧ a = u ++ x ++ v ∧ b = u ++ y ++ v

/-- The same word on one more strand, the new strand being the last one. -/
def lift (w : MarkedWord n k) : MarkedWord (n + 1) k :=
  w.map fun l => (⟨l.1.val, by have := l.1.isLt; omega⟩, l.2)

/-- The word in which the mark `j` is replaced by the mark `σ j`. -/
def rename (σ : Fin k → Fin k) (w : MarkedWord n k) : MarkedWord n k :=
  w.map fun l => (l.1, Sum.map id σ l.2)

/-- One move between marked braid words, on any numbers of strands: a local relation inside the
word; the rotation of the word, which moves its first letter to the end; the stabilisation, which
adds a strand and, at the end of the word, a crossing of either sign between the last old strand
and the new one; and a renumbering of the marks. -/
inductive Step (k : ℕ) : (Σ n, MarkedWord n k) → (Σ n, MarkedWord n k) → Prop
  | loc {n : ℕ} {a b : MarkedWord n k} (h : LocStep a b) : Step k ⟨n, a⟩ ⟨n, b⟩
  | rot {n : ℕ} (a : Fin (n - 1) × (Bool ⊕ Fin k)) (u : MarkedWord n k) :
      Step k ⟨n, a :: u⟩ ⟨n, u ++ [a]⟩
  | stab {n : ℕ} (hn : 0 < n) (u : MarkedWord n k) (b : Bool) :
      Step k ⟨n, u⟩ ⟨n + 1, u.lift ++ [(⟨n - 1, by omega⟩, Sum.inl b)]⟩
  | rename {n : ℕ} (σ : Equiv.Perm (Fin k)) (u : MarkedWord n k) :
      Step k ⟨n, u⟩ ⟨n, u.rename σ⟩

/-- A marked word whose closure is a singular knot with one double point for every mark: every
mark is carried by exactly one letter, and the strands form one cycle. -/
def IsKnotWord (x : Σ n, MarkedWord n k) : Prop :=
  x.2.IsMarked ∧ ∃ k₀ : Fin x.1, ∀ s, x.2.perm.SameCycle k₀ s

end MarkedWord

end Braid
