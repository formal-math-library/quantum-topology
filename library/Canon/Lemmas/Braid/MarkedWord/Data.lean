/-
The contacts of a marked braid word and the Gauss word of its closure.
-/
import Canon.Lemmas.Braid.MarkedWord.Moves
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Contacts of a marked braid word

Follow the strands of a marked braid word and name each strand by the slot in which it starts the
word. A marked letter is a *contact* between two strands; the word is determined, up to the
local relations, by the list of its contacts and its permutation. Running along the closed
strand, turn after turn, the marks of the contacts met spell the Gauss word of the chord diagram
of the closure.

## Main definitions

* `Braid.MarkedWord.Data n k`: a list of contacts between `n` slots with marks in `Fin k`, and a
  permutation of the slots.
* `Braid.MarkedWord.ev`: the contacts and the permutation of a marked word.
* `Braid.MarkedWord.Data.gauss`: the Gauss word read along the closed strand.
* `Braid.MarkedWord.Data.relabel`, `Data.stab`, `Data.rename`: renaming the slots, adding a slot,
  renumbering the marks.
-/

namespace Braid

namespace MarkedWord

variable {n m k : ℕ}

/-- The left slot of the generator `i`. -/
def left (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

/-- The right slot of the generator `i`. -/
def right (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩

/-- A contact `(j, a, b)` with its two slots renamed by `h`. -/
def relabelC (h : Fin n → Fin m) (c : Fin k × Fin n × Fin n) : Fin k × Fin m × Fin m :=
  (c.1, h c.2.1, h c.2.2)

/-- The contacts of a marked word, in the order of the word: the contact `(j, a, b)` says that
the letter with the mark `j` is met by the strands that start the word in the slots `a` (at the
left position of the letter) and `b` (at its right position). -/
def contacts : MarkedWord n k → List (Fin k × Fin n × Fin n)
  | [] => []
  | (i, Sum.inl _) :: w => (contacts w).map (relabelC (BraidGroup.adjSwap n i))
  | (i, Sum.inr j) :: w =>
      (j, left i, right i) :: (contacts w).map (relabelC (BraidGroup.adjSwap n i))

/-- The empty word has no contacts. -/
theorem contacts_nil : contacts ([] : MarkedWord n k) = [] := by
  rw [contacts]

/-- A list of contacts between `n` slots, with marks in `Fin k`, and a permutation of the
slots. -/
structure Data (n k : ℕ) where
  /-- The contacts `(j, a, b)`: the mark `j` between the strands of the slots `a` and `b`. -/
  contacts : List (Fin k × Fin n × Fin n)
  /-- The slot in which a strand ends the turn that it starts in a given slot. -/
  perm : Equiv.Perm (Fin n)

/-- The contacts and the permutation of a marked word. -/
def ev (w : MarkedWord n k) : Data n k :=
  ⟨contacts w, w.perm⟩

/-- The permutation of `n + 1` slots that acts as `p` on the first `n` and fixes the last. -/
def upPerm (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  p.viaFintypeEmbedding Fin.castSuccEmb

namespace Data

/-- The marks met during one turn by the strand that starts the turn in the slot `x`. -/
def turnMarks (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) : List (Fin k) :=
  (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst

/-- The Gauss word: the marks met, turn after turn, by the strand that starts in the slot
`k₀`. -/
def gauss (d : Data n k) (k₀ : Fin n) : List (Fin k) :=
  (List.range n).flatMap fun τ => turnMarks d.contacts ((d.perm ^ τ) k₀)

/-- The slots renamed by the permutation `h`. -/
def relabel (d : Data n k) (h : Equiv.Perm (Fin n)) : Data n k :=
  ⟨d.contacts.map (relabelC h), h * d.perm * h⁻¹⟩

/-- One more slot, the last one, without contacts, which comes in the cycle just before the slot
`a`. -/
def stab (d : Data n k) (a : Fin n) : Data (n + 1) k :=
  ⟨d.contacts.map (relabelC Fin.castSucc), Equiv.swap a.castSucc (Fin.last n) * upPerm d.perm⟩

/-- The marks renumbered by `σ`. -/
def rename (d : Data n k) (σ : Fin k → Fin k) : Data n k :=
  ⟨d.contacts.map fun c => (σ c.1, c.2), d.perm⟩

/-- The contacts join different slots, every mark has exactly one contact, and the slots form
one cycle through `k₀`. -/
structure Valid (d : Data n k) (k₀ : Fin n) : Prop where
  ne : ∀ c ∈ d.contacts, c.2.1 ≠ c.2.2
  marks : ∀ j : Fin k, (d.contacts.map Prod.fst).count j = 1
  cycle : ∀ s, d.perm.SameCycle k₀ s

/-- Every slot has exactly one contact; or there is one slot and no contact. -/
def IsSplit (d : Data n k) : Prop :=
  (∀ x : Fin n, (turnMarks d.contacts x).length = 1) ∨ (n = 1 ∧ d.contacts = [])

/-- An equivalence relation on the lists of contacts with a permutation, on any numbers of
slots, that is closed under the six moves: renaming the slots; moving the first contact to the
end of the list; exchanging two neighbouring contacts between disjoint pairs of slots; exchanging
the two slots of a contact; adding a slot without contacts; renumbering the marks. -/
structure IsMoveClosed (R : (Σ n, Data n k) → (Σ n, Data n k) → Prop) : Prop where
  equiv : Equivalence R
  relabel : ∀ {n : ℕ} (d : Data n k) (h : Equiv.Perm (Fin n)), R ⟨n, d⟩ ⟨n, d.relabel h⟩
  rot : ∀ {n : ℕ} (c : Fin k × Fin n × Fin n) (cs : List (Fin k × Fin n × Fin n))
    (p : Equiv.Perm (Fin n)), R ⟨n, ⟨c :: cs, p⟩⟩ ⟨n, ⟨cs ++ [relabelC p.symm c], p⟩⟩
  swap : ∀ {n : ℕ} (l₁ l₂ : List (Fin k × Fin n × Fin n)) (c c' : Fin k × Fin n × Fin n)
    (p : Equiv.Perm (Fin n)), c.2.1 ≠ c'.2.1 → c.2.1 ≠ c'.2.2 → c.2.2 ≠ c'.2.1 →
    c.2.2 ≠ c'.2.2 → R ⟨n, ⟨l₁ ++ c :: c' :: l₂, p⟩⟩ ⟨n, ⟨l₁ ++ c' :: c :: l₂, p⟩⟩
  flip : ∀ {n : ℕ} (l₁ l₂ : List (Fin k × Fin n × Fin n)) (j : Fin k) (a b : Fin n)
    (p : Equiv.Perm (Fin n)),
    R ⟨n, ⟨l₁ ++ (j, a, b) :: l₂, p⟩⟩ ⟨n, ⟨l₁ ++ (j, b, a) :: l₂, p⟩⟩
  stab : ∀ {n : ℕ} (d : Data n k) (a : Fin n), R ⟨n, d⟩ ⟨n + 1, d.stab a⟩
  rename : ∀ {n : ℕ} (d : Data n k) (σ : Equiv.Perm (Fin k)), R ⟨n, d⟩ ⟨n, d.rename σ⟩

end Data

end MarkedWord

end Braid
