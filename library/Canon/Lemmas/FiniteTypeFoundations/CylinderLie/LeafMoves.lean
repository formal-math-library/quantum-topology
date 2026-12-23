/-
Moves of the twists of leaves.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.IteratedDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# Moves of the twists of leaves

`ℓ` bands are followed by the legs of `n` leaves.  Twists are moved by three kinds of moves: a
braid may be replaced by one with the same linking and the same image after the legs are
forgotten; the twists of a strand with both ends of a pair may be inserted, if the pair or the
strand is of legs; a leaf may be split by a new cup between its legs.

## Main definitions

* `FiniteTypeFoundations.PureBraid.twists`, `SameLinking`, `splitPlace`, `splitFraming`.
* `FiniteTypeFoundations.PureBraid.LeafMoves`: sequences of moves, with the cabling of the leaves.

## Main results

* `FiniteTypeFoundations.PureBraid.LeafMoves.isDoublings`: the cabling is a composite of
  doublings.
-/

open Braid Braid.PureBraidGroup

noncomputable section

namespace FiniteTypeFoundations.PureBraid

/-- A product of twists with signs. -/
def twists {N : ℕ} (l : List (Fin N × Fin N × Bool)) : ↥(PureBraidGroup N) :=
  (l.map fun z => if z.2.2 then pureA z.1 z.2.1 else (pureA z.1 z.2.1)⁻¹).prod

/-- Equal linking, and equal images after the strands from `ℓ` on are forgotten. -/
def SameLinking (ℓ : ℕ) {N : ℕ} (x y : ↥(PureBraidGroup N)) : Prop :=
  x⁻¹ * y ∈ pureLCS N 1 ∧
    ∀ r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N),
      (∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) → r x = r y

/-- The pairs of places that may be slid over: given ones, and the legs of each leaf. -/
def IsSlidePair (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u, v) ∈ pairs ∨ ∃ a, u = ℓ + 2 * a ∧ v = u + 1

/-- The places of the strands when the leaf `i` is split: two new ones between its legs. -/
def splitPlace (ℓ : ℕ) {n : ℕ} (i : Fin n) (x : Fin (ℓ + 2 * n)) : Fin (ℓ + 2 * (n + 1)) :=
  ⟨if x.val ≤ ℓ + 2 * i.val then x else x + 2, by have := x.isLt; split_ifs <;> omega⟩

/-- The first piece of a split leaf keeps its framing. -/
def splitFraming {n : ℕ} (i : Fin n) (t : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.insertNth i.succ 0 t

/-- Sequences of moves from one braid of bands and leaves with framings to another, with the
cabling of the leaves and the map of the new leaves onto the old. -/
inductive LeafMoves (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) : ∀ {n n' : ℕ},
    ↥(PureBraidGroup (ℓ + 2 * n)) → (Fin n → ℤ) → ↥(PureBraidGroup (ℓ + 2 * n')) →
      (Fin n' → ℤ) → (↥(PureBraidGroup n) →* ↥(PureBraidGroup n')) → (Fin n' → Fin n) → Prop
  | same {n : ℕ} {x y : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ}
      (h : SameLinking ℓ x y) : LeafMoves ℓ pairs x t y t (MonoidHom.id _) id
  | slide {n : ℕ} {x : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ}
      (u v w : Fin (ℓ + 2 * n)) (e : ℤ) (h : IsSlidePair ℓ pairs u v) (hu : w ≠ u) (hv : w ≠ v)
      (hleg : ℓ ≤ w.val ∨ (ℓ ≤ u.val ∧ ℓ ≤ v.val)) :
      LeafMoves ℓ pairs x t (x * (pureA u w * pureA v w) ^ e) t (MonoidHom.id _) id
  | split {n : ℕ} (l : List (Fin (ℓ + 2 * n) × Fin (ℓ + 2 * n) × Bool)) {t : Fin n → ℤ}
      (i : Fin n) :
      LeafMoves ℓ pairs (twists l) t
        (twists (l.map fun z => (splitPlace ℓ i z.1, splitPlace ℓ i z.2.1, z.2.2)))
        (splitFraming i t) (doubleAt i) i.predAbove
  | trans {n n' n'' : ℕ} {x : ↥(PureBraidGroup (ℓ + 2 * n))}
      {y : ↥(PureBraidGroup (ℓ + 2 * n'))} {z : ↥(PureBraidGroup (ℓ + 2 * n''))}
      {t : Fin n → ℤ} {t' : Fin n' → ℤ} {t'' : Fin n'' → ℤ}
      {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')}
      {ψ' : ↥(PureBraidGroup n') →* ↥(PureBraidGroup n'')} {π : Fin n' → Fin n}
      {π' : Fin n'' → Fin n'} (h : LeafMoves ℓ pairs x t y t' ψ π)
      (h' : LeafMoves ℓ pairs y t' z t'' ψ' π') :
      LeafMoves ℓ pairs x t z t'' (ψ'.comp ψ) (π ∘ π')

/-- **Doublings compose.** -/
theorem IsDoublings.comp {m n p : ℕ} {ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)}
    {ψ' : ↥(PureBraidGroup n) →* ↥(PureBraidGroup p)} {π : Fin n → Fin m} {π' : Fin p → Fin n}
    (h : IsDoublings ψ π) (h' : IsDoublings ψ' π') : IsDoublings (ψ'.comp ψ) (π ∘ π') := by
  induction h' with
  | refl => exact h
  | step _ i ih => exact ih.step i

/-- **The cabling of a sequence of moves is a composite of doublings.** -/
theorem LeafMoves.isDoublings {ℓ : ℕ} {pairs : Set (ℕ × ℕ)} {n n' : ℕ}
    {x : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ} {y : ↥(PureBraidGroup (ℓ + 2 * n'))}
    {t' : Fin n' → ℤ} {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')} {π : Fin n' → Fin n}
    (h : LeafMoves ℓ pairs x t y t' ψ π) : IsDoublings ψ π := by
  induction h with
  | same => exact .refl _
  | slide => exact .refl _
  | split l i => exact (IsDoublings.refl _).step i
  | trans _ _ ih ih' => exact ih.comp ih'

end FiniteTypeFoundations.PureBraid

end
