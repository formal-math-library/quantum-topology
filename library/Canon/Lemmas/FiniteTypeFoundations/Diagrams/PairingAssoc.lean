import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingWick

/-!
# The pairing is associative

Gluing three diagrams along two sets of colours gives the same result in either order, because
both are the gluing of all legs of the disjoint union along both sets at once.

## Main definitions and results

* `DiagramSpace.blockWeight`: a weight on each of two sets of colours, zero across.
* `DiagramSpace.pairing_pairing`: associativity.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C E F G H S T : Type}

/-- A weight of the pairs in each of two sets of colours, zero for a pair across. -/
def blockWeight (wT : Sym2 T → k) (wS : Sym2 S → k) : Sym2 (T ⊕ S) → k :=
  fun z => rightWeight wS z + rightWeight wT (z.map Sum.swap)

/-- Exchanging the two sets exchanges the two weights. -/
theorem blockWeight_swap (wT : Sym2 T → k) (wS : Sym2 S → k) :
    (fun z => blockWeight wT wS (z.map Sum.swap)) = blockWeight wS wT := by
  funext z
  induction z using Sym2.ind with
  | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp [blockWeight]

/-- **Gluing two sets of colours in turn is gluing both.** -/
theorem wick_wick_block (δ : k) (wS : Sym2 S → k) (wT : Sym2 T → k)
    (x : DiagramSpace k ((C ⊕ T) ⊕ S)) :
    wick δ wT (wick δ wS x) =
      wick δ (blockWeight wT wS) (recolour k (Equiv.sumAssoc C T S) x) :=
  wick_wick δ wS wT _ (fun a b => by simp [blockWeight]) (fun a b => by simp [blockWeight])
    (fun a b => by simp [blockWeight]) x

/-- The colours of the three factors, and of their glued legs, in the pairing of three diagrams
that glues `G` first. -/
def tripleColour₁ : F ⊕ G → (F ⊕ E) ⊕ ((H ⊕ H) ⊕ (G ⊕ G)) :=
  Sum.map Sum.inl fun g => Sum.inr (Sum.inl g)

/-- The colours of the middle factor. -/
def tripleColour₂ : H ⊕ G → (F ⊕ E) ⊕ ((H ⊕ H) ⊕ (G ⊕ G)) :=
  Sum.elim (fun h => Sum.inr (Sum.inl (Sum.inl h))) fun g => Sum.inr (Sum.inr (Sum.inr g))

/-- The colours of the last factor. -/
def tripleColour₃ : E ⊕ H → (F ⊕ E) ⊕ ((H ⊕ H) ⊕ (G ⊕ G)) :=
  Sum.map Sum.inr fun h => Sum.inl (Sum.inr h)

variable (X : DiagramSpace k (F ⊕ G)) (Y : DiagramSpace k (H ⊕ G)) (Z : DiagramSpace k (E ⊕ H))

/-- The pairing of three diagrams that glues `G` first, as one gluing. -/
theorem pairing_pairing_left :
    pairing k F E H (pairing k F H G X Y) Z =
      wick 0 (blockWeight (crossWeight k H) (crossWeight k G))
        (recolour k tripleColour₁ X * recolour k tripleColour₂ Y *
          recolour k tripleColour₃ Z) := by
  rw [pairing_eq_wick, pairing_eq_wick, ← wick_recolour_left, ← wick_mul_inl, wick_wick_block]
  simp only [map_mul, recolour_recolour_apply]
  congr 4 <;>
    first
    | (funext x; rcases x with x | x <;> rfl)
    | exact congrArg (recolour k) (funext fun x => by rcases x with x | x <;> rfl)

/-- The pairing of three diagrams that glues `H` first, as one gluing. -/
theorem pairing_pairing_right :
    pairing k F E G X (recolour k Sum.swap (pairing k G E H (recolour k Sum.swap Y) Z)) =
      wick 0 (blockWeight (crossWeight k H) (crossWeight k G))
        (recolour k tripleColour₁ X * recolour k tripleColour₂ Y *
          recolour k tripleColour₃ Z) := by
  rw [pairing_eq_wick, pairing_eq_wick, recolour_recolour_apply, ← wick_recolour_left,
    mul_comm (recolour k pairingInl X), ← wick_mul_inl, wick_wick_block,
    ← blockWeight_swap (crossWeight k H) (crossWeight k G), ← wick_recolour_right]
  simp only [map_mul, recolour_recolour_apply]
  rw [mul_comm (_ * _) (recolour k _ X), ← mul_assoc]
  congr 4 <;>
    first
    | (funext x; rcases x with x | x <;> rfl)
    | exact congrArg (recolour k) (funext fun x => by rcases x with x | x <;> rfl)

/-- **The pairing is associative.** -/
theorem pairing_pairing :
    pairing k F E H (pairing k F H G X Y) Z =
      pairing k F E G X (recolour k Sum.swap (pairing k G E H (recolour k Sum.swap Y) Z)) :=
  (pairing_pairing_left X Y Z).trans (pairing_pairing_right X Y Z).symm

end DiagramSpace

end FiniteTypeFoundations

end
