import Canon.Braid.Basic
import Canon.Lemmas.Braid.PlatMoves.Braid
import Canon.Lemmas.Braid.PlatMoves.Cancel
import Canon.Lemmas.Braid.PlatMoves.Comm
import Canon.Lemmas.Diagram.OrientedMoves

/-!
# Words of the same braid have Reidemeister equivalent plat closures

The plat closure `Braid.platClosure n w` is defined for a word `w` in the generators of the braid
group on `2n` strands and their inverses. This file shows that, up to Reidemeister moves, it
depends only on the braid that the word represents.

Three changes of a word, made anywhere in the word, generate the equality of braids: a letter
followed by its inverse is removed, two far generators are exchanged, and `σ i σ j σ i` with
`j = i + 1` is replaced by `σ j σ i σ j`. The plat closure changes by a second Reidemeister move
(`Braid.platClosure_isOmega2_cancel`), by a relabelling (`Braid.platClosure_iso_comm`) and by a
third Reidemeister move (`Braid.platClosure_isOmega3_braid`).

## Main statements

* `Braid.BraidGroup.wordInvariant_of_context`: a function on braid words that is unchanged by
  the three changes, made anywhere in a word, takes the same value on two words of the same
  braid.
* `Braid.platClosure_reidemeisterEquivalent_of_mk_eq`: two words of the same braid have
  Reidemeister equivalent plat closures.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ} {X : Type*}

/-- **Invariants of braid words, in any context.** Let `cl` be a function on words in the Artin
generators of the braid group on `n` strands and their inverses. Suppose that `cl` is unchanged
when, anywhere in a word, a letter followed by its inverse is removed, two far generators are
exchanged, or three letters `σ i σ j σ i` with `j = i + 1` are replaced by `σ j σ i σ j`. Then
`cl` takes the same value on any two words that represent the same braid. -/
theorem wordInvariant_of_context (cl : List (Fin (n - 1) × Bool) → X)
    (red : ∀ (u v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool),
      cl (u ++ (i, b) :: (i, !b) :: v) = cl (u ++ v))
    (comm : ∀ (u v : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      cl (u ++ (i, true) :: (j, true) :: v) = cl (u ++ (j, true) :: (i, true) :: v))
    (braid : ∀ (u v : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1)), i.val + 1 = j.val →
      cl (u ++ (i, true) :: (j, true) :: (i, true) :: v) =
        cl (u ++ (j, true) :: (i, true) :: (j, true) :: v))
    {w w' : List (Fin (n - 1) × Bool)}
    (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) : cl w = cl w' := by
  -- the function induced on the free group
  let L : FreeGroup (Fin (n - 1)) → X := Quot.lift cl fun _ _ hs => by
    cases hs with
    | @not u v x b => exact red u v x b
  have hL : ∀ u, L (FreeGroup.mk u) = cl u := fun _ => rfl
  -- the elements that may be removed anywhere
  let K : Subgroup (FreeGroup (Fin (n - 1))) :=
    { carrier := {g | ∀ a b, L (a * g * b) = L (a * b)}
      mul_mem' := fun {g g'} hg hg' a b => by
        have h1 := hg' (a * g) b
        have h2 := hg a b
        rw [← mul_assoc]
        exact h1.trans h2
      one_mem' := fun a b => by rw [mul_one]
      inv_mem' := fun {g} hg a b => by
        have h1 := hg (a * g⁻¹) b
        rw [inv_mul_cancel_right] at h1
        exact h1.symm }
  have hK : ∀ g, g ∈ K ↔ ∀ a b, L (a * g * b) = L (a * b) := fun _ => Iff.rfl
  have hnormal : K.Normal := ⟨fun g hg c => by
    rw [hK] at hg ⊢
    intro a b
    have h1 := hg (a * c) (c⁻¹ * b)
    have e1 : a * (c * g * c⁻¹) * b = a * c * g * (c⁻¹ * b) := by group
    have e2 : a * c * (c⁻¹ * b) = a * b := by group
    rw [e1, h1, e2]⟩
  have hquot : ∀ x y : FreeGroup (Fin (n - 1)),
      (∀ a b, L (a * x * b) = L (a * y * b)) → x * y⁻¹ ∈ K := by
    intro x y hxy
    rw [hK]
    intro a b
    have h1 := hxy a (y⁻¹ * b)
    have e1 : a * (x * y⁻¹) * b = a * x * (y⁻¹ * b) := by group
    have e2 : a * y * (y⁻¹ * b) = a * b := by group
    rw [e1, h1, e2]
  have hrel : artinRelators n ⊆ (K : Set (FreeGroup (Fin (n - 1)))) := by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · apply hquot
      intro a b
      induction a using Quot.inductionOn with
      | _ u =>
        induction b using Quot.inductionOn with
        | _ v =>
          have h1 : FreeGroup.mk u * (FreeGroup.of i * FreeGroup.of j) * FreeGroup.mk v =
              FreeGroup.mk (u ++ (i, true) :: (j, true) :: v) := by
            simp [FreeGroup.of, FreeGroup.mul_mk]
          have h2 : FreeGroup.mk u * (FreeGroup.of j * FreeGroup.of i) * FreeGroup.mk v =
              FreeGroup.mk (u ++ (j, true) :: (i, true) :: v) := by
            simp [FreeGroup.of, FreeGroup.mul_mk]
          simp only [FreeGroup.quot_mk_eq_mk]
          rw [h1, h2, hL, hL]
          exact comm u v i j hij
    · apply hquot
      intro a b
      induction a using Quot.inductionOn with
      | _ u =>
        induction b using Quot.inductionOn with
        | _ v =>
          have h1 : FreeGroup.mk u * (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
              FreeGroup.mk v = FreeGroup.mk (u ++ (i, true) :: (j, true) :: (i, true) :: v) := by
            simp [FreeGroup.of, FreeGroup.mul_mk]
          have h2 : FreeGroup.mk u * (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) *
              FreeGroup.mk v = FreeGroup.mk (u ++ (j, true) :: (i, true) :: (j, true) :: v) := by
            simp [FreeGroup.of, FreeGroup.mul_mk]
          simp only [FreeGroup.quot_mk_eq_mk]
          rw [h1, h2, hL, hL]
          exact braid u v i j hij
  have hle : Subgroup.normalClosure (artinRelators n) ≤ K :=
    Subgroup.normalClosure_le_normal hrel
  have hmem : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
      Subgroup.normalClosure (artinRelators n) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    have h' : PresentedGroup.mk (artinRelators n) (FreeGroup.mk w) =
        PresentedGroup.mk (artinRelators n) (FreeGroup.mk w') := h
    rw [map_mul, map_inv, h', inv_mul_cancel]
  have hk := (hK _).1 (hle hmem) (FreeGroup.mk w) 1
  rw [mul_inv_cancel_left, mul_one, mul_one, hL, hL] at hk
  exact hk.symm

end BraidGroup

open Diagram

/-- **Words of the same braid have Reidemeister equivalent plat closures.** If two words in the
generators of the braid group on `2n` strands and their inverses represent the same braid, then
their plat closures differ by a finite sequence of relabellings and Reidemeister moves. -/
theorem platClosure_reidemeisterEquivalent_of_mk_eq {n : ℕ}
    {w w' : List (Fin (2 * n - 1) × Bool)}
    (h : BraidGroup.mk (2 * n) (FreeGroup.mk w) = BraidGroup.mk (2 * n) (FreeGroup.mk w')) :
    (platClosure n w).ReidemeisterEquivalent (platClosure n w') := by
  have heqv : Equivalence PD.ReidemeisterEquivalent :=
    ⟨PD.ReidemeisterEquivalent.refl, PD.ReidemeisterEquivalent.symm,
      PD.ReidemeisterEquivalent.trans⟩
  have cancel : ∀ (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool),
      (platClosure n (u ++ v)).ReidemeisterEquivalent
        (platClosure n (u ++ (i, b) :: (i, !b) :: v)) := fun u v i b =>
    Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl (platClosure_isOmega2_cancel u v i b))))
  have comm : ∀ (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1)),
      i.val + 2 ≤ j.val → (platClosure n (u ++ (i, true) :: (j, true) :: v)).ReidemeisterEquivalent
        (platClosure n (u ++ (j, true) :: (i, true) :: v)) := fun u v i j hij =>
    Relation.ReflTransGen.single (Or.inl (platClosure_iso_comm u v i j true true hij))
  have braid : ∀ (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1)),
      i.val + 1 = j.val →
        (platClosure n (u ++ (i, true) :: (j, true) :: (i, true) :: v)).ReidemeisterEquivalent
          (platClosure n (u ++ (j, true) :: (i, true) :: (j, true) :: v)) := fun u v i j hij =>
    Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (platClosure_isOmega3_braid u v i j hij))))
  have key := BraidGroup.wordInvariant_of_context (n := 2 * n)
    (fun w => Quot.mk PD.ReidemeisterEquivalent (platClosure n w))
    (fun u v i b => (Quot.sound (cancel u v i b)).symm)
    (fun u v i j hij => Quot.sound (comm u v i j hij))
    (fun u v i j hij => Quot.sound (braid u v i j hij)) h
  exact (heqv.eqvGen_iff).1 (Quot.eqvGen_exact key)

end Braid
