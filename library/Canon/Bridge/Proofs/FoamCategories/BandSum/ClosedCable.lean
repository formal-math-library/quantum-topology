/-
Closed words of crossings with one crossing replaced, and their cables.
-/
import Canon.Bridge.Proofs.FoamCategories.BandSum.CabledSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace

/-!
# Cables of closed words with one crossing replaced

In a closed word of crossings one crossing is replaced by some slices.  The cable of the closed
word, with other slices in the place of this crossing, is isotopic to the closed word of grids with
these slices in the place of one grid.

## Main results

* `Canon.SlicedTangle.wordIsotopic_cabledAt`
-/

namespace Canon.SlicedTangle

variable {κ : Type} {s : List (TangleEnd κ)} {w w' : List (Slice κ (NoCoupon κ))}

theorem WordIsotopic.rightClosure (h : WordIsotopic s s w w') :
    WordIsotopic [] [] (rightClosure s w) (rightClosure s w') :=
  (h.whisker [] (dualEnds s)).appendRight (isPath_capsWord s) |>.appendLeft (isPath_cupsWord s)

theorem PlainIsotopic.rightClosure (h : PlainIsotopic s s w w') :
    PlainIsotopic [] [] (rightClosure s w) (rightClosure s w') :=
  (PlainIsotopic.refl (isPath_cupsWord s)).append
    ((h.whisker [] (dualEnds s)).append (.refl (isPath_capsWord s)))

/-- The slices of letters join the line below them to the line above them. -/
theorem isPath_natSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    IsPath (Coupon := NoCoupon κ) L (natSlices L v) (natEnds L v)
  | _, [] => rfl
  | L, (j, o) :: v => by
    rw [natSlices, natEnds]
    split
    · next a b r h =>
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [← List.take_append_drop j L, h]
        simp [Slice.src, Generator.src]
      · simpa [Slice.tgt, Generator.tgt] using isPath_natSlices (L.take j ++ b :: a :: r) v
    · exact isPath_natSlices L v

open BraidLine

theorem natEnds_eq_top : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (∀ y ∈ v, y.1 + 1 < L.length) → natEnds L v = top L v
  | _, [], _ => rfl
  | L, (i, o) :: v, h => by
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i (h _ List.mem_cons_self)
    have hdrop : (l ++ a :: b :: r).drop l.length = a :: b :: r := List.drop_left
    have htake : (l ++ a :: b :: r).take l.length = l := List.take_left
    rw [top, swapAt_split, natEnds]
    simpa only [hdrop, htake] using natEnds_eq_top (l ++ b :: a :: r) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy))

variable {D : TangleEnd κ → List (TangleEnd κ)} {L l q : List (TangleEnd κ)} {a b : TangleEnd κ}
  {u v g : List (ℕ × Bool)}

/-- The closed word of grids on the line `L.flatMap D` that replace the letters `u`, a letter at the
strands `a` and `b` next to `l`, and the letters `v`, with the letters `g` in the place of the grid
of `a` and `b`. -/
def cabledClosure (D : TangleEnd κ → List (TangleEnd κ)) (L : List (TangleEnd κ))
    (u : List (ℕ × Bool)) (l : List (TangleEnd κ)) (a b : TangleEnd κ) (q : List (TangleEnd κ))
    (v g : List (ℕ × Bool)) : List (Slice κ (NoCoupon κ)) :=
  rightClosure (L.flatMap D) (natSlices (L.flatMap D) (blockWord D L u ++
    (shift (l.flatMap D).length g ++ blockWord D (l ++ b :: a :: q) v)))

/-- The cable of a closed word of crossings in which the letters `g` stand in the place of the grid
of one crossing. -/
theorem wordIsotopic_cabledAt (hu : ∀ y ∈ u, y.1 + 1 < L.length)
    (hv : ∀ y ∈ v, y.1 + 1 < (l ++ b :: a :: q).length) (hL : natEnds L u = l ++ a :: b :: q)
    (hL' : natEnds (l ++ b :: a :: q) v = L) (hg : ∀ y ∈ g, y.1 + 2 ≤ (D a ++ D b).length)
    (hg' : natEnds (D a ++ D b) g = D b ++ D a) :
    WordIsotopic [] [] (rightClosure (L.flatMap D) ((natSlices L u).flatMap (Slice.cable D) ++
        ((natSlices (D a ++ D b) g).map (Slice.whisker · (l.flatMap D) (q.flatMap D)) ++
          (natSlices (l ++ b :: a :: q) v).flatMap (Slice.cable D))))
      (cabledClosure D L u l a b q v g) := by
  refine WordIsotopic.rightClosure ?_
  obtain ⟨hu₁, hu₂⟩ := wordIsotopic_blockWord (D := D) L u hu
  obtain ⟨hv₁, hv₂⟩ := wordIsotopic_blockWord (D := D) (l ++ b :: a :: q) v hv
  obtain ⟨hm₁, hm₂⟩ := natSlices_window (Coupon := NoCoupon κ) (l.flatMap D) (D a ++ D b)
    (q.flatMap D) g hg
  have e : (l ++ a :: b :: q).flatMap D = l.flatMap D ++ ((D a ++ D b) ++ q.flatMap D) := by simp
  have e' : (l ++ b :: a :: q).flatMap D = l.flatMap D ++ ((D b ++ D a) ++ q.flatMap D) := by simp
  rw [hL] at hu₁ hu₂
  rw [hL'] at hv₁
  rw [hg'] at hm₂
  rw [natSlices_append, natSlices_append, hu₂, e, hm₁, hm₂, ← e']
  have hm := (isPath_natSlices (D a ++ D b) g).whisker (l.flatMap D) (q.flatMap D)
  rw [hg', ← e, ← e'] at hm
  exact hu₁.append ((WordIsotopic.refl hm).append hv₁)

end Canon.SlicedTangle
