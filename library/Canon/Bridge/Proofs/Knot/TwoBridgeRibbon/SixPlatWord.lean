import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatWordMoves

/-!
# Plats of six strands

A plat of six strands has three minima side by side below a braid word and three maxima side by
side above it, on the pairs `0, 1` and `2, 3` and `4, 5`.  Equal braids give isotopic plats.

## Main definitions

* `Canon.SlicedTangle.sixWord`: the word of a plat of six strands.
* `Canon.SlicedTangle.IsSixPlatOf`: a knot has such a plat as its word.

## Main results

* `Canon.SlicedTangle.IsSixPlatOf.exists_word`: any word of the braid will do.
-/

namespace Canon

namespace SlicedTangle

open Generator BraidGroup

variable {K : Knot}

/-- The ends above three minima side by side. -/
def sixEnds (a b c : TangleEnd Unit) : List (TangleEnd Unit) :=
  [a, a.flip, b, b.flip, c, c.flip]

/-- Three minima side by side. -/
def sixCups (a b c : TangleEnd Unit) : CodeValue.Word :=
  [⟨[], cup a, []⟩, ⟨[a, a.flip], cup b, []⟩, ⟨[a, a.flip, b, b.flip], cup c, []⟩]

/-- Three maxima side by side. -/
def sixCaps (a b c : TangleEnd Unit) : CodeValue.Word :=
  [⟨[a, a.flip, b, b.flip], cap c, []⟩, ⟨[a, a.flip], cap b, []⟩, ⟨[], cap a, []⟩]

/-- There are six ends. -/
@[simp]
theorem length_sixEnds (a b c : TangleEnd Unit) : (sixEnds a b c).length = 6 := rfl

/-- The minima lead to their ends. -/
theorem isPath_sixCups (a b c : TangleEnd Unit) : IsPath [] (sixCups a b c) (sixEnds a b c) := by
  simp [sixCups, sixEnds, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- The maxima close their ends. -/
theorem isPath_sixCaps (a b c : TangleEnd Unit) : IsPath (sixEnds a b c) (sixCaps a b c) [] := by
  simp [sixCaps, sixEnds, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- The word of a plat of six strands. -/
def sixWord (w : BraidWord 6) (a b c a' b' c' : TangleEnd Unit) : CodeValue.Word :=
  sixCups a b c ++ (braidSlices (sixEnds a b c) w ++ sixCaps a' b' c')

/-- The knot has as a word the plat of six strands of some word of the braid, for some directions
of its strands. -/
def IsSixPlatOf (K : Knot) (β : BraidGroup 6) : Prop :=
  ∃ (w : BraidWord 6) (a b c a' b' c' : TangleEnd Unit), ofWord w = β ∧
    braidEnds (sixEnds a b c) w = sixEnds a' b' c' ∧ K.HasWord (sixWord w a b c a' b' c')

/-- Any word of the braid will do. -/
theorem IsSixPlatOf.exists_word {β : BraidGroup 6} (hK : IsSixPlatOf K β) {w : BraidWord 6}
    (hw : ofWord w = β) : ∃ a b c a' b' c',
      braidEnds (sixEnds a b c) w = sixEnds a' b' c' ∧
        K.HasWord (sixWord w a b c a' b' c') := by
  obtain ⟨v, a, b, c, a', b', c', hv, he, hword⟩ := hK
  have e := hv.trans hw.symm
  refine ⟨a, b, c, a', b', c', (braidEnds_congr (length_sixEnds a b c) e).symm.trans he,
    hword.congr ?_⟩
  exact (PlainIsotopic.refl (isPath_sixCups a b c)).append
    (((wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (length_sixEnds a b c) e).plain.cast rfl
      he).append (PlainIsotopic.refl (isPath_sixCaps a' b' c')))

end SlicedTangle

end Canon
