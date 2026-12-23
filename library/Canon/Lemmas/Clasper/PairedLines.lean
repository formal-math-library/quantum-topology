/-
The two discs joined by the standard band as a graph clasper for three lines, two of which cross
the first disc: a graph clasper with a disk-leaf that its link crosses twice.
-/
import Canon.Lemmas.Clasper.EdgeTree

/-!
# A disk-leaf crossed twice

The standard graph clasper with one edge is a clasper for every set in standard position.  Here
the set consists of three vertical lines, two through the first disc and one through the centre
of the second.  Each disk-leaf then meets the set, and the first one meets it in two points.

## Main definitions and results

* `Clasper.pairedLines`: the three lines.
* `Clasper.exChart_mem_pairedLines`: they are in standard position for the two charts.
* `Clasper.mem_diskLeaf_zero_inter_pairedLines`, `Clasper.mem_diskLeaf_one_inter_pairedLines`:
  the two points of the first disk-leaf and the point of the second on the lines.
-/

namespace Clasper

/-- Three vertical lines in `ℝ × ℂ`: over the points `0` and `1/4` of the plane, which both lie
in the first disc of the standard graph clasper with one edge, and over the centre `26/5` of
its second disc. -/
def pairedLines : Set (ℝ × ℂ) := {p | p.2 = 0 ∨ p.2 = 1 / 4 ∨ p.2 = 26 / 5}

/-- The first chart of the standard graph clasper with one edge meets the three lines in two
vertical segments and the second chart in one. -/
theorem exChart_mem_pairedLines (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ pairedLines ↔ p.2 ∈ F := by
  have hre : ∀ p ∈ diskLeafDomain, p.2.re < 7 / 2 := by
    rintro p (⟨-, h2⟩ | ⟨-, -, h3, -⟩)
    · have h2' : ‖p.2‖ < 3 := h2
      linarith [Complex.re_le_norm p.2]
    · exact h3
  have hne : ∀ p ∈ diskLeafDomain, p.2 ≠ 26 / 5 := by
    intro p hp h
    have := hre p hp
    rw [h] at this
    norm_num at this
  have hne' : ∀ p ∈ diskLeafDomain, p.2 ≠ 99 / 20 := by
    intro p hp h
    have := hre p hp
    rw [h] at this
    norm_num at this
  fin_cases d
  · refine ⟨{0, 1 / 4}, fun ζ hζ => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hζ with h | h
      · rw [h]
        norm_num
      · rw [Finset.mem_singleton.1 h]
        have e : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
        rw [← e, Complex.norm_real]
        norm_num
    · show p ∈ pairedLines ↔ _
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hne p hp)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
    show stdFlip false p ∈ pairedLines ↔ _
    rw [stdFlip_false, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (sub_eq_zero.1 h).symm (hne p hp)
      · have h' : p.2 = 99 / 20 := by
          have h2 : (26 / 5 : ℂ) - p.2 = 1 / 4 := h
          linear_combination -h2
        exact absurd h' (hne' p hp)
      · have h2 : (26 / 5 : ℂ) - p.2 = 26 / 5 := h
        linear_combination -h2
    · intro h
      right
      right
      show (26 / 5 : ℂ) - p.2 = 26 / 5
      rw [h, sub_zero]

/-- The first disk-leaf of the standard graph clasper with one edge meets the three lines in the
two points over `0` and over `1/4`. -/
theorem mem_diskLeaf_zero_inter_pairedLines :
    ((0 : ℝ), (0 : ℂ)) ∈
        (edgeTree pairedLines exChart_mem_pairedLines).diskLeaf (0 : Fin 2) ∩ pairedLines ∧
      ((0 : ℝ), (1 / 4 : ℂ)) ∈
        (edgeTree pairedLines exChart_mem_pairedLines).diskLeaf (0 : Fin 2) ∩ pairedLines := by
  have hd : (edgeTree pairedLines exChart_mem_pairedLines).diskLeaf (0 : Fin 2) = stdDisc := by
    show id '' stdDisc = stdDisc
    rw [Set.image_id]
  rw [hd]
  have e : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
  refine ⟨⟨zero_mem_stdDisc, Or.inl rfl⟩, ?_, Or.inr (Or.inl rfl)⟩
  have := mem_stdDisc_of_real (r := 1 / 4) (by norm_num) (by norm_num)
  rwa [e] at this

/-- The second disk-leaf of the standard graph clasper with one edge meets the three lines in
its centre. -/
theorem mem_diskLeaf_one_inter_pairedLines :
    ((0 : ℝ), (26 / 5 : ℂ)) ∈
      (edgeTree pairedLines exChart_mem_pairedLines).diskLeaf (1 : Fin 2) ∩ pairedLines := by
  refine ⟨?_, Or.inr (Or.inr rfl)⟩
  show ((0 : ℝ), (26 / 5 : ℂ)) ∈ stdFlip false '' stdDisc
  refine ⟨(0, 0), zero_mem_stdDisc, ?_⟩
  rw [stdFlip_false, sub_zero]

end Clasper
