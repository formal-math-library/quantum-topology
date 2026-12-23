/-
The ends of strands of the row in the fan coordinate.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.FanPath
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SweepStrands

/-!
# Strands of the row in the fan coordinate

The ends of some strands of the row on the middle line at their fan coordinates form a centred
boundary, whose word reads the strands in the order of the sweep.

## Main definitions

* `FieldTheoryResults.Orbifold.fanBoundary`: the boundary.

## Main results

* `FieldTheoryResults.Orbifold.colWord_fanBoundary`: its word.
-/

open Set Real RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath)

universe w u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The place across of a strand of the row in the fan coordinate, in the square. -/
def fanPlace (n : ℕ) (x : PageStrand n) : ℝ :=
  fanHeight n (fanAcross n (restPath n x))

/-- The places follow the order of the sweep. -/
theorem fanPlace_lt {x x' : PageStrand n} (h : segPlace n x < segPlace n x') :
    fanPlace n x < fanPlace n x' :=
  strictMono_fanHeight (fanAcross_restPath_lt h)

/-- Different strands have different places. -/
theorem fanPlace_injective (n : ℕ) : Function.Injective (fanPlace n) := fun x x' e => by
  by_contra hne
  have := segPlace_apart (n := n) hne
  rcases lt_trichotomy (segPlace n x) (segPlace n x') with h | h | h
  · exact (fanPlace_lt h).ne e
  · rw [h, sub_self, abs_zero] at this
    linarith
  · exact (fanPlace_lt h).ne' e

/-- The places are in the square. -/
theorem fanPlace_mem (x : PageStrand n) : ((1 / 2 : ℝ), fanPlace n x) ∈ openSquare := by
  obtain ⟨P, hP, -, hpts, -⟩ := exists_fanPath n 0
  obtain ⟨hq, -, h, -⟩ := hpts x
  have := hP.mem 1 (right_mem_Icc.2 zero_le_one) _ hq
  rwa [h] at this

variable {C : Type u} {κ : Type w} [Finite κ]

/-- **The strands `e i` at their fan coordinates**, with the colours and directions `pt`. -/
def fanBoundary (pt : PageStrand n → C × Bool) (e : κ → PageStrand n) : Boundary C where
  pts := range fun i => (((1 / 2 : ℝ), fanPlace n (e i)), ((1 : ℝ), (0 : ℝ)), pt (e i))
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨i, rfl⟩; exact fanPlace_mem (e i)
  framing_ne_zero := by rintro _ ⟨i, rfl⟩; simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simp only [fanPlace_injective n (congrArg Prod.snd h)]

/-- The boundary is centred. -/
theorem isCentred_fanBoundary (pt : PageStrand n → C × Bool) (e : κ → PageStrand n) :
    (fanBoundary pt e).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, rfl⟩

/-- **The word reads the strands in the order of the sweep.** -/
theorem colWord_fanBoundary (pt : PageStrand n → C × Bool) (e : κ → PageStrand n)
    {l : List (PageStrand n)} (hl : l.Pairwise fun x x' => segPlace n x < segPlace n x')
    (hmem : ∀ x, x ∈ l ↔ x ∈ range e) : (fanBoundary pt e).colWord = l.map pt :=
  colWord_eq_of_pairwise (fanPlace n) pt e rfl (hl.imp fanPlace_lt) hmem

/-- The word of the whole row is that of the sweep. -/
theorem colWord_fanBoundary_id (pt : PageStrand n → C × Bool) :
    (fanBoundary pt id).colWord = (sweepStrands n).map pt :=
  colWord_fanBoundary pt id pairwise_sweepStrands fun x =>
    iff_of_true (mem_sweepStrands x) (mem_range_self x)

end FieldTheoryResults.Orbifold

end
