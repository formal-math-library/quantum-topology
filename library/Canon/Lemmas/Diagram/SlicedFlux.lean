/-
The flux of a flow along the strands of a sliced link diagram.
-/
import Canon.Lemmas.Diagram.SlicedEnds

/-!
# The flux along the strands of a sliced link diagram

Let `w` be a sliced link diagram and let `ζ` be a function on the ends of its crossings that
changes sign along every arc: `ζ D` is the amount that a flow on the diagram carries out of a
crossing through its end `D`.  The flow then runs along all strands of the picture, and
`Diagram.Sliced.flux w ζ h` is the amount that it carries, through the point `h`, into the piece
that the strand enters there.

## Main results

* `Diagram.Sliced.flux_of_isCrossEnd`: into a crossing the flow carries `-ζ`.
* `Diagram.Sliced.flux_next`: the flux is the same at the two ends of a strand of a piece that
  is not a crossing.
* `Diagram.Sliced.IsEnd.flux_cross`: through one point the flow carries opposite amounts into
  the pieces on the two sides.
* `Diagram.Sliced.IsEnd.flux_exit`: what enters a piece that is not a crossing at one end of a
  strand leaves it at the other end.
-/

namespace Diagram

namespace Sliced

variable {w : List (List Elementary)}

open Classical in
/-- The flux into a piece at its end `h` of the flow that leaves the crossings with the values
`ζ` at their ends: the strand that enters the piece at `h` carries into its first crossing,
which it enters at an end `D`, the amount `-ζ D`, and a strand that meets no crossing carries
nothing. -/
noncomputable def flux (w : List (List Elementary)) (ζ : ℕ × Bool × ℕ → ℤ) (h : ℕ × Bool × ℕ) :
    ℤ :=
  if H : ∃ D, FirstCross w h D then -ζ (Classical.choose H) else 0

/-- The flux along a strand that enters its first crossing at the end `D`. -/
theorem FirstCross.flux_eq {h D : ℕ × Bool × ℕ} (hD : FirstCross w h D)
    (ζ : ℕ × Bool × ℕ → ℤ) : flux w ζ h = -ζ D := by
  have H : ∃ D, FirstCross w h D := ⟨D, hD⟩
  rw [flux, dif_pos H, (Classical.choose_spec H).unique hD]

/-- A strand that meets no crossing carries nothing. -/
theorem flux_eq_zero {h : ℕ × Bool × ℕ} (H : ¬ ∃ D, FirstCross w h D) (ζ : ℕ × Bool × ℕ → ℤ) :
    flux w ζ h = 0 :=
  dif_neg H

/-- Into a crossing, through its end `h`, the flow carries `-ζ h`. -/
theorem flux_of_isCrossEnd {h : ℕ × Bool × ℕ} (hc : isCrossEnd w h = true)
    (ζ : ℕ × Bool × ℕ → ℤ) : flux w ζ h = -ζ h :=
  (firstCross_self hc).flux_eq ζ

/-- Along a strand, the flux into a piece that is not a crossing is the flux into the next
piece. -/
theorem flux_next {h : ℕ × Bool × ℕ} (hc : isCrossEnd w h = false) (ζ : ℕ × Bool × ℕ → ℤ) :
    flux w ζ (next w h) = flux w ζ h := by
  by_cases H : ∃ D, FirstCross w h D
  · obtain ⟨D, hD⟩ := H
    rw [hD.flux_eq, ((firstCross_next_iff hc).mpr hD).flux_eq]
  · rw [flux_eq_zero H, flux_eq_zero fun ⟨D, hD⟩ => H ⟨D, (firstCross_next_iff hc).mp hD⟩]

/-- **The flux changes sign with the direction.**  In a sliced link diagram, for a function `ζ`
on the ends of the crossings that changes sign along every arc, the flow carries opposite
amounts through a point into the pieces on its two sides. -/
theorem IsEnd.flux_cross (hw : IsSliced w 0 0) (ζ : ℕ × Bool × ℕ → ℤ)
    (hζ : ∀ d, IsEnd w d → isCrossEnd w d = true →
      ζ (walk w (allEnds w) (Sliced.cross d)) = -ζ d)
    {h : ℕ × Bool × ℕ} (hh : IsEnd w h) : flux w ζ (Sliced.cross h) = -flux w ζ h := by
  have key : ∀ h D, IsEnd w h → FirstCross w (Sliced.cross h) D →
      FirstCross w h (walk w (allEnds w) (Sliced.cross D)) ∧ IsEnd w D := by
    intro h D hh hD
    have hDend := hD.isEnd hw (hh.cross hw)
    exact ⟨(hD.reverse hw hh _).mp (firstCross_walk hw hDend hD.isCrossEnd_eq), hDend⟩
  by_cases H : ∃ D, FirstCross w (Sliced.cross h) D
  · obtain ⟨D, hD⟩ := H
    obtain ⟨h1, hDend⟩ := key h D hh hD
    rw [hD.flux_eq, h1.flux_eq, hζ D hDend hD.isCrossEnd_eq, neg_neg]
  · rw [flux_eq_zero H, flux_eq_zero, neg_zero]
    rintro ⟨D, hD⟩
    rw [← hh.cross_cross hw] at hD
    exact H ⟨_, (key _ D (hh.cross hw) hD).1⟩

/-- **The flux through a piece.**  In a sliced link diagram, for a function `ζ` on the ends of
the crossings that changes sign along every arc, what the flow carries into a piece that is not
a crossing at one end of a strand, it carries out of the piece at the other end. -/
theorem IsEnd.flux_exit (hw : IsSliced w 0 0) (ζ : ℕ × Bool × ℕ → ℤ)
    (hζ : ∀ d, IsEnd w d → isCrossEnd w d = true →
      ζ (walk w (allEnds w) (Sliced.cross d)) = -ζ d)
    {h : ℕ × Bool × ℕ} (hh : IsEnd w h) (hc : isCrossEnd w h = false) :
    flux w ζ (Sliced.exit w h) = -flux w ζ h := by
  have h1 : flux w ζ (Sliced.cross (Sliced.exit w h)) = -flux w ζ (Sliced.exit w h) :=
    hh.exit.flux_cross hw ζ hζ
  have h2 : flux w ζ (Sliced.cross (Sliced.exit w h)) = flux w ζ h := flux_next hc ζ
  rw [← h2, h1, neg_neg]

end Sliced

end Diagram
