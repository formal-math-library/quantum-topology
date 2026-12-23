/-
Equal morphisms of the presented ribbon category have piece words joined by moves.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.DerivedMoves
import Canon.Lemmas.BorderedKnot.Invariance.Topology.WordSteps

/-!
# The pieces of joined words of slabs

Each step between two words of slabs is a chain of moves of their pieces, so words that give one
morphism of the presented ribbon category have pieces joined by moves.

## Main results

* `BorderedKnot.windowEquiv_of_wordSteps`: joined words have equivalent pieces.
* `BorderedKnot.windowEquiv_of_ofWord_eq`: words with one morphism have equivalent pieces.
-/

open Autonomous.WordCat TangleB

namespace BorderedKnot

/-- The two sides of a relation of the ribbon category have equivalent pieces on every window on
which both fit. -/
theorem windowEquiv_of_slabRel {u u' : List (Slab RibbonCat.sig)} (h : SlabRel u u')
    {l l' : List Bool} (hu : IsPath l u l') :
    WindowEquiv (lineOf l') (lineOf l) (piecesOf u) (piecesOf u') := by
  cases h with
  | inv p s t =>
    obtain ⟨rfl, -, rfl⟩ := hu
    exact windowEquiv_inv p (!s) (!t)
  | yangBaxter s t u =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    exact windowEquiv_braid (!u) (!t) (!s)
  | cupRight s t =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    exact windowEquiv_cupRight (!s) (!t)
  | cupLeft s t =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    exact windowEquiv_cupLeft (!s) (!t)
  | capRight s t =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    cases s
    · exact windowEquiv_capRight false (!t)
    · exact windowEquiv_capRight true (!t)
  | capLeft s t =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    cases s
    · exact windowEquiv_capLeft false (!t)
    · exact windowEquiv_capLeft true (!t)
  | curl p s =>
    obtain ⟨rfl, -, -, rfl⟩ := hu
    cases s
    · exact .trans _ _ _ (windowEquiv_curlL p true) (.symm _ _ (windowEquiv_curlR p true))
    · exact .trans _ _ _ (windowEquiv_curlL p false) (.symm _ _ (windowEquiv_curlR p false))
  | curls p s =>
    obtain ⟨rfl, -, -, -, -, -, rfl⟩ := hu
    exact .trans _ _ _
      (WindowEquiv.inside (l₀ := [!s]) (after := [])
        (before := [(Diagram.Elementary.max, 2, !s), Piece.crossing (!p) 1,
          (Diagram.Elementary.min, 2, false)])
        (by cases p <;> cases s <;> rfl : _ = some [!s]) (lineAfter_nil _)
        (windowEquiv_curlR p (!s)))
      (windowEquiv_curlR (!p) (!s))

/-- One step between words of slabs is a chain of moves of their pieces. -/
theorem windowEquiv_of_wordStep {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : WordStep v w W W') : WindowEquiv (lineOf w) (lineOf v) (piecesOf W) (piecesOf W') := by
  obtain ⟨hW, hW', p, u, u', q, L, R, hu, rfl, rfl⟩ := h
  have hpieces : ∀ x : List (Slab RibbonCat.sig),
      piecesOf (x.map (Slab.addLeft L ∘ Slab.addRight R)) =
        (piecesOf x).map (Piece.shift L.length) := by
    intro x
    rw [← List.map_map, piecesOf_map_addLeft, piecesOf_map_addRight]
  simp only [piecesOf_append, hpieces]
  rcases hu with hu | hu
  · have h1 := lineAfter_piecesOf hW
    have h2 := lineAfter_piecesOf hW'
    simp only [piecesOf_append, hpieces] at h1 h2
    rcases pieceMove_of_basic hu with hm | hm
    · exact (hm.shift L.length).windowEquiv _ _ _ _ h1 h2
    · exact .symm _ _ ((hm.shift L.length).windowEquiv _ _ _ _ h2 h1)
  · obtain ⟨a, hp, h1⟩ := isPath_append_iff.1 hW
    obtain ⟨b, hm, hq⟩ := isPath_append_iff.1 h1
    obtain ⟨x, u₁, rfl⟩ : ∃ x u₁, u = x :: u₁ := by cases hu <;> exact ⟨_, _, rfl⟩
    obtain rfl : a = L ++ (x.src ++ R) := by simpa using hm.1
    obtain ⟨l', rfl, hl⟩ := RibbonCat.exists_isPath_of_map hm
    have h := (windowEquiv_of_slabRel hu hl).shift (lineOf L) (lineOf R)
    simp only [← lineOf_append] at h
    simpa [lineOf] using h.inside (lineAfter_piecesOf hq) (lineAfter_piecesOf hp)

/-- Joined words of slabs have equivalent pieces. -/
theorem windowEquiv_of_wordSteps {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps v w W W') : WindowEquiv (lineOf w) (lineOf v) (piecesOf W) (piecesOf W') := by
  induction h with
  | rel a b h => exact windowEquiv_of_wordStep h
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Words of slabs with one morphism have pieces joined by moves.** -/
theorem windowEquiv_of_ofWord_eq {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) (h' : IsPath v W' w)
    (e : RibbonCat.ofWord W h = RibbonCat.ofWord W' h') :
    WindowEquiv (lineOf w) (lineOf v) (piecesOf W) (piecesOf W') :=
  windowEquiv_of_wordSteps (wordSteps_of_ofWord_eq h h' e)

end BorderedKnot
