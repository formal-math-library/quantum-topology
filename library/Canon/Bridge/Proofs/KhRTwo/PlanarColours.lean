/-
Colours of the arcs of links carried onto other links.
-/
import Canon.Bridge.Proofs.KhRTwo.Drawings

/-!
# Colours of carried arcs

A map of space that carries one link onto some components of another, and keeps which points are
crossings, takes colours of the ends of strands back.

## Main results

* `Canon.Link.IsEndColouring.comap`: colours taken back.
-/

noncomputable section

open Set

namespace Canon.Link

variable {L L' : Link} {col : PictureEnd → Bool} {circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool}

/-- **Colours of the second link are taken back to the first**, which a map `S` carries onto some of
its components. -/
theorem IsEndColouring.comap (h : L'.IsEndColouring col circ)
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {e : Fin L.numComponents → Fin L'.numComponents} {g : Fin L.numComponents → ℝ → ℝ}
    (hmono : ∀ i, StrictMono (g i)) (hsurj : ∀ i, Function.Surjective (g i))
    (hdp : ∀ i u, L'.IsDoublePoint (e i, g i u) ↔ L.IsDoublePoint (i, u))
    (H : ∀ i u, S (L.curve i u) = L'.curve (e i) (g i u)) :
    L.IsEndColouring (fun x => col (Prod.map S id x)) fun C => circ (S '' C) := by
  refine ⟨fun i s δ hδ hno => ?_, fun i s hs => ?_, fun i s b hno => ?_⟩
  · have hlt : g i s < g i (s + δ) := hmono i (lt_add_of_pos_right s hδ)
    have := h.gap (e i) (g i s) (g i (s + δ) - g i s) (sub_pos.2 hlt) fun w hw => by
      obtain ⟨u, rfl⟩ := hsurj i w
      rw [add_sub_cancel] at hw
      rw [hdp]
      exact hno u ⟨(hmono i).lt_iff_lt.1 hw.1, (hmono i).lt_iff_lt.1 hw.2⟩
    rw [add_sub_cancel] at this
    simpa only [Prod.map_apply, id, H] using this
  · simpa only [Prod.map_apply, id, H] using h.through (e i) (g i s) (by rwa [hdp])
  · have hr : S '' range (L.curve i) = range (L'.curve (e i)) := by
      ext y
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨_, (H i u).symm⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨u, rfl⟩ := hsurj i t
        exact ⟨_, ⟨u, rfl⟩, H i u⟩
    show col (S (L.curve i s), b) = circ (S '' range (L.curve i))
    rw [H, hr]
    exact h.circle _ _ _ fun w => by
      obtain ⟨u, rfl⟩ := hsurj i w
      rw [hdp]
      exact hno u

end Canon.Link

end
