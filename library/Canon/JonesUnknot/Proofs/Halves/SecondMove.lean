import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.ShorterRun
import Canon.JonesUnknot.Proofs.Halves.OrientedHalves
import Canon.JonesUnknot.Proofs.Halves.TurnedGrowth

/-!
# The second Reidemeister move in a disc

If two arcs lead from one crossing to the next and one of the two strands is above the other one at
both crossings, then the diagram does not have the least number of crossings.

## Main result

* `RefinedNotions.JonesUnknot.Disc.shrinks_of_bigon`
-/

open Canon Diagram RefinedNotions.PassMove
open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- Two crossings that follow each other on an upper strand and on the strand below it, with nothing
between the two strands, can be taken away. -/
theorem exists_numArrows_lt {D : LinkDiagram} (hD : D.gaussDiagram.numCircles = 1)
    {c c' : Fin D.numCrossings} (hne : c ≠ c') {u w : Fin 4} (hu : u = 1 ∨ u = 3)
    (hw : w = 1 ∨ w = 3) (ho : D.isOutgoing (c, u) = true) (h₁ : D.edge (c, u) = (c', w))
    (h₂ : D.edge (c, u + 1) = (c', w + 3)) :
    ∃ G : GaussDiagram, D.gaussDiagram.IsVirtuallyEquivalent G ∧ G.numArrows < D.numCrossings := by
  have ho' := D.isOutgoing_edge (c, u)
  rw [h₁, ho] at ho'
  have hout : D.outSlot c true = u ∧ D.inSlot c true + 3 = u + 1 := by
    rcases hu with rfl | rfl <;> simp_all [LinkDiagram.isOutgoing, LinkDiagram.outSlot,
      LinkDiagram.inSlot]
  have hin : D.inSlot c' true = w := by
    rcases hw with rfl | rfl <;> simp_all [LinkDiagram.isOutgoing, LinkDiagram.inSlot]
  obtain ⟨rest, h⟩ := IsRun.exists_of_isChain hD (run := [c, c']) (by simp) (by simpa using hne)
    (by simp [upperOut, upperIn, hout.1, hin, h₁])
  have hs := h.isSwept
  rw [List.map_cons, List.map_cons, List.map_nil, hout.2, hin, ← h₂] at hs
  have hn : ([] ++ (c, u + 1) :: D.edge (c, u + 1) :: []).Nodup := by
    simpa using (D.edge_ne _).symm
  obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept h (X := []) List.nodup_nil (by simp)
  exact ⟨G, (IsSwept.cap h (A := []) hn hs).2 G e hG, by simp at hcard; omega⟩

namespace Disc

variable {A : Disc} {c c' i j : ℕ} {b : Bool}

/-- Two arcs lead from a crossing to the next one, and the strand of the first arc is above the
other one at both crossings. -/
theorem shrinks_of_upper (hi : i < 4) (hj : j < 4) (hne : c ≠ c')
    (h₁ : (4 * c + i, 4 * c' + (j + 1) % 4) ∈ A.edges)
    (h₀ : (4 * c + (i + 1) % 4, 4 * c' + j) ∈ A.edges)
    (ho : A.over[c]? = some (decide (i % 2 = 1))) (ho' : A.over[c']? = some (decide (j % 2 = 0))) :
    A.Shrinks := by
  intro K B hK
  obtain ⟨K', -, D, hD, φ, ψ, hout, hK', hh, hmin⟩ := hK.exists_linkDiagram (4 * c + i)
  have hp := hh.left
  have hc := hp.edge_lt _ h₁
  have e₁ : D.edge (φ (4 * c + i)) = φ (4 * c' + (j + 1) % 4) := hp.edge _ h₁
  have e₀ : D.edge (φ (4 * c + (i + 1) % 4)) = φ (4 * c' + j) := hp.edge _ h₀
  -- the slots of two neighbouring darts
  have key : ∀ c < A.size, ∀ i < 4, ∀ b, A.over[c]? = some b → ∃ u : Fin 4,
      φ (4 * c + i) = ((φ (4 * c)).1, u) ∧ φ (4 * c + (i + 1) % 4) = ((φ (4 * c)).1, u + 1) ∧
        decide (u = 1 ∨ u = 3) = (b == decide (i % 2 = 1)) := fun c hc i hi b hb => by
    have o₁ := hp.isOver c b hb
    rw [hp.turn c hc 1 (by omega)] at o₁
    have k₁ : ∀ (u : ZMod 4) (i : ℕ), i < 4 → u + ((i + 1) % 4 : ℕ) = u + i + 1 := by decide
    have k₂ : ∀ (u : ZMod 4) (o : Bool) (i : ℕ), i < 4 →
        (decide (u + 1 = 1 ∨ u + 1 = 3) == true) = o →
        decide (u + i = 1 ∨ u + i = 3) = (o == decide (i % 2 = 1)) := by decide
    exact ⟨_, hp.turn c hc i hi, (hp.turn c hc _ (Nat.mod_lt _ (by omega))).trans
      (Prod.ext rfl (k₁ _ i hi)), k₂ _ b i hi o₁⟩
  obtain ⟨u, hu, hu', hub⟩ := key c (by omega) i hi _ ho
  obtain ⟨w, hw, hw', hwb⟩ := key c' (by omega) j hj _ ho'
  have hw1 : w + 1 = 1 ∨ w + 1 = 3 := by
    have k₃ : ∀ (w : Fin 4) (j : ℕ), j < 4 →
        decide (w = 1 ∨ w = 3) = (decide (j % 2 = 0) == decide (j % 2 = 1)) →
        (w + 1 = 1 ∨ w + 1 = 3) := by decide
    exact k₃ w j hj hwb
  rw [hu, hw'] at e₁
  rw [hu', hw] at e₀
  rw [hu] at hout
  obtain ⟨G, hG, hlt⟩ := exists_numArrows_lt (numCircles_gaussDiagram_eq_one hK')
    (fun e => hne (hp.injective _ (by omega) _ (by omega) e)) (by simpa using hub) hw1 hout e₁
    (by rw [e₀, add_assoc]; simp)
  exact (numCrossings_le_of_isVirtuallyEquivalent hK' hmin hG).not_gt hlt

/-- **The second Reidemeister move in a disc.**  Two arcs lead from a crossing to another one, with
nothing between them.  If the strands do not change their levels on the way, then both crossings can
be taken away. -/
theorem shrinks_of_bigon (hi : i < 4) (hj : j < 4) (hne : c ≠ c')
    (h₁ : (4 * c + i, 4 * c' + (j + 1) % 4) ∈ A.edges)
    (h₀ : (4 * c + (i + 1) % 4, 4 * c' + j) ∈ A.edges) (ho : A.over[c]? = some b)
    (ho' : A.over[c']? = some (b == decide ((i + j) % 2 = 1))) : A.Shrinks := by
  have k₁ : ∀ i < 4, ∀ j < 4, ∀ b, b = decide (i % 2 = 1) →
      (b == decide ((i + j) % 2 = 1)) = decide (j % 2 = 0) := by decide
  have k₂ : ∀ i < 4, ∀ j < 4, ∀ b, ¬ b = decide (i % 2 = 1) → (!b) = decide (i % 2 = 1) ∧
      (!(b == decide ((i + j) % 2 = 1))) = decide (j % 2 = 0) := by decide
  by_cases hb : b = decide (i % 2 = 1)
  · exact shrinks_of_upper hi hj hne h₁ h₀ (hb ▸ ho) (k₁ i hi j hj b hb ▸ ho')
  · obtain ⟨h₂, h₃⟩ := k₂ i hi j hj b hb
    rw [← mirror_mirror A]
    exact (shrinks_of_upper (A := A.mirror) hi hj hne h₁ h₀ (by simp [Disc.mirror, ho, h₂])
      (by simp [Disc.mirror, ho', ← h₃])).mirror

end Disc

end RefinedNotions.JonesUnknot
