/-
Jumps along one family and the second diagonal block of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Blocks
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror

/-!
# Jumps after deleting the first arc, and the block of the first arc

Values at the kept crossings without jumps along the lower or along the upper arcs are equal on
the two sides of the first square, so they fill in to a function constant on regions.  The block
of the changed differential on the first arc is that of the second arc of the mirror.

## Main results

* `FloerAnalysis.Gadget.IsStrip.fill_faceNext_of_jumps`: values without jumps along one family.
* `FloerAnalysis.Gadget.conj_apply_inside`: the block of the first arc.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  (h : IsStrip hc o P L k N)

include h

/-- **Values without jumps along one family fill in to a function constant on regions.** -/
theorem IsStrip.fill_faceNext_of_jumps (hd : IsDeletable hc (outsideArc hc o k) P) (c : Bool)
    (G : Fin m × ZMod 4 → ℤ) (hG : IsKeptInvariant hc (outsideArc hc o k) P G)
    (hc' : ∀ u : Fin m × ZMod 4, u.1 ∈ outsideArc hc o k → endColour u = c →
      G (far hc (outsideArc hc o k) u) = G u) (d : Fin m × ZMod 4) :
    fill hc (outsideArc hc o k) G (faceNext edge d) = fill hc (outsideArc hc o k) G d := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  set D := fill hc (outsideArc hc o k) G
  have hD : IsFlat edge (outsideArc hc o k) P D := hd.isFlat_fill hG
  have hval : ∀ u : Fin m × ZMod 4, u.1 ∈ outsideArc hc o k → D u = G u := fun u hu =>
    hd.fill_of_mem hG hu
  obtain ⟨⟨e0, -, e2⟩, f0, -, f00⟩ := h.flat_corners hD
  have hcol := endColour_corner hc o h.colour
  have hin : ∀ i < L, (i = 0 ∨ k < i) → pt hc o i ∈ outsideArc hc o k := fun i hi =>
    (h.mem_outsideArc hi).2
  have hAB : D (corner hc o 0 3) = D (corner hc o (k + 1) 1) := by
    cases c
    · have hm := hin 0 h.pos_pos (Or.inl rfl)
      have hl : last hc (outsideArc hc o k) (corner hc o 0 0) = corner hc o k 0 := by
        have key : ∀ i, i ≤ k → last hc (outsideArc hc o k) (pos hc o i) = pos hc o k := by
          intro i hi
          induction hji : k - i generalizing i with
          | zero =>
            obtain rfl : i = k := by omega
            exact last_eq (by rw [edge_pos hc o]; exact hin _ (by omega) (by omega))
          | succ j ih =>
            rw [← ih (i + 1) (by omega) (by omega),
              show pos hc o (i + 1) = (codeMap hc).east (pos hc o i) from iterate_succ_apply' _ _ _,
              last_east hd.meets (by
                rw [edge_pos hc o]
                exact fun hm => hm (i + 1) (by omega) (by omega) rfl)]
        rw [corner_zero, corner_zero]
        exact key 0 (Nat.zero_le k)
      have e := hc' (corner hc o 0 0) hm (by rw [hcol]; rfl)
      rw [far, hl, corner_zero hc o k, edge_pos hc o, ← hval (corner hc o (k + 1) 2) (hin (k + 1) (by omega) (Or.inr (by omega))),
        ← hval (corner hc o 0 0) hm] at e
      rw [← f00, ← e, e2]
    · have hedge : ∀ i, i ≤ N → ∀ u, (u = corner hc o (k + i) 1 ∨ u = corner hc o i 3) →
          u.1 ∈ outsideArc hc o k → D (edge u) = D u := by
        intro i hi u hu hm
        have hu' : endColour u = true := by rcases hu with rfl | rfl <;> rw [hcol] <;> rfl
        have hs : start hc (outsideArc hc o k) (edge u) = far hc (outsideArc hc o k) u := by
          by_cases hq : (edge u).1 ∈ outsideArc hc o k
          · rw [start_of_mem hq, far_eq hq]
          · rw [start, if_neg hq, ← east_eq hc, far_east hd.meets hq]
        rw [← hD.apply_start (hc := hc) hd.meets (show endColour (edge u) = true by
          rw [hc.colour_edge, hu']), hs, hval _ (far_mem hd.meets u), hc' u hm hu', hval u hm]
      have hP := fun d hmem => hD.apply_of_mem (d := d) hd hmem
      have hA : D (corner hc o 0 3) = 0 := by
        rw [← hedge 0 (Nat.zero_le N) _ (Or.inr rfl) (hin 0 h.pos_pos (Or.inl rfl)),
          h.edge_rung (Nat.zero_le N)]
        exact hP _ ((hd.sat _).1 ((h.faceNext_rung (Nat.zero_le N)).2 ▸ h.top))
      have hB : ∀ j i, i + j = N + 1 → 1 ≤ i → D (corner hc o (k + i) 1) = 0 := by
        intro j
        induction j with
        | zero =>
          intro i hij _
          rw [show k + i = k + N + 1 by omega,
            ← (h.flat_next hD (show k < k + N by omega) (by omega)).1]
          exact hP _ ((h.faceNext_rung le_rfl).1 ▸ (hd.sat _).2 h.bottom)
        | succ j ih =>
          intro i hij h1
          rw [← hedge i (by omega) _ (Or.inl rfl) (hin _ (by omega) (by omega)), h.rung i (by omega),
            ← hD.upper (corner hc o i 3) (by rw [hcol]; rfl), (h.faceNext_rung (by omega)).1,
            (h.flat_next hD (show k < k + i by omega) (by omega)).1,
            show k + i + 1 = k + (i + 1) from rfl, ih (i + 1) (by omega) (by omega)]
      rw [hA, hB N 1 (by omega) le_rfl]
  by_cases h1 : d = corner hc o 1 2
  · subst h1
    rw [faceNext_corner_two, f0, hAB]
  by_cases h2 : d = corner hc o k 0
  · subst h2
    rw [faceNext_corner_zero, e0, hAB]
  exact h.flat_faceNext hd hD h1 h2

/-- **The block of the first arc in the changed basis** counts the functions of index one of the
mirror code without its first arc. -/
theorem conj_apply_inside (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hd : IsDeletable (isDartCode_mirror hc)
      (outsideArc (isDartCode_mirror hc) (mirrorDart hc o k) (L - k)) (mirrorBase P))
    (hB : IsBinary hc P) {u v : Gen circ} (hu : InFirstArc h u) (hv : InFirstArc h v) :
    (changeBasis h * countMatrix hc P * changeBasis h) u v =
      ((flatOne (isDartCode_mirror hc)
        (outsideArc (isDartCode_mirror hc) (mirrorDart hc o k) (L - k)) (mirrorBase P)
          v.1 u.1).ncard : ZMod 2) := by
  rw [← conj_apply_outside (h.mirror hP) hd hB.mirror
    (by rwa [inFirstArc_mirror_iff h hP, not_not]) (by rwa [inFirstArc_mirror_iff h hP, not_not]),
    changeBasis_mirror h hP, countMatrix_mirror, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    Matrix.transpose_apply, Matrix.mul_assoc]

end FloerAnalysis.Gadget
