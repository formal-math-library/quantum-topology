/-
A crosscut of the first square of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedSquare
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A crosscut of the first square

The first square of a strip is a closed disc, and a chord of it from the middle of one lower
side to the middle of the other resolves the strip.

## Main results

* `FloerAnalysis.BDC.exists_isResolution`: a crosscut for every strip.
-/

noncomputable section

open Set Function Metric HeegaardFloer

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}

/-- **Every strip of a code with cells has a crosscut.** -/
theorem exists_isResolution (C : CellModel S a b w edge circ P pt c arc)
    (h : IsStrip hc o P L k N) (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) :
    ∃ γ : ℝ → Y, IsResolution S a b w P pt c arc hc o L k N γ (1 / 2) (1 / 2) := by
  obtain ⟨hface, -, hcard, hinj⟩ := faceOf_firstSquare h
  obtain ⟨G, hG, hGi, hGb, hGr⟩ := C.cell (corner hc o k 0)
    (h.off 1 le_rfl h.one_le _ (by simp [square])) (hface ▸ hinj)
  rw [hface, hcard] at hGr
  set p : ℂ := Surface.rim 4 ((2 : ℕ) + 1 / 2)
  set q : ℂ := Surface.rim 4 ((0 : ℕ) + 1 / 2)
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hq : G q = arc (pos hc o k) (1 / 2) := by
    rw [← corner_zero hc o k]
    exact hGr 0 (by norm_num) _ hI
  have hp : G p = arc (pos hc o 0) (1 / 2) := by
    have e2 : (faceNext edge)^[2] (corner hc o k 0) = corner hc o 1 2 := by
      obtain ⟨-, -, e3, e4⟩ := h.faceNext_square (i := 0) h.one_le
      simp only [Nat.zero_add, Nat.add_zero] at e3 e4
      simp [e3, e4]
    refine (hGr 2 (by norm_num) _ hI).trans ?_
    rw [e2, show corner hc o 1 2 = edge (pos hc o 0) from (edge_pos hc o 0).symm,
      C.arc_edge _ _ hI]
    norm_num
  have hne : p ≠ q := fun e => by
    have := (Surface.eq_of_rim_eq (n := 4) (by norm_num) (by norm_num)
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hI e).1
    omega
  set f : ℝ → ℂ := fun t => (1 - t) • p + t • q
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ closedBall (0 : ℂ) 1 := fun t ht =>
    convex_closedBall (0 : ℂ) 1 (Surface.rim_mem_closedBall _ _) (Surface.rim_mem_closedBall _ _)
      (by linarith [ht.2]) ht.1 (by ring)
  refine ⟨G ∘ f,
    { cells := C, strip := h, sat := hsat
      continuousOn := hG.comp (by fun_prop) hmem
      injOn := hGi.comp (fun s _ t _ e => ?_) hmem
      mem₀ := by norm_num, mem₁ := by norm_num
      zero := by simpa [f] using hp
      one := by simpa [f] using hq
      inner := fun t ht => hGb ▸ mem_image_of_mem G ?_ }⟩
  · have he : (s - t) • (q - p) = 0 := by
      simp only [f] at e
      rw [← sub_eq_zero] at e
      rw [← e]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 he).resolve_right (sub_ne_zero.2 hne.symm))
  · exact combo_mem_ball_of_ne (Surface.rim_mem_closedBall _ _) (Surface.rim_mem_closedBall _ _)
      hne (by linarith [ht.2]) ht.1 (by ring)

end FloerAnalysis.BDC

end
