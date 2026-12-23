/-
A chord whose two feet are the only feet in an arc of the circle is isolated.
-/
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.ChordDiagram.NeighbouringFeet

/-!
# A chord whose feet are alone in an arc

Let chords be given by the real coordinates of their feet on a circle of length `T`.  If the two
feet of a chord lie in an arc of the circle, in any order and perhaps at one point, and no other
foot lies in this arc, then the chord diagram has an isolated chord.  The arc may pass the point of
the circle at which the coordinates begin.

## Main results

* `ChordDiagram.hasIsolatedChord_of_arc`: a chord whose feet are alone in an arc is isolated.
-/

open Set

namespace ChordDiagram

variable {m : ℕ}

/-- Coordinates in a window whose length is that of the circle may be replaced by the coordinates
in another window. -/
theorem ofEndpoints_window {T : ℝ} (hT : 0 < T) {x : Fin m → Bool → ℝ} {σ : ℝ}
    (hx : ∀ i b, x i b ∈ Ico σ (σ + T)) (a : ℝ) :
    ofEndpoints (fun i b => ((0 : Fin 1), x i b)) =
      ofEndpoints fun i b => ((0 : Fin 1), toIcoMod hT a (x i b)) := by
  have h1 := ofEndpoints_toIcoMod hT (fun i b => ((0 : Fin 1), x i b)) fun _ => σ
  have h2 := ofEndpoints_toIcoMod hT (fun i b => ((0 : Fin 1), x i b)) fun _ => a
  simp only [(toIcoMod_eq_self hT).2 (hx _ _)] at h1
  exact h1.trans h2.symm

/-- **A chord whose feet are alone in an arc is isolated.**  Let the coordinates of the feet be in
a window whose length is the length `T` of the circle, let both feet of the chord `j` lie in the
arc `[a, b]` of the circle, shorter than the circle, and let no foot of another chord lie there.
Then the chord diagram has an isolated chord. -/
theorem hasIsolatedChord_of_arc {T : ℝ} (hT : 0 < T) {x : Fin m → Bool → ℝ} {σ : ℝ}
    (hx : ∀ i b, x i b ∈ Ico σ (σ + T)) (j : Fin m) {a b : ℝ} (hab : b < a + T)
    (hj : ∀ c, ∃ k : ℤ, x j c + k * T ∈ Icc a b)
    (h : ∀ i c, i ≠ j → ∀ k : ℤ, x i c + k * T ∉ Icc a b) :
    (ofEndpoints fun i c => ((0 : Fin 1), x i c)).HasIsolatedChord := by
  -- with the coordinates that begin at `a`, the feet of `j` are at most `b`, the others are not
  have h1 (c) : toIcoMod hT a (x j c) ≤ b := by
    obtain ⟨k, hk⟩ := hj c
    rw [← toIcoMod_add_zsmul hT a (x j c) k, zsmul_eq_mul,
      (toIcoMod_eq_self hT).2 ⟨hk.1, hk.2.trans_lt hab⟩]
    exact hk.2
  have h2 (i c) (hi : i ≠ j) : b < toIcoMod hT a (x i c) := by
    refine not_le.1 fun hle => h i c hi (-toIcoDiv hT a (x i c)) ?_
    rw [show x i c + ((-toIcoDiv hT a (x i c) : ℤ) : ℝ) * T = toIcoMod hT a (x i c) by
      rw [toIcoMod, zsmul_eq_mul, Int.cast_neg]; ring]
    exact ⟨left_le_toIcoMod hT a _, hle⟩
  rw [ofEndpoints_window hT hx a]
  refine hasIsolatedChord_ofEndpoints_of_notMem_uIcc _ j 0 (fun _ => rfl) fun i c hi _ hz => ?_
  exact (h2 i c hi).not_ge ((mem_uIcc.1 hz).elim (fun hz => hz.2.trans (h1 true))
    fun hz => hz.2.trans (h1 false))

end ChordDiagram
