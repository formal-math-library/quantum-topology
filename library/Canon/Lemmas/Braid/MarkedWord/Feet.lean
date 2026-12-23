/-
The chord diagram of a marked word from the cyclic order of its feet.
-/
import Canon.Lemmas.Braid.MarkedWord
import Canon.Lemmas.Vassiliev.ParamDiagram

/-!
# The chord diagram of a marked word from the cyclic order of its feet

`Braid.MarkedWord.IsMarked.chordDiagramFrom_eq_paramDiagram`: if the feet of the chords of a
marked word with one cycle come, up to the exchange of the two feet of some chords, in the cyclic
order of given parameters on the circle `ℝ / 2πℤ`, the chord diagram of the word is the diagram
of these parameters.
-/

namespace Braid.MarkedWord

variable {n k : ℕ}

/-- **The chord diagram of a marked word from the cyclic order of its feet.** Let `w` be a
marked word whose strands form one cycle.  If the feet of its chords, after the exchange of the
two feet of the chords `j` with `f j` true, come in the order in which the parameters `u j s`
come in the window `[σ, σ + 2π)` of the circle, the chord diagram of `w` is the diagram of the
parameters `u`. -/
theorem IsMarked.chordDiagramFrom_eq_paramDiagram {w : MarkedWord n k} (hw : w.IsMarked)
    {x₀ : Fin n} (hx₀ : ∀ x, w.perm.SameCycle x₀ x) {u : Fin k → Bool → ℝ} (σ : ℝ)
    (f : Fin k → Bool)
    (h : ∀ j s j' s', w.foot x₀ j (xor (f j) s) ≤ w.foot x₀ j' (xor (f j') s') ↔
      toIcoMod Real.two_pi_pos σ (u j s) ≤ toIcoMod Real.two_pi_pos σ (u j' s')) :
    w.chordDiagramFrom x₀ = Vassiliev.paramDiagram u := by
  have h1 : w.chordDiagramFrom x₀ = ChordDiagram.ofEndpoints fun j b =>
      ((0 : Fin 1), (w.foot x₀ j (xor (f j) b) : ℝ)) := by
    have h2 := ChordDiagram.ofEndpoints_relabel
      (fun j b => ((0 : Fin 1), (w.foot x₀ j b : ℝ)))
      (fun j s j' s' he => hw.foot_injective x₀ hx₀ (by
        have h3 : ((w.foot x₀ j s : ℕ) : ℝ) = (w.foot x₀ j' s' : ℕ) := congrArg Prod.snd he
        exact_mod_cast h3)) 1 f
    simpa [chordDiagramFrom] using h2.symm
  rw [h1, Vassiliev.paramDiagram_eq_toIcoMod u σ]
  refine ChordDiagram.ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
  have h4 := h j s j' s'
  simp only [Nat.cast_le]
  exact h4

end Braid.MarkedWord
