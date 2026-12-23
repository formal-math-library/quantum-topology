/-
The closed braid of a pure word followed by the cycle word is the model knot.
-/
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ShortCircuitClosure.DepthStep
import Canon.Lemmas.Braid.ShortCircuitClosure.HeightStep
import Canon.Lemmas.Braid.ShortCircuitClosure.LoopHomotopy
import Canon.Lemmas.Braid.ShortCircuitClosure.Round

/-!
# The closed braid of a pure word and the cycle word

Let `v` be a pure word on `k + 1` strands and let the braid `Γ` on `2 * k + 1` strands carry `v`
in the box (`Braid.ShortCircuitClosure.IsBoxContent`).  The closed braid of `v` followed by the
cycle word is isotopic to the knot that follows the planar serpentine outside the box and runs
through the strands of `Γ` inside it.

## Main results

* `Braid.ShortCircuitClosure.minimalPeriod_strandPerm_append_cycleWord`: the strands of a pure
  word followed by the cycle word form one cycle.
* `Braid.ShortCircuitClosure.exists_isotopicB_curve`: the isotopy.  The closed braid is wound
  round the first axis along a homotopy of loops of configurations
  (`Braid.ShortCircuitClosure.confHomotopic_strandPos_loop`,
  `Braid.ShortCircuitClosure.exists_isotopicB_roundCurve_of_confHomotopic`); then its height
  (`Braid.ShortCircuitClosure.exists_isotopicB_midCurve`) and its depth
  (`Braid.ShortCircuitClosure.exists_isotopicB_model`) are moved to those of the model along
  segments.
-/

open scoped ContDiff Manifold

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-- The strands of a pure word followed by the cycle word form one cycle of length `k + 1`. -/
theorem minimalPeriod_strandPerm_append_cycleWord {v : List (Fin (k + 1 - 1) × Bool)}
    (hv : strandPerm v = 1) (b : Bool) (a : Fin (k + 1)) :
    Function.minimalPeriod (strandPerm (v ++ cycleWord b k)) a = k + 1 := by
  rw [strandPerm_append, hv, mul_one]
  exact minimalPeriod_eq_of_forall_sameCycle (sameCycle_strandPerm_cycleWord b k) a

/-- **The closed braid of a pure word followed by the cycle word is the model knot.** Let the
braid `Γ` on `2 * k + 1` strands carry the word `v` on `k + 1` strands in the box, and let `K` be
the closed braid of `v` followed by the cycle word, from the slot `0`. Then `K` is isotopic to the
knot that follows the planar serpentine outside the box and runs through the strands of `Γ`
inside it. -/
theorem exists_isotopicB_curve (hk : 1 ≤ k) {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
    {Γ : Fin (2 * k + 1) → ℝ → ℂ} (h : IsBoxContent v σ Γ)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosedBraidFrom (v ++ cycleWord false k) (fun _ => 0) K) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L ∧ ∀ t, L 0 t = BoxFamily.curve (planar k hk)
        ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 t := by
  have hloop := confHomotopic_strandPos_loop hk h
  obtain ⟨L₁, iso1, hL₁⟩ := exists_isotopicB_roundCurve_of_confHomotopic hk h.isBraidFamily
    (minimalPeriod_strandPerm_append_cycleWord h.strandPerm_eq_one false 0) hK hloop
  obtain ⟨L₂, iso2, hL₂⟩ := exists_isotopicB_midCurve hk h hloop.isConfLoop_right hL₁
  obtain ⟨L₃, iso3, hL₃⟩ := exists_isotopicB_model hk h hL₂
  exact ⟨L₃, (iso1.trans iso2).trans iso3, fun t => by rw [hL₃, curve_eq_model]⟩

end ShortCircuitClosure

end Braid
