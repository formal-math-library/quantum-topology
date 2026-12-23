/-
The closed braid of a word on one more strand.
-/
import Canon.Lemmas.Braid.ClosedBraid.LiftedStrand
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.Isotopy

/-!
# An idle innermost strand

The closed braid of a word read on one more strand is the closed braid of the word, moved away from
the axis by one, together with a round circle about the axis inside it, over which nothing lies.

## Main results

* `Braid.IsClosedBraidFrom.exists_innerStrand`: this closed braid.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid

variable {n : ℕ}

/-- A word read on one more strand has a closed braid of which the new component `j₀` is the
unknot, the others are isotopic to the closed braid of the word, and the pictures of the two parts
in the plane do not meet. -/
theorem IsClosedBraidFrom.exists_innerStrand {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f C) (j₀ : Fin (m + 1)) :
    ∃ C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1),
      IsClosedBraidFrom (w.map liftLetter) (j₀.insertNth (Fin.last n) fun c => (f c).castSucc) C' ∧
        (∀ i s t, Diagram.vertProj (C' (j₀.succAbove i) s) ≠ Diagram.vertProj (C' j₀ t)) ∧
          (C'.sublink (Fin.succAboveEmb j₀)).IsotopicB C ∧ C'.component j₀ = Knot.unknot := by
  obtain ⟨hf, hC⟩ := h
  set g : Fin (m + 1) → Fin (n + 1) := j₀.insertNth (Fin.last n) fun c => (f c).castSucc with hg
  have hg₀ : g j₀ = Fin.last n := by simp [hg]
  have hg₁ : ∀ c, g (j₀.succAbove c) = (f c).castSucc := fun c => by simp [hg]
  have hne : ∀ c, ¬ (strandPerm (w.map liftLetter)).SameCycle (g (j₀.succAbove c)) (Fin.last n) :=
    fun c h => Fin.castSucc_ne_last (f c)
      ((sameCycle_map_liftLetter_last w).1 h.symm |>.trans (hg₁ c)).symm
  have hg' : ∀ k, ∃! c, (strandPerm (w.map liftLetter)).SameCycle (g c) k := by
    intro k
    induction k using Fin.lastCases with
    | last =>
      refine ⟨j₀, hg₀ ▸ Equiv.Perm.SameCycle.refl _ _, fun c hc => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ c with rfl | ⟨c, rfl⟩
      · rfl
      · exact absurd hc (hne c)
    | cast k =>
      obtain ⟨c, hc, hu⟩ := hf k
      refine ⟨j₀.succAbove c, ?_, fun c' hc' => ?_⟩
      · show (strandPerm _).SameCycle (g _) _
        rw [hg₁]
        exact (sameCycle_map_liftLetter_castSucc w _ _).2 hc
      rcases Fin.eq_self_or_eq_succAbove j₀ c' with rfl | ⟨c', rfl⟩
      · rw [hg₀, sameCycle_map_liftLetter_last] at hc'
        exact absurd hc'.symm (Fin.castSucc_ne_last k)
      · rw [hg₁, sameCycle_map_liftLetter_castSucc] at hc'
        rw [hu c' hc']
  have hper : Function.minimalPeriod (strandPerm (w.map liftLetter)) (Fin.last n) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (strandPerm_map_liftLetter_last w)
  refine ⟨closedBraid _ g hg', isClosedBraidFrom_closedBraid _ g hg', fun i s t e => ?_, ?_, ?_⟩
  · rw [closedBraid_apply, closedBraid_apply, hg₀, hg₁, strandPos_map_liftLetter_castSucc,
      strandPos_map_liftLetter_last, vertProj_cyl, vertProj_cyl] at e
    set r := (strandPos w (f i)
      (Function.minimalPeriod (strandPerm (w.map liftLetter)) (f i).castSucc * s)).1 with hr
    have hr1 : 1 ≤ r := one_le_strandPos_fst w _ _
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at e0 e1
    set a := (Function.minimalPeriod (strandPerm (w.map liftLetter)) (f i).castSucc : ℝ) * s
    set b := (Function.minimalPeriod (strandPerm (w.map liftLetter)) (Fin.last n) : ℝ) * t
    have hsq : (r + 1) ^ 2 = 1 := by
      linear_combination ((r + 1) * Real.cos a + Real.cos b) * e0 +
        ((r + 1) * Real.sin a + Real.sin b) * e1 - (r + 1) ^ 2 * Real.sin_sq_add_cos_sq a +
        Real.sin_sq_add_cos_sq b
    nlinarith
  · refine (isotopic_of_strand_segment (strandPerm w) f hf (strandPos w)
      (fun k θ => ((strandPos w k θ).1 + 1, (strandPos w k θ).2)) (contDiff_strandPos w)
      (fun k => ((contDiff_strandPos w k).fst.add contDiff_const).prodMk
        (contDiff_strandPos w k).snd)
      (strandPos_add_two_pi w) (fun k θ => by simp only [strandPos_add_two_pi])
      (fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ))
      (fun k θ => by have := one_le_strandPos_fst w k θ; dsimp only; linarith)
      (fun a _ θ k l hkl e => hkl (strandPos_injective w θ ?_)) C _ hC fun c t => ?_).symm
    · have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
      exact Prod.ext (by linarith) (by linarith)
    · show closedBraid _ g hg' (j₀.succAbove c) t = _
      rw [closedBraid_apply, hg₁, strandPos_map_liftLetter_castSucc,
        minimalPeriod_map_liftLetter_castSucc]
  · refine Knot.Link.ext fun i t => ?_
    show closedBraid _ g hg' j₀ t = _
    rw [closedBraid_apply, hg₀, strandPos_map_liftLetter_last, hper]
    simp [cyl, Knot.unknot, Knot.Link.ofContDiff_apply, Knot.unknotCurve]

end Braid
