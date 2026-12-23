/-
The signed numbers of the pattern of flat discs with sides.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandClassMap
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# Signed numbers of flat discs

On the pattern of numbers of flat discs with a side on each disc, the signed number of points of
a dart is the signed number of the discs between the two corners at its ends.

## Main results

* `LowDimensionalTopology.Tower.signedCount_sideSign`: the two numbers are equal.
* `LowDimensionalTopology.Tower.intCast_eq_signedDiscs`: values of the signed numbers on the darts are
  those of the signed discs.

This file contains auxiliary lemmas only.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex NormalSurfaces.Knottedness.Simplicial

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} {h : IsStageData v}
  {x : Fin n × Fin 10 → ℕ} (hx : IsLabelledNumbers v x) (σ : Fin n → Fin 7 → ℕ → Bool)

/-- **The signed number of a dart is that of the discs between its ends.** -/
theorem signedCount_sideSign (d : Fin h.simplicialComplex.size) :
    ((h.numbersPattern hx).signedCount (h.sideSign hx σ) d : ℝ) =
      signedDiscs x (fun t k j => if σ t k j then 1 else -1) (h.dartCoord d).1 (h.dartCoord d).2.1
        (far (h.dartCoord d).2) := by
  classical
  set t := (h.dartCoord d).1
  set a := (h.dartCoord d).2.1
  set b := far (h.dartCoord d).2
  let T := Finset.univ.sigma fun k : Fin 7 => Finset.range (x (t, k.castLE (by norm_num)))
  let f : (Σ _ : Fin 7, ℕ) → ℝ := fun u => (if σ t u.1 u.2 then 1 else -1) *
    ((if b ∈ separatedCorners u.1 then 0 else 1) - if a ∈ separatedCorners u.1 then 0 else 1)
  rw [show signedDiscs x _ t a b = ∑ u ∈ T, f u by rw [Finset.sum_sigma]; rfl,
    Pattern.signedCount, Int.cast_sum]
  refine Finset.sum_bij_ne_zero
    (fun i _ _ => ⟨(h.pointDisc hx ⟨d, i⟩).1, (h.pointDisc hx ⟨d, i⟩).2⟩)
    (fun i _ _ => Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 (h.discLevel_pointDisc hx ⟨d, i⟩).1⟩)
    (fun i _ _ j _ _ e => ?_) (fun u hu hne => ?_) fun i _ _ => ?_
  · have := h.eq_of_pointDisc_eq hx (p := ⟨d, i⟩) (q := ⟨d, j⟩) rfl
      (Prod.ext (congrArg Sigma.fst e) (by simpa using (Sigma.mk.inj e).2))
    exact eq_of_heq (Sigma.mk.inj this).2
  · obtain ⟨k, j⟩ := u
    have hsep : a ∈ separatedCorners k ↔ b ∉ separatedCorners k := by
      by_cases ha : a ∈ separatedCorners k <;> by_cases hb : b ∈ separatedCorners k
      all_goals simp_all [f]
    obtain ⟨i, hi⟩ :=
      h.exists_pointDisc_eq hx d (Finset.mem_range.1 (Finset.mem_sigma.1 hu).2) hsep
    exact ⟨i, Finset.mem_univ _, by cases h.sideSign hx σ ⟨d, i⟩ <;> simp [Pattern.sideSign],
      Sigma.ext (congrArg Prod.fst hi) (heq_of_eq (congrArg Prod.snd hi))⟩
  · have hsep := (h.val_add_eq_of_pointDisc hx ⟨d, i⟩).1
    show ((Pattern.sideSign (σ t _ _ == decide (a ∈ _)) : ℤ) : ℝ) = _
    by_cases ha : a ∈ separatedCorners (h.pointDisc hx ⟨d, i⟩).1
    · cases hσ : σ t (h.pointDisc hx ⟨d, i⟩).1 (h.pointDisc hx ⟨d, i⟩).2 <;>
        simp [f, Pattern.sideSign, ha, hsep.1 ha, hσ, b]
    · cases hσ : σ t (h.pointDisc hx ⟨d, i⟩).1 (h.pointDisc hx ⟨d, i⟩).2 <;>
        simp [f, Pattern.sideSign, ha, not_not.1 (mt hsep.2 ha), hσ, b]

/-- Values of the signed numbers on the darts are those of the signed discs. -/
theorem intCast_eq_signedDiscs {z : Fin N → Fin N → ℤ} (hz₀ : ∀ t a, z (v t a) (v t a) = 0)
    (hz : ∀ d, (h.numbersPattern hx).signedCount (h.sideSign hx σ) d =
      z (h.vertexLabel (h.simplicialComplex.vertexOf d))
        (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d))))
    (t : Fin n) (a b : Fin 4) :
    (z (v t a) (v t b) : ℝ) =
      signedDiscs x (fun t k j => if σ t k j then 1 else -1) t a b := by
  by_cases hab : b = a
  · subst hab
    simp [signedDiscs, hz₀]
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hab
  obtain ⟨d, hd⟩ : ∃ d, h.dartCoord d = (t, (a, i)) :=
    (edgeDartEquiv n).surjective (t, (a, i))
  have := signedCount_sideSign hx σ d
  rw [hz d, h.vertexLabel_vertexOf, h.vertexLabel_vertexOf_flip] at this
  rw [hd, show edgeDartEquiv n d = (t, (a, i)) from hd, show far (a, i) = b from hi] at this
  exact this

end LowDimensionalTopology.Tower
