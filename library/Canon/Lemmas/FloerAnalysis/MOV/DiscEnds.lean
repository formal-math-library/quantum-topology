/-
The ends of the diameter of the unit disc and the maps of the disc with given values there.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# The ends of the diameter of the disc

A disc between a surface and a knot has its two corners at the ends of the diameter of the unit
disc.  Of two such discs with the same two corners one can be reflected, so that the corners lie at
the same ends.

## Main definitions and results

* `FloerAnalysis.MOV.discEnd`: a point of the unit circle as a point of the disc.
* `FloerAnalysis.MOV.norm_eq_one_and_im_eq_zero_iff`: the ends of the diameter.
* `FloerAnalysis.MOV.exists_sameEnds`: the reflection.
-/

noncomputable section

open Set Function Metric Topology

namespace FloerAnalysis.MOV

/-- A point of the unit circle as a point of the closed disc. -/
def discEnd (c : ℂ) (hc : ‖c‖ = 1) : closedBall (0 : ℂ) 1 :=
  ⟨c, by rw [mem_closedBall_zero_iff, hc]⟩

/-- The points of the unit circle on the real line are the ends of the diameter. -/
theorem norm_eq_one_and_im_eq_zero_iff {x : ℂ} : ‖x‖ = 1 ∧ x.im = 0 ↔ x = -1 ∨ x = 1 := by
  constructor
  · rintro ⟨hn, him⟩
    have hre : x.re ^ 2 = 1 := by
      have := Complex.sq_norm x
      rw [hn, Complex.normSq_apply, him] at this
      linarith
    exact (sq_eq_one_iff.1 hre).symm.imp (fun h => Complex.ext (by simp [h]) (by simp [him]))
      fun h => Complex.ext (by simp [h]) (by simp [him])
  · rintro (rfl | rfl)
    · exact ⟨by rw [norm_neg, norm_one], by simp⟩
    · exact ⟨norm_one, by simp⟩

/-- The reflection of the disc in the imaginary axis. -/
private def mirror (x : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨-starRingEnd ℂ (x : ℂ), mem_closedBall_zero_iff.2
    (by rw [norm_neg, Complex.norm_conj]; exact mem_closedBall_zero_iff.1 x.2)⟩

private theorem mirror_mirror (x : closedBall (0 : ℂ) 1) : mirror (mirror x) = x :=
  Subtype.ext (by simp [mirror])

/-- Two maps of the disc with the same two values at the ends of its diameter can be made equal
there by a reflection of the second. -/
theorem exists_sameEnds {X : Type*} [TopologicalSpace X] {D D' : closedBall (0 : ℂ) 1 → X}
    (hD : Injective D) (hD' : IsEmbedding D')
    (h : ∀ x, D x ∈ ({D' (discEnd (-1) (by simp)), D' (discEnd 1 (by simp))} : Set X) ↔
      (x : ℂ) = -1 ∨ (x : ℂ) = 1) :
    ∃ E, IsEmbedding E ∧ range E = range D' ∧
      (∀ x : closedBall (0 : ℂ) 1, ∃ y : closedBall (0 : ℂ) 1,
        E x = D' y ∧ ‖(y : ℂ)‖ = ‖(x : ℂ)‖ ∧ (y : ℂ).im = (x : ℂ).im) ∧
      E (discEnd (-1) (by simp)) = D (discEnd (-1) (by simp)) ∧
      E (discEnd 1 (by simp)) = D (discEnd 1 (by simp)) := by
  have hne : D (discEnd (-1) (by simp)) ≠ D (discEnd 1 (by simp)) := fun he => by
    have := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) (hD he)
    simp [discEnd] at this
    linarith
  have ha := (h (discEnd (-1) (by simp))).2 (Or.inl rfl)
  have hb := (h (discEnd 1 (by simp))).2 (Or.inr rfl)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · exact ⟨D', hD', rfl, fun x => ⟨x, rfl, rfl, rfl⟩, ha.symm, hb.symm⟩
  · have hm : Continuous mirror := Continuous.subtype_mk
      (Complex.continuous_conj.comp continuous_subtype_val).neg _
    refine ⟨D' ∘ mirror, hD'.comp (Homeomorph.mk
      ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩ hm hm).isEmbedding,
      Surjective.range_comp (fun x => ⟨mirror x, mirror_mirror x⟩) D',
      fun x => ⟨mirror x, rfl, by simp [mirror], by simp [mirror]⟩, ?_, ?_⟩
    · rw [ha]
      exact congrArg D' (Subtype.ext (by simp [mirror, discEnd]))
    · rw [hb]
      exact congrArg D' (Subtype.ext (by simp [mirror, discEnd]))
  · exact absurd (ha.trans hb.symm) hne

end FloerAnalysis.MOV

end
