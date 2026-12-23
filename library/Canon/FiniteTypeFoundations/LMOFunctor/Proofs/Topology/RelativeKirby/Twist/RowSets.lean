/-
The sets of points and framings of a twist pair near the level of its circle.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.StandardFamily

/-!
# The sets of a twist pair

The oriented points and the framing of the first tangle of a twist pair in standard position are
those of the circle and of the other components, and a copy of a tangle has those of the tangle.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsStandardTwist.mem_orientedCarrier_iff`
* `StatementNotions.BlowDown.IsImageUnder.jets_eq`
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

variable {a k : ℕ} {R R' : FramedTangleB a k}

/-- A copy has the same jets. -/
theorem IsImageUnder.jets_eq (h : IsImageUnder id R R') : R'.jets = R.jets := by
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (R'.arc i) t = deriv (R.arc i) t := fun i t ht => by
    rw [h.deriv_arc (fun p _ => differentiableAt_id) i ht, fderiv_id]
    rfl
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact Or.inl ⟨i, t, ht, Prod.ext (h.arc i t ht).1 (hd i t ht)⟩
    · refine Or.inr ⟨j, t, ?_⟩
      rw [show R'.circle j = R.circle j from funext fun s => (h.circle j s).1]
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact Or.inl ⟨i, t, ht, Prod.ext (h.arc i t ht).1.symm (hd i t ht).symm⟩
    · refine Or.inr ⟨j, t, ?_⟩
      rw [show R'.circle j = R.circle j from funext fun s => (h.circle j s).1]

/-- A copy has the same oriented points. -/
theorem IsImageUnder.orientedCarrier_eq (h : IsImageUnder id R R') :
    R'.toTangleB.orientedCarrier = R.toTangleB.orientedCarrier := by
  ext q
  rw [h.mem_orientedCarrier_iff fun p _ => differentiableAt_id]
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq, exists_eq_right']

/-- A copy has the same framing. -/
theorem IsImageUnder.framing_eq (h : IsImageUnder id R R') : R'.framing = R.framing := by
  ext q
  rw [h.mem_framing_iff]
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq, exists_eq_right']

/-- A tangle is a copy of itself. -/
theorem isImageUnder_id (R : FramedTangleB a k) : IsImageUnder id R R :=
  ⟨⟨rfl, rfl⟩, fun i t _ => ⟨rfl, by rw [fderiv_id]; rfl⟩,
    fun j t => ⟨rfl, by rw [fderiv_id]; rfl⟩⟩

end StatementNotions.BlowDown

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ} {x₀ r z₁ d : ℝ} {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
  {j : Fin (k + 1)} {ε : ℤ}

/-- The oriented points of the first tangle of a standard twist pair. -/
theorem IsStandardTwist.mem_orientedCarrier_iff (h : IsStandardTwist S S' j ε x₀ r z₁ d)
    {q : P3 × P3} : q ∈ S.toTangleB.orientedCarrier ↔
      q ∈ (dropCircle S j).toTangleB.orientedCarrier ∨ q ∈ ringRays x₀ r z₁ 1 := by
  have hr : 0 < 2 * π * r := mul_pos two_pi_pos h.pos.1
  have hj : ∀ t, deriv (S.circle j) t =
      (2 * π * r) • (-sin (2 * π * t), cos (2 * π * t), (0 : ℝ)) := fun t => by
    rw [show S.circle j = ringPoint x₀ r z₁ from funext h.circle_eq]
    exact (hasDerivAt_ringPoint ..).deriv
  constructor
  · rintro (hq | ⟨l, t, c, hc, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
      · refine Or.inr ⟨t, c * (2 * π * r), mul_pos hc hr, ?_⟩
        rw [h.circle_eq, hj, smul_smul, Int.cast_one, mul_one]
      · exact Or.inl (Or.inr ⟨l', t, c, hc, rfl⟩)
  · rintro ((hq | ⟨l, t, c, hc, rfl⟩) | ⟨t, c, hc, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨j.succAbove l, t, c, hc, rfl⟩
    · refine Or.inr ⟨j, t, c / (2 * π * r), div_pos hc hr, ?_⟩
      rw [h.circle_eq, hj, smul_smul, div_mul_cancel₀ _ hr.ne', Int.cast_one, mul_one]

/-- The framing of the first tangle of a standard twist pair. -/
theorem IsStandardTwist.mem_framing_iff (h : IsStandardTwist S S' j ε x₀ r z₁ d) {q : P3 × P3} :
    q ∈ S.framing ↔ q ∈ (dropCircle S j).framing ∨ q ∈ ringFrames x₀ r z₁ d ε := by
  constructor
  · rintro (hq | ⟨l, t, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
      · exact Or.inr ⟨t, by rw [h.circle_eq, h.frame_eq]⟩
      · exact Or.inl (Or.inr ⟨l', t, rfl⟩)
  · rintro ((hq | ⟨l, t, rfl⟩) | ⟨t, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨j.succAbove l, t, rfl⟩
    · exact Or.inr ⟨j, t, by rw [h.circle_eq, h.frame_eq]⟩

/-- The other components of a standard twist pair are off the wall. -/
theorem IsStandardTwist.notMem_wall (h : IsStandardTwist S S' j ε x₀ r z₁ d) :
    ∀ p ∈ (dropCircle S j).carrier, p ∉ ringWall x₀ r z₁ d := by
  rintro p (hp | hp)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact (h.arc i t ht).1
  · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hp
    exact (h.circle l t).1

end FiniteTypeFoundations.RelativeKirby

end
