/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles

/-!
# The middles on the outer end of the collar of a segment

A middle of a side or a triangle on the outer end of the collar of the double is over a half of a
gap, on the edge of the outer end or of a triangle at a slit, or one of the halves of a slit,
where the collar has no thickness.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.eq_of_eq_outerNames`: values that agree at these agree on the
  outer end.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar.Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n) {J I₀ : Type*}

/-- **Values on the outer end are those at its names and at the slits.** -/
theorem eq_of_eq_outerNames {μ μ' : (s.doublePattern w).Space → J}
    {r r' : (s.doublePattern w).Space → I₀}
    (hhalf : ∀ h u,
      μ (s.edgePoint w (.inr (.inl (h, u)))) = μ' (s.edgePoint w (.inr (.inl (h, u)))))
    (hgap : ∀ g, μ (s.edgePoint w (.inr (.inr (g, true)))) =
      μ' (s.edgePoint w (.inr (.inr (g, true)))))
    (hslit : ∀ j b e, μ (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0)) =
      μ' (s.innerSide w ((j, .inl b), e) (bif b then 2 else 0)))
    (htri : ∀ j b e, r (s.facePoint w (.inl ((j, .inl b), e))) =
      r' (s.facePoint w (.inl ((j, .inl b), e))))
    (hout : ∀ h, r (s.facePoint w (.inr (.inl h))) = r' (s.facePoint w (.inr (.inl h))))
    (y : s.DoublePoint) :
    ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).edgeCentres →
        μ ((s.doublePattern w).outer y) = μ' ((s.doublePattern w).outer y)) ∧
      ((s.doublePattern w).outer y ∈ ((s.doublePattern w).collarSystem id).faceCentres →
        r ((s.doublePattern w).outer y) = r' ((s.doublePattern w).outer y)) := by
  have hy : (s.weights w ((s.doublePattern w).outer y)).1 =
      (s.weights w ((s.doublePattern w).outer y)).2.1 +
        (s.weights w ((s.doublePattern w).outer y)).2.2 :=
    rfl
  constructor <;> intro hp
  · rcases (s.mem_edgeCentres_iff w _).1 hp with ⟨x, hx⟩ | ⟨d, l, hl⟩
    · rw [← hx, weights_edgePoint] at hy
      rw [← hx]
      rcases x with (_ | _) | ⟨h, u⟩ | ⟨g, (_ | _)⟩
      · norm_num at hy
      · norm_num at hy
      · exact hhalf h u
      · norm_num at hy
      · exact hgap g
    · rw [← hl] at hy ⊢
      obtain ⟨⟨j, b | b⟩, e⟩ := d
      · obtain rfl : l = bif b then 2 else 0 := by
          cases b <;> fin_cases l <;> simp [weights, coe_innerSide, weight_doubleTri, cellCorner,
            FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two, barycenter_coe, Fin.succAbove]
            at hy ⊢ <;> norm_num at hy
        exact hslit j b e
      · fin_cases l <;> simp [weights, coe_innerSide, weight_doubleTri, cellCorner,
          FieldTheoryResults.Orbifold.map_coord, Fin.sum_univ_two, barycenter_coe, Fin.succAbove] at hy <;>
          norm_num at hy
  · rcases (s.mem_faceCentres_iff w _).1 hp with ⟨x, hx⟩ | ⟨d, hl⟩
    · rw [← hx, weights_facePoint] at hy
      rw [← hx]
      rcases x with ⟨⟨j, b | b⟩, e⟩ | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩
      · exact htri j b e
      · norm_num [cellCorner] at hy
      · exact hout h
      all_goals norm_num at hy
    · rw [← hl] at hy
      obtain ⟨⟨j, (_ | _) | b⟩, e⟩ := d <;>
        simp [weights, innerMiddle, Pattern.inner, weight_doubleTri, cellCorner,
          barycenter_coe] at hy <;> norm_num at hy

end FieldTheoryResults.PinchCollar.Segment

end
