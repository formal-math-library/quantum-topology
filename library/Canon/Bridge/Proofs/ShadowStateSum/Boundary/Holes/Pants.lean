import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Twists
import Canon.BordismPresentation.GenusZero.Proofs.Generation

/-!
# The pair of pants with free boundary circles

A homeomorphism of the plane that fixes the two holes and the outside of the model disc is a word
in the twists of the holes and the half twist exchanging them. With free boundary circles the
twists die and the half twist is the point reflection, which occurs an even number of times.

## Main results

* `Canon.isotopicThrough_keeping_pants`: such a homeomorphism is isotopic to the identity keeping
  the discs.
-/

open Set Metric
open BordismPresentation.GenusZero Surface
open scoped Real

noncomputable section

namespace Canon

/-- The two holes of the model disc and its radius form a layout. -/
theorem holeLayout_pants : HoleLayout (holePoint 2) (nodeRadius 2) where
  sep i j hij := le_trans (by norm_num) (two_le_norm_holeCentre_sub (Fin.val_ne_of_ne hij))
  inside i := by
    have h : ‖holePoint 2 i‖ ≤ (2 : ℝ) - 1 := norm_holeCentre_le i.2
    rw [nodeRadius_two]
    linarith
  real i := by simp [holePoint, holeCentre]
  pos := by rw [nodeRadius_two]; norm_num

/-- **The pair of pants.**  A homeomorphism fixing the outside and the holes is isotopic to the
identity through homeomorphisms that keep the discs. -/
theorem isotopicThrough_keeping_pants {g : ℂ ≃ₜ ℂ}
    (hg : g ∈ Homeomorph.fixing (heldSet (holePoint 2) (nodeRadius 2) (1 / 2))) :
    Homeomorph.IsotopicThrough (keepingGroup (holePoint 2) (nodeRadius 2)) g 1 := by
  set K := keepingGroup (holePoint 2) (nodeRadius 2)
  let ρ : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
  have hρρ : ρ * ρ = 1 := Homeomorph.ext fun z => neg_neg z
  have he : ∀ i : Fin 2, holePoint 2 i.rev = -holePoint 2 i := fun i => by
    fin_cases i <;> norm_num [holePoint, holeCentre]
  have hconj : ∀ {u : ℂ ≃ₜ ℂ}, Homeomorph.IsotopicThrough K u 1 →
      Homeomorph.IsotopicThrough K (ρ * u * ρ) 1 := fun {u} hu => by
    simpa [hρρ, ρ] using isotopicThrough_neg_conj Fin.rev he hu
  let S : Set (ℂ ≃ₜ ℂ) :=
    {w | Homeomorph.IsotopicThrough K w 1 ∨ Homeomorph.IsotopicThrough K (w * ρ) 1}
  have hgen : elementaryHomeos 2 ⊆ S := by
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain rfl : i = 0 := by omega
      have h0 := holeLayout_pants.isotopicThrough_turn_one (0 : Fin 2) (-π)
      have h1 := holeLayout_pants.isotopicThrough_turn_one (1 : Fin 2) (-π)
      have hT : Homeomorph.IsotopicThrough K
          (Planar.turnHomeo (nodeCentre 2 0 2) π (8 / 5) (7 / 4) * ρ) 1 := by
        rw [nodeCentre_self]
        refine isotopicThrough_pi_turn_one fun i => ?_
        have h : ‖holePoint 2 i‖ ≤ (2 : ℝ) - 1 := norm_holeCentre_le i.2
        linarith
      refine .inr ?_
      rw [show adjacentTwist 2 0 * ρ =
        (Planar.turnHomeo (nodeCentre 2 0 2) π (8 / 5) (7 / 4) * ρ) *
          (ρ * Planar.turnHomeo (holePoint 2 0) (-π) (1 / 2) (3 / 5) * ρ) *
          (ρ * Planar.turnHomeo (holePoint 2 1) (-π) (1 / 2) (3 / 5) * ρ) from
        Homeomorph.ext fun z => by simp [adjacentTwist, ρ, holePoint]]
      exact (hT.mul_one (hconj h0)).mul_one (hconj h1)
    · exact .inl (holeLayout_pants.isotopicThrough_turn_one (⟨j, hj⟩ : Fin 2) (2 * π))
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro a (ha | ha) b (hb | hb)
    · exact .inl (ha.mul_one hb)
    · exact .inr (by simpa [mul_assoc] using ha.mul_one hb)
    · refine .inr ?_
      have := ha.mul_one (hconj hb)
      rwa [show a * ρ * (ρ * b * ρ) = a * (ρ * ρ) * b * ρ by group, hρρ, mul_one] at this
    · refine .inl ?_
      have := ha.mul_one (hconj hb)
      rwa [show a * ρ * (ρ * (b * ρ) * ρ) = a * (ρ * ρ) * b * (ρ * ρ) by group, hρρ, mul_one,
        mul_one] at this
  have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
    rintro a (ha | ha)
    · exact .inl ha.inv_one
    · refine .inr ?_
      have := hconj ha.inv_one
      rwa [mul_inv_rev, inv_eq_of_mul_eq_one_right hρρ,
        show ρ * (ρ * a⁻¹) * ρ = ρ * ρ * a⁻¹ * ρ by group, hρρ, one_mul] at this
  obtain ⟨w, hw, hiso⟩ := exists_mem_closure_modelIsotopic le_rfl
    (mem_translatingGroup_iff_isModelHomeo.1 (fixing_heldSet_le hg))
  have hwS : w ∈ S := by
    clear hiso
    induction hw using Subgroup.closure_induction with
    | mem x hx => exact hgen hx
    | one => exact .inl (.refl (one_mem _))
    | mul a b _ _ ha hb => exact hmul a ha b hb
    | inv a _ ha => exact hinv a ha
  have h1 : Homeomorph.IsotopicThrough K (w⁻¹ * g) 1 := by
    refine isotopicThrough_mono fixing_heldSet_le_keepingGroup ?_
    rw [← compl_modelRegion]
    exact hiso
  have hwK : w ∈ K := by
    have := mul_mem (fixing_heldSet_le_keepingGroup hg) (inv_mem h1.mem_left)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  rcases hwS with h | h
  · simpa using h.mul_one h1
  · exfalso
    have hρ : ρ ∈ K := by
      have := mul_mem (inv_mem hwK) h.mem_left
      rwa [inv_mul_cancel_left] at this
    have := (hρ.2 0 (holePoint 2 0)).1.2 (by simp)
    norm_num [ρ, holePoint, holeCentre] at this

end Canon

end
