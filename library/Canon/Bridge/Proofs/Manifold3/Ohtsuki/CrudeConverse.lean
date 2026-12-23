import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingDiagonal
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingStart
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.TwistCircle
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Span

/-!
# Deep steps of the Y-graph filtration lie in given steps of the algebraically split one

An alternating sum over `2 j` insertions is the value of a state with `2 j` rings. Circles bring
the linking numbers of its meridians to the unit matrix, and then it is a combination of brackets
of algebraically split links with at least `j` components.

## Main results

* `Canon.BraidGroup.hasTwistCircles`
* `Canon.BraidGroup.yGraphFiltration_two_mul_le_algebraicallySplitFiltration`
-/

noncomputable section

namespace Canon.BraidGroup

/-- One or two strands of pure braids have circles of both signs around them. -/
theorem hasTwistCircles : HasTwistCircles := by
  intro n M hM η hη
  have hcard : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hcard with h | h | h
  · obtain rfl := Finset.card_eq_zero.1 h
    refine ⟨1, fun x φ => ?_, fun v _ => map_one _, fun p q _ => ?_, fun p => ?_⟩
    · simp [closureClass_inclusion _ _ hη, coe_pureInclusion]
    · exact (crossingCount_eq_zero_of_forgetStrand (map_one _) _).trans (by simp)
    · exact (crossingCount_eq_zero_of_forgetStrand (map_one _) _).trans (by simp)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨E, h₁, h₂, h₃⟩ := exists_twistCircle a hη
    refine ⟨E, fun x φ => by simpa using h₁ x φ,
      fun v hv => h₂ _ (by simpa using hv) (Fin.castSucc_ne_last v), fun p q hpq => ?_, fun p => ?_⟩
    · rw [h₃, if_neg fun e => ?_, if_neg fun e => ?_]
      · simp only [Finset.mem_singleton] at e
        exact hpq (e.1.trans e.2.symm)
      · rcases Sym2.eq_iff.1 e with ⟨-, h⟩ | ⟨-, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm
    · rw [h₃, Sym2.eq_swap]
      simp [eq_comm]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    obtain ⟨E, h₁, h₂, h₃⟩ := exists_twistCircle_pair hab hη
    refine ⟨E, fun x φ => by simpa using h₁ x φ, fun v hv => ?_, fun p q hpq => ?_, fun p => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact h₂ _ (by simpa using hv.1) (by simpa using hv.2) (Fin.castSucc_ne_last v)
    · rw [h₃]
      simp only [Sym2.eq_iff, Fin.castSucc_inj, Finset.mem_insert, Finset.mem_singleton,
        (Fin.castSucc_ne_last _).symm, and_false, or_self, if_false, zero_add]
      by_cases h : (p = a ∨ p = b) ∧ (q = a ∨ q = b)
      · rw [if_pos h, if_pos]
        · ring
        · rcases h with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all
      · rw [if_neg h, if_neg, mul_zero]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at h
    · rw [h₃]
      simp only [Sym2.eq_iff, Fin.castSucc_inj, Finset.mem_insert, Finset.mem_singleton,
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, false_and, and_false, false_or,
        or_false, if_false, mul_zero, add_zero, and_true]
      by_cases ha : p = a
      · subst ha; simp [hab, hab.symm]
      · by_cases hb : p = b
        · subst hb; simp [hab]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]

/-- A deep step of the Y-graph filtration lies in a given step of the algebraically split one. -/
theorem yGraphFiltration_two_mul_le_algebraicallySplitFiltration (j : ℕ) :
    yGraphFiltration ℚ (2 * j) ≤ algebraicallySplitFiltration ℚ j := by
  refine (yGraphFiltration_le_span_insertionBrackets _).trans (Submodule.span_le.2 fun x hx => ?_)
  rcases exists_ringState hx with rfl | ⟨s, rfl, -, -⟩
  · exact zero_mem _
  obtain ⟨t, hG, hv⟩ := s.exists_meridianLinking_eq_one hasTwistCircles
  rw [← hv]
  by_cases hdet : IsUnit t.lk.det
  · exact antitone_algebraicallySplitFiltration (by omega)
      (t.value_mem_algebraicallySplitFiltration hG hdet)
  · rw [t.value_eq_zero hdet]
    exact zero_mem _

end Canon.BraidGroup

end
