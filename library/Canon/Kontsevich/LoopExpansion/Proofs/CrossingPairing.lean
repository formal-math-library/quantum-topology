/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kontsevich.LoopExpansion.Proofs.RingFactor
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.OppositeDescending
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedLink
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedPairing

/-!
# Every knot is an unknot with rings paired

With rational coefficients the value at framing zero of a knot is the pairing at all rings of that
of a link in which the knot is an unknot and no two components link, with weights none of which
vanishes.

## Main results

* `SkeinStructure.LoopExpansion.exists_ringedLink_circlesPairing`: the link and the weights.
-/

open scoped Manifold
open Kontsevich StrandChord GradedCompletion

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- **A knot is an unknot with rings paired.** -/
theorem exists_ringedLink_circlesPairing {D₀ : ParenthesizedDiagram 1}
    {L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hD₀ : D₀.Presents L₀) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    ∃ (m : ℕ) (D : ParenthesizedDiagram (m + 1))
      (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (a : Fin m → ℚ),
      D.Presents L ∧ (L.toLink.component 0).IsotopicB Knot.unknot ∧
      (∀ c c', c ≠ c' → L.toLink.linkingNumber c c' = 0) ∧ (∀ i, a i ≠ 0) ∧
      ∀ N d, d ≤ N → circlesPairing a N d (fun e => circleClass ℚ (m + 1)
          (zeroFramedValue D Φ e : ChordDiagram.Space ℚ (m + 1))) =
        circleClass ℚ 1 (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1) := by
  obtain ⟨D, b, T₁, hopp, hT₁, hunknot, hval⟩ := exists_opposite_descending hD₀ hΦ h1 hc
  obtain ⟨D', T, hT, hl, hsigns, hrings, hzero, hup⟩ := exists_ringedDiagram D b
  have hP : D'.Presents ⟨circleLink3 T, fun c => D'.selfWrithe c⟩ :=
    ⟨fun _ => rfl, T, circleLink3 T, hT, fun c t => ofBoxSpace_apply _,
      Knot.Link.IsotopicB.of_eq rfl⟩
  refine ⟨_, D', _, fun i => (switchExponent D (b (switchedLevels D b)[(i : ℕ)])
      (switchedLevels D b)[(i : ℕ)] : ℚ) / 2, hP,
    (isotopicB_component_zero_ringed hl hsigns hzero hT hT₁).trans
      ((Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by
        rw [Subsingleton.elim j 0]; rfl)).trans hunknot),
    fun c c' hcc => linkingNumber_ringed hl hsigns hrings hopp hP hcc, fun i => ?_,
    fun N d hN => ?_⟩
  · obtain ⟨-, hi⟩ := List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) i.2)
    refine div_ne_zero (Int.cast_ne_zero.2 ?_) two_ne_zero
    unfold switchedPlace at hi
    unfold switchExponent
    generalize (switchedLevels D b)[(i : ℕ)] = j at hi ⊢
    rcases hj : D.levels[j]? with _ | l
    · simp [hj] at hi
    simp only [hj] at hi ⊢
    cases l with
    | crossing pos t i => cases pos <;> cases hb : b j <;> simp [hb, changedPlace] at hi ⊢
    | cap t i => simp [changedPlace] at hi
    | cup t i => simp [changedPlace] at hi
    | move rev t i A B C => simp [changedPlace] at hi
  rw [← hval]
  exact circlesPairing_ringedDiagram hΦ
    (fun β hβ => ringClass_ringElement_sub_mem hΦ h1 hc hβ) hopp hl hsigns hrings hzero hup hN

end SkeinStructure.LoopExpansion

end
