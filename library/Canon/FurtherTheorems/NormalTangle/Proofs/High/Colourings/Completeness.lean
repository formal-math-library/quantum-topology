/-
Framed tangles with the same numbers of colourings are isotopic in high dimensions.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Schemes
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Criterion
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Directions

/-!
# Numbers of colourings tell framed tangles apart

In a cube of dimension at least four, two framed tangles with the same ends are isotopic if they
have the same numbers of colourings.

## Main results

* `FieldTheoryResults.FramedCurves.isIsotopic_of_numColourings_eq`
-/

open FurtherTheorems FurtherTheorems.FramedCurves

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- **Framed tangles with the same numbers of colourings are isotopic.** -/
theorem isIsotopic_of_numColourings_eq (hk : 2 ≤ k) {M N : FramedCurves k a b}
    (h : ∀ (S : Type) [Finite S] [MulAction ℤˣ S] (x y : List S),
      numColourings M x y = numColourings N x y) : M.IsIsotopic N := by
  obtain ⟨P, p, q, e, ω, hP, hs⟩ := exists_isScheme M
  obtain ⟨P', p', q', e', ω', hP', hs'⟩ := exists_isScheme N
  have hA := isFramedSystem_curve hs.hasPositions hP hs.arc_eq
  have hB := isFramedSystem_curve hs'.hasPositions hP' hs'.arc_eq
  obtain ⟨σ, τ, hσ, hω⟩ := exists_equiv_of_schemeCount_eq (ω := ω) (ω' := ω')
    (o := fun z : Fin a.length ⊕ Fin b.length => z.elim a.get fun r => !b.get r) hA.sign_eq
    hB.sign_eq fun S _ _ z => by
      have h1 := h S (List.ofFn fun r => z (.inl r)) (List.ofFn fun r => z (.inr r))
      rw [hs.numColourings_eq, hs'.numColourings_eq] at h1
      convert h1 using 2 <;> exact (Sum.elim_comp_inl_inr z).symm
  have hM := isTracedBy_curve hs.hasPositions hP hs.arc_eq
  have hN := isTracedBy_curve hs'.hasPositions hP' hs'.arc_eq
  have hστ : Function.Surjective (Sum.map σ τ) := σ.surjective.sumMap τ.surjective
  refine hA.isIsotopic hk (hB.reindex σ τ hσ) (fun i => ?_) hM
    ⟨fun x => (hN.mem_carrier_iff x).trans hστ.exists, fun i => hN.frame_apply _⟩
  rcases i with i | j
  · refine ⟨_, hs.hasTurning_arc i, ?_⟩
    have h1 := hs'.hasTurning_arc (σ i)
    rwa [hσ, hσ, show ω' (.inl (σ i)) = ω (.inl i) from hω (.inl i)] at h1
  · refine ⟨_, hs.hasTurning_circle j, ?_⟩
    have h1 := hs'.hasTurning_circle (τ j)
    rwa [show ω' (.inr (τ j)) = ω (.inr j) from hω (.inr j)] at h1

end FieldTheoryResults.FramedCurves
