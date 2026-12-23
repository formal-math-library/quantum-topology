import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.AFlip

/-!
# The largest weights of a good function in the charts of an atlas

The largest weight of a monomial of a good function, read in a chart at the coordinates of a
tropical point in that chart, is the same for all charts.

## Main statements

* `isTopWeight_xAtlas`, `isTopWeight_aAtlas`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  {f : FractionRing (MvPolynomial E ℤ)} {w u : List E} {P Q : LPoly E} {v : E → ℤ} {t : ℤ}

/-- The upper bounds for the weights of a good function on the `X`-space agree in the charts. -/
theorem forall_pairing_le_xAtlas (hf : f ∈ goodLaurent (xAtlas Γ))
    (hP : evalLP (xAtlas Γ w) P = f) (hQ : evalLP (xAtlas Γ (w ++ u)) Q = f) :
    (∀ m ∈ P.coeff.support, pairing v m ≤ t) ↔
      ∀ n ∈ Q.coeff.support, pairing (tropXChart (flips Γ w) v u) n ≤ t := by
  induction u using List.reverseRecOn generalizing Q with
  | nil =>
    rw [List.append_nil] at hQ
    rw [evalLP_injective (algebraicIndependent_xAtlas Γ w) (hP.trans hQ.symm)]
    rfl
  | append_singleton u k ih =>
    obtain ⟨R, hR⟩ := exists_evalLP_xAtlas Γ hf (w ++ u)
    rw [← List.append_assoc,
      show xAtlas Γ (w ++ u ++ [k]) = _ from xChart_concat Γ k coord (w ++ u)] at hQ
    rw [ih hR, tropXChart_append, ← flips_append]
    exact forall_pairing_le_xFlip (flips Γ (w ++ u)) k (algebraicIndependent_xAtlas Γ (w ++ u))
      (algebraicIndependent_xFlip_xAtlas Γ (w ++ u) k) (hQ.trans hR.symm)

/-- **The largest weight of a good function on the `X`-space at a tropical point does not depend
on the chart.** -/
theorem isTopWeight_xAtlas (hf : f ∈ goodLaurent (xAtlas Γ))
    (hP : evalLP (xAtlas Γ w) P = f) (hQ : evalLP (xAtlas Γ (w ++ u)) Q = f) :
    IsTopWeight v P t ↔ IsTopWeight (tropXChart (flips Γ w) v u) Q t :=
  isTopWeight_iff_of_forall_iff fun _ => forall_pairing_le_xAtlas Γ hf hP hQ

/-- The upper bounds for the weights of a good function on the `A`-space agree in the charts. -/
theorem forall_pairing_le_aAtlas (hf : f ∈ goodLaurent (aAtlas Γ))
    (hP : evalLP (aAtlas Γ w) P = f) (hQ : evalLP (aAtlas Γ (w ++ u)) Q = f) :
    (∀ m ∈ P.coeff.support, pairing v m ≤ t) ↔
      ∀ n ∈ Q.coeff.support, pairing (tropAChart (flips Γ w) v u) n ≤ t := by
  induction u using List.reverseRecOn generalizing Q with
  | nil =>
    rw [List.append_nil] at hQ
    rw [evalLP_injective (algebraicIndependent_aAtlas Γ w) (hP.trans hQ.symm)]
    rfl
  | append_singleton u k ih =>
    obtain ⟨R, hR⟩ := exists_evalLP_aAtlas Γ hf (w ++ u)
    rw [← List.append_assoc,
      show aAtlas Γ (w ++ u ++ [k]) = _ from aChart_concat Γ k coord (w ++ u)] at hQ
    rw [ih hR, tropAChart_append, ← flips_append]
    exact forall_pairing_le_aFlip (flips Γ (w ++ u)) k (algebraicIndependent_aAtlas Γ (w ++ u))
      (algebraicIndependent_aFlip_aAtlas Γ (w ++ u) k) (hQ.trans hR.symm)

/-- **The largest weight of a good function on the `A`-space at a tropical point does not depend
on the chart.** -/
theorem isTopWeight_aAtlas (hf : f ∈ goodLaurent (aAtlas Γ))
    (hP : evalLP (aAtlas Γ w) P = f) (hQ : evalLP (aAtlas Γ (w ++ u)) Q = f) :
    IsTopWeight v P t ↔ IsTopWeight (tropAChart (flips Γ w) v u) Q t :=
  isTopWeight_iff_of_forall_iff fun _ => forall_pairing_le_aAtlas Γ hf hP hQ

end ConjectureProofs.FGDuality
