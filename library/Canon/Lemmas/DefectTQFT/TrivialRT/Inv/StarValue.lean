/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarEnd
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarLine

/-!
# Starring an edge keeps the value

The value of a decorated complex with subdivided ends is unchanged when an edge is starred and
the choices follow.  Away from the edge nothing changes; at the edge the stratum in which it lies
decides which contraction is compared.

## Main results

* `DefectTQFT.GraphChoices.netValue_starEdge`: the invariance of the value.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}
  {E E' : NetEnds k}

/-- **Starring an edge keeps the value.** -/
theorem GraphChoices.netValue_starEdge (hA : A.HasFacets ↑E.faces) (hpq : p ≠ q)
    (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')
    {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)} (hc : c.IsFitting E)
    (hc' : c'.IsFitting E') (h : c.IsStarred c') : c'.netValue E' = c.netValue E := by
  refine h.netValue_eq_of_local hpq hw he hE hc hc' fun α => ?_
  obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 he)
  have hle := A.card_le hx
  fin_cases i
  · simp [card_pair hpq] at hle
  · exact h.local_line hpq hw he hE hc hc' hA hx α
  · by_cases hend : {p, q} ∈ E.faces
    · exact h.local_end hpq hw he hx hE hc' hA hend α
    · exact h.local_interior hpq hw he hx hE hc' hA hend α
  · have hne : ∀ σ, A.label {p, q} ≠ some ⟨2, σ⟩ := fun σ hh => by
      have := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ))
        (Option.some.inj (hx.symm.trans hh))
      simp at this
    refine local_region hpq hw he hne (fun y hh => ?_) (eq_empty_of_forall_notMem fun T hT => ?_) α
    · have := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ))
        (Option.some.inj (hx.symm.trans hh))
      simp at this
    · obtain ⟨hsub, -, σ, hσ⟩ := mem_edgeTriangles.1 hT
      obtain heq | hlt := hA.frontier hσ hsub hx
      · exact hne σ (hx.trans (congrArg some heq))
      · exact absurd hlt (by simp [Fin.lt_def])

end DefectTQFT
