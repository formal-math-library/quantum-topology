import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Export

/-!
# The collar parts of an empty link

When the link at a label of the greatest codimension is empty, a collar part at it is a
configuration all of whose points have this label, and one without top stratum has no point: both
are the configurations with labels in a given set.

## Main results

* `CobordismSingularities.Excision.mem_collarPartSub_iff`: the collar parts of an empty link.
* `CobordismSingularities.Excision.isConfigPartOf_collarPartSub`: they are the configurations with
  this one label.
* `CobordismSingularities.Excision.isConfigPartOf_inter_collarPartSub`: without top stratum they
  are the configurations with no label.
-/

open CategoryTheory Opposite Set Canon.Bordism
open CobordismLow CobordismLow.Local
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- A label of the greatest codimension has it. -/
theorem codim_eq_of_label {y : X.Label (Fin.last k).succ} {v : ConfigValue X}
    (h : v.1.ofTopology = ⟨(Fin.last k).succ, y⟩) : codim v = k + 1 := by
  rw [codim, h]
  rfl

variable (X) in
/-- The collar parts of an empty link are the configurations with its label alone. -/
theorem mem_collarPartSub_iff {x : X.Label (Fin.last k).succ}
    (hx : ∀ j, X.link (Fin.last k) x j = ∅) {d : Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType X)).obj d).obj L) :
    (collarPartSub X x).Mem σ ↔ (configSub X).Mem σ ∧
      ∀ p, (value (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) p).1.ofTopology =
        ⟨(Fin.last k).succ, x⟩ := by
  refine ⟨fun h ↦ ⟨h.1, fun p ↦ ?_⟩, fun h ↦ ⟨h.1, fun β ↦ ⟨?_, ∅, fun _ hw ↦ hw.elim, ?_⟩⟩⟩
  · let σ' : StructuredFamily (fieldStructure (configType X)) _ _ _ := σ
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    have hmem : ((((foldedCoord p.1.1.1 (value σ' p)), p.1.1.2), p.1.2), value σ' p) ∈
        strata σ' β := ⟨p.1, hβ, rfl⟩
    by_cases hc : k < codim (value σ' p)
    · exact (h.2 β).1 _ hmem hc
    · obtain ⟨W, -, hW⟩ := (h.2 β).2
      obtain ⟨w, -, j, zE, hE, -⟩ := (hW _ (not_lt.1 hc)).1 hmem
      exact absurd (hx j ▸ hE : zE ∈ (∅ : Set _)) (notMem_empty zE)
  · rintro _ ⟨p, hp, rfl⟩ -
    exact h.2 _
  · intro z hz
    refine iff_of_false ?_ fun ⟨w, hw, _⟩ ↦ hw
    rintro ⟨p, hp, rfl⟩
    have := codim_eq_of_label (h.2 ⟨p, _⟩) ▸ hz
    omega

/-- **The collar parts of an empty link are the configurations with this one label.** -/
theorem isConfigPartOf_collarPartSub {x : X.Label (Fin.last k).succ}
    (hx : ∀ j, X.link (Fin.last k) x j = ∅) :
    IsConfigPartOf {(⟨(Fin.last k).succ, x⟩ : Σ j, X.Label j)} (collarPartSub X x) :=
  fun σ ↦ mem_collarPartSub_iff X hx σ

/-- **A collar part of an empty link without top stratum has no label.** -/
theorem isConfigPartOf_inter_collarPartSub {x : X.Label (Fin.last k).succ}
    (hx : ∀ j, X.link (Fin.last k) x j = ∅) :
    IsConfigPartOf (∅ : Set (Σ j, X.Label j)) (Sub.inter (lowerSub X) (collarPartSub X x)) := by
  refine fun σ ↦ ⟨fun h ↦ ⟨h.1.1, fun p ↦ ?_⟩, fun h ↦
    ⟨⟨h.1, fun p ↦ (h.2 p).elim⟩, (mem_collarPartSub_iff X hx σ).2 ⟨h.1, fun p ↦ (h.2 p).elim⟩⟩⟩
  have h₁ : codim _ ≤ k := h.1.2 p
  have h₂ := codim_eq_of_label (((mem_collarPartSub_iff X hx σ).1 h.2).2 p)
  omega

end CobordismSingularities.Excision
