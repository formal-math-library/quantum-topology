import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismLow.Structured.Proofs.Stage.HornFill
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields

/-!
# The robust families form Kan complexes

In a diagram with Kan levels and pullbacks along continuous maps of parameters, a subdiagram
decided at single parameters has Kan levels: a horn is filled by pulling a filler back along a
retraction of the simplex onto the horn.  With margins, robustness of some order is decided at
single parameters, so the robust families form Kan complexes.

## Main results

* `CobordismLow.Local.Pullbacks.kanComplex_of_pointwise`: the criterion.
* `CobordismLow.Tower.kanComplex_robustUnion`: the robust families form Kan complexes.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Local.Pullbacks

variable {N : ℕ} {X : Diagram N} (P : Pullbacks X)

/-- A subdiagram decided at single parameters has Kan levels. -/
theorem kanComplex_of_pointwise (A : Sub X) {d : Index N} [SSet.KanComplex (X.obj d)]
    (hA : ∀ {l : ℕ} (x : (X.obj d) _⦋l⦌), A.Mem x ↔ ∀ s : Canon.TopologicalSimplex l,
      A.Mem (P.pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x)) :
    SSet.KanComplex (A.set d : SSet.{0}) :=
  Stage.kanComplex_of_pullback (A.set d) P.pull
    (fun ρ x j hj ↦ by rw [← P.pull_map, P.pull_pull, hj, P.pull_map])
    fun ρ x hρ ↦ (hA _).2 fun s ↦ by
      obtain ⟨j, hj, t, ht⟩ := hρ s
      have h := (hA _).1 hj t
      rw [← P.pull_map, P.pull_pull] at h
      rw [P.pull_pull, ρ.comp_const, ht]
      rwa [ContinuousMap.comp_const] at h

end CobordismLow.Local.Pullbacks

namespace CobordismLow.Tower

open Opens (fieldBord)

variable {n : ℕ} {D : FieldType n}

/-- The robust families form Kan complexes, with margins. -/
theorem kanComplex_robustUnion {Y : Local.Sub (fieldBord D)} (hloc : IsLocalInParameter Y)
    (hmargin : HasMargin Y) (d : Local.Index n) :
    SSet.KanComplex ((robustUnion Y).set d : SSet.{0}) := by
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  refine (Stage.fieldPullbacks D).kanComplex_of_pointwise _ fun {l} x ↦ ?_
  refine ⟨fun h s ↦ (mem_robustUnion_iff hloc hmargin).2 fun t ↦ ?_,
    fun h ↦ (mem_robustUnion_iff hloc hmargin).2 fun s ↦ ?_⟩
  · rw [(Stage.fieldPullbacks D).pull_pull]
    exact (mem_robustUnion_iff hloc hmargin).1 h s
  · have hs := (mem_robustUnion_iff hloc hmargin).1 (h s) (stdSimplex.vertex 0)
    rwa [(Stage.fieldPullbacks D).pull_pull] at hs

end CobordismLow.Tower
