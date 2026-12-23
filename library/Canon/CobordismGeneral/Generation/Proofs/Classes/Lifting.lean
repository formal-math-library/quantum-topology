import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local

/-!
# The levels of the classes of critical data

A condition on critical data is asked at each point of each member, so membership of a family in
such a class is decided at each parameter, and the levels of the class are Kan complexes.

## Main results

* `CobordismGeneral.criticalData_of_atParam`: data at a point from the member at its parameter.
* `CobordismGeneral.mem_criticalSub_iff`: membership is decided at each parameter.
* `CobordismGeneral.kanComplex_criticalSub`: the levels are Kan complexes.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral

variable {n m : ℕ} {L : Type} [TopologicalSpace L] {Q : CriticalData (n + 1) L → Prop}
  {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- At a frame chart of a point whose member at the parameter is in a class, a critical point has
its data in the class. -/
theorem criticalData_of_atParam {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    {p : σ.family.total} {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (h : HasCriticalPointsIn Q (atParam σ p.1.2))
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) : Q (criticalData c (value σ p).2) := by
  have hmem : ∀ e, (e, p.1.2) ∈ σ.family.total →
      (e, (stdSimplex.vertex 0 : TopologicalSimplex 0)) ∈ (atParam σ p.1.2).family.total :=
    fun e he ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨β, hβ⟩
  have he : value (atParam σ p.1.2) ⟨_, hmem p.1.1 p.2⟩ = value σ p :=
    (Stage.isPiece_pullField 0 σ (ContinuousMap.const _ p.1.2)).value_eq _ (hmem p.1.1 p.2)
  have h' := h ⟨_, hmem p.1.1 p.2⟩ c
  rw [he] at h'
  exact h' { hc with eventually_mem := hc.eventually_mem.mono fun _ hξ ↦ hmem _ hξ } hcrit

/-- A family has its critical data in a class when its member at each parameter does. -/
theorem hasCriticalPointsIn_of_atParam
    (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    (h : ∀ s, HasCriticalPointsIn Q (atParam σ s)) : HasCriticalPointsIn Q σ :=
  fun p _ hc hcrit ↦ criticalData_of_atParam (h p.1.2) hc hcrit

/-- Membership in a class of critical data is decided at each parameter. -/
theorem mem_criticalSub_iff {d : Local.Index (n + 1)} {l : ℕ}
    (x : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌) :
    (criticalSub Q).Mem x ↔ ∀ s : TopologicalSimplex l, (criticalSub Q).Mem
      ((Stage.fieldPullbacks (labelType (n + 1) L)).pull
          (ContinuousMap.const (TopologicalSimplex 0) s) x) :=
  ⟨fun h _ ↦ HasCriticalPointsIn.piece h (Stage.isPiece_pullField 0 _ _),
    fun h ↦ hasCriticalPointsIn_of_atParam _ h⟩

/-- The levels of a class of critical data are Kan complexes. -/
theorem kanComplex_criticalSub (Q : CriticalData (n + 1) L → Prop) (d : Local.Index (n + 1)) :
    SSet.KanComplex ((criticalSub Q).set d : SSet.{0}) := by
  have : SSet.KanComplex ((fieldBord (labelType (n + 1) L)).obj d) :=
    Canon.kanComplex_fieldStructure (labelType (n + 1) L) (Bridge.toCanonGamma.obj d.1, d.2)
  exact (Stage.fieldPullbacks (labelType (n + 1) L)).kanComplex_of_pointwise _ mem_criticalSub_iff

end CobordismGeneral
