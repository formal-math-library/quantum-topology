import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Labels

/-!
# Deforming labelled surfaces into a class of critical data

The class of bordisms with critical data in a given set is decided at single parameters, so its
levels are Kan complexes.  If every family with boundary in the class deforms, keeping the boundary
there, to a family all of whose members are in it, then the class maps to all framed bordisms by a
local map: it includes by weak equivalences, and forgetting the labels is local.

## Main results

* `CobordismLow.DimensionTwo.Framed.criticalData_of_atParam`: data at a point from the member at
  its parameter.
* `CobordismLow.DimensionTwo.Framed.mem_criticalSub_iff`: membership is decided at each parameter.
* `CobordismLow.DimensionTwo.Framed.kanComplex_criticalSub`: the levels are Kan complexes.
* `CobordismLow.DimensionTwo.Framed.isWeakEquivalence_criticalSub_ι`: the criterion at a level.
* `CobordismLow.DimensionTwo.Framed.isLocal_criticalSub_forgetLabels`: the criterion.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {Q : CriticalData → Prop} {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- At a frame chart of a point whose member at the parameter is in a class, a critical point has
its data in the class. -/
theorem criticalData_of_atParam {σ : StructuredFamily (fieldStructure labelType) m k a}
    {p : σ.family.total} {c : ℝ × ℝ → Ambient 2} (h : HasCriticalPointsIn Q (atParam σ p.1.2))
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) : Q (criticalData c (value σ p).2) := by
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
theorem hasCriticalPointsIn_of_atParam (σ : StructuredFamily (fieldStructure labelType) m k a)
    (h : ∀ s, HasCriticalPointsIn Q (atParam σ s)) : HasCriticalPointsIn Q σ :=
  fun p _ hc hcrit ↦ criticalData_of_atParam (h p.1.2) hc hcrit

/-- Membership in a class of critical data is decided at each parameter. -/
theorem mem_criticalSub_iff {d : Local.Index 2} {l : ℕ}
    (x : ((fieldBord labelType).obj d) _⦋l⦌) :
    (criticalSub Q).Mem x ↔ ∀ s : TopologicalSimplex l, (criticalSub Q).Mem
      ((Stage.fieldPullbacks labelType).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) :=
  ⟨fun h _ ↦ HasCriticalPointsIn.piece h (Stage.isPiece_pullField 0 _ _),
    fun h ↦ hasCriticalPointsIn_of_atParam _ h⟩

/-- The levels of a class of critical data are Kan complexes. -/
theorem kanComplex_criticalSub (Q : CriticalData → Prop) (d : Local.Index 2) :
    SSet.KanComplex ((criticalSub Q).set d : SSet.{0}) := by
  have : SSet.KanComplex ((fieldBord labelType).obj d) :=
    Canon.kanComplex_fieldStructure labelType (Bridge.toCanonGamma.obj d.1, d.2)
  exact (Stage.fieldPullbacks labelType).kanComplex_of_pointwise _ mem_criticalSub_iff

/-- A class of critical data includes by a weak equivalence at a level as soon as each family there
with members over the boundary in the class deforms, keeping the boundary in it, into a family
with all members in it. -/
theorem isWeakEquivalence_criticalSub_ι {d : Local.Index 2}
    (h : ∀ {l : ℕ} (x : ((fieldBord labelType).obj d) _⦋l⦌),
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure labelType) _ _ _) s)) →
      ∃ (y : ((fieldBord labelType).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌) (x : StructuredFamily (fieldStructure labelType) _ _ _)
          y), G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure labelType) _ _ _)) :
    HigherCat.IsWeakEquivalence ((criticalSub Q).ι.app d) := by
  have : SSet.KanComplex ((fieldBord labelType).obj d) :=
    Canon.kanComplex_fieldStructure labelType (Bridge.toCanonGamma.obj d.1, d.2)
  have := kanComplex_criticalSub Q d
  refine (Stage.fieldPullbacks labelType).isWeakEquivalence_ι_of_deformations _ fun {l} x hx ↦ ?_
  have hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
      (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure labelType) _ _ _) s) :=
    fun s hs ↦ by
    obtain ⟨i, hi⟩ := hs
    cases l with
    | zero =>
      have h₁ := s.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ l =>
      obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
      have h₂ := hx (SimplexCategory.δ i) fun hs ↦ by
        obtain ⟨j, hj⟩ := hs i
        exact Fin.succAbove_ne i j hj
      rw [← (Stage.fieldPullbacks labelType).pull_map (a := l) (b := l + 1)
        (SimplexCategory.δ i) x] at h₂
      have h₃ := (mem_criticalSub_iff _).1 h₂ u
      rw [(Stage.fieldPullbacks labelType).pull_pull] at h₃
      exact h₃
  obtain ⟨y, G, hG, hy⟩ := h x hbd
  exact G.deforms (A := criticalSub Q) mem_criticalSub_iff hG fun s ↦
    HasCriticalPointsIn.piece hy (Stage.isPiece_pullField 0 _ _)

/-- A class of critical data into which all families deform relative to the boundary is local in
all framed bordisms by forgetting the labels. -/
theorem isLocal_criticalSub_forgetLabels
    (h : ∀ {d : Local.Index 2} {l : ℕ} (x : ((fieldBord labelType).obj d) _⦋l⦌),
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure labelType) _ _ _) s)) →
      ∃ (y : ((fieldBord labelType).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌) (x : StructuredFamily (fieldStructure labelType) _ _ _)
          y), G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure labelType) _ _ _)) :
    Local.IsLocal ((criticalSub Q).ι ≫ forgetLabels) :=
  (Local.isLocal_of_levelwise fun _ ↦ isWeakEquivalence_criticalSub_ι h).comp isLocal_forgetLabels

end CobordismLow.DimensionTwo.Framed
