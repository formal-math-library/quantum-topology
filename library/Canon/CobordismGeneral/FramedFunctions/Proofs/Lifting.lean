import Canon.CobordismGeneral.FramedFunctions.Proofs.Labels
import Canon.CobordismGeneral.Generation.Proofs.Classes.Lifting

/-!
# Deforming labelled bordisms into a class of critical data

If every family with boundary in the class deforms, keeping the boundary
there, to a family all of whose members are in it, then the class maps to all framed bordisms by a
local map: it includes by weak equivalences, and forgetting the labels is local.

## Main results

* `CobordismGeneral.FramedFunctions.isWeakEquivalence_criticalSub_ι`: the criterion at a level.
* `CobordismGeneral.FramedFunctions.isLocal_criticalSub_forgetLabels`: the criterion.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m : ℕ} {L : Type} [TopologicalSpace L] {Q : CriticalData (n + 1) L → Prop}
  {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- A class of critical data includes by a weak equivalence at a level as soon as each family there
with members over the boundary in the class deforms, keeping the boundary in it, into a family
with all members in it. -/
theorem isWeakEquivalence_criticalSub_ι {d : Local.Index (n + 1)}
    (h : ∀ {l : ℕ} (x : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌),
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) s))
            →
      ∃ (y : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌)
            (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)
          y), G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)) :
    HigherCat.IsWeakEquivalence ((criticalSub Q).ι.app d) := by
  have : SSet.KanComplex ((fieldBord (labelType (n + 1) L)).obj d) :=
    Canon.kanComplex_fieldStructure (labelType (n + 1) L) (Bridge.toCanonGamma.obj d.1, d.2)
  have := kanComplex_criticalSub Q d
  refine (Stage.fieldPullbacks (labelType (n + 1) L)).isWeakEquivalence_ι_of_deformations _ fun {l}
      x hx ↦ ?_
  have hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
      (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) s) :=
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
      rw [← (Stage.fieldPullbacks (labelType (n + 1) L)).pull_map (a := l) (b := l + 1)
        (SimplexCategory.δ i) x] at h₂
      have h₃ := (mem_criticalSub_iff _).1 h₂ u
      rw [(Stage.fieldPullbacks (labelType (n + 1) L)).pull_pull] at h₃
      exact h₃
  obtain ⟨y, G, hG, hy⟩ := h x hbd
  exact G.deforms (A := criticalSub Q) mem_criticalSub_iff hG fun s ↦
    HasCriticalPointsIn.piece hy (Stage.isPiece_pullField 0 _ _)

/-- A class of critical data into which all families deform relative to the boundary is local in
all framed bordisms by forgetting the labels. -/
theorem isLocal_criticalSub_forgetLabels [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L]
    (h : ∀ {d : Local.Index (n + 1)} {l : ℕ} (x : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌),
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) s))
            →
      ∃ (y : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌)
            (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)
          y), G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)) :
    Local.IsLocal ((criticalSub Q).ι ≫ forgetLabels (n + 1)) :=
  (Local.isLocal_of_levelwise fun _ ↦ isWeakEquivalence_criticalSub_ι h).comp isLocal_forgetLabels

end CobordismGeneral.FramedFunctions
