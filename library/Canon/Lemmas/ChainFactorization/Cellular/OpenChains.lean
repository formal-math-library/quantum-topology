/-
Open gluing on chains of cells.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary

/-!
# Gluing chains along open boundaries

Open gluing is well defined on chains and associative there.

## Main results

* `ChainFactorization.respectsRelations_glueSum_left`, `respectsRelations_glueSum_right`.
* `ChainFactorization.chainClass_openGlue_assoc`: associativity.
-/

universe w u

namespace ChainFactorization

open CellList

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β γ δ : OpenClosedBoundary L}

/-- A relation read from a cell is an equation between chains. -/
theorem chainClass_eq_of_relation {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal)
    (h : CellRelation d l c l') : chainClass K d l = (c : K) • chainClass K d l' := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [chainClass, cellClass_eq_of_relation ⟨hl, rfl⟩ h, map_smul, Int.cast_zero]
    exact (zero_smul K (A := SurfaceChains K d α β) _).trans
      (zero_smul K (A := SurfaceChains K d α β) _).symm
  · exact chainClass_eq_smul hl (h.degree_eq hc) h

/-- Along open boundaries the composite of two cells is the chain of one list. -/
theorem glueSum_eq_chainClass (hβ : β.numClosed = 0) (l : CellList α β) (r : CellList β γ) :
    glueSum K d l r = chainClass K d (openGlue l r) := by
  simp [glueSum, glueTerms_of_numClosed hβ]

/-- Gluing a fixed second cell respects the relations between first cells. -/
theorem respectsRelations_glueSum_left (hβ : β.numClosed = 0) {r : CellList β γ}
    (hr : r.IsNodal) : RespectsRelations K d fun l : CellList α β => glueSum K d l r := by
  intro l c l' hl h
  simp only [glueSum_eq_chainClass K d hβ]
  have e := chainClass_eq_of_relation K d (IsNodal.openGlue hβ hl hr)
    (openGlue_relation_left hβ hr h)
  refine ⟨fun _ _ => e, fun hl' => ?_⟩
  obtain rfl : c = 0 := by_contra fun hc => hl' ⟨h.isNodal hl hc, h.degree_eq hc⟩
  rw [e, Int.cast_zero]
  exact zero_smul K (A := SurfaceChains K d α γ) _

/-- Gluing a fixed first cell respects the relations between second cells. -/
theorem respectsRelations_glueSum_right (hβ : β.numClosed = 0) {l : CellList α β}
    (hl : l.IsNodal) : RespectsRelations K d fun r : CellList β γ => glueSum K d l r := by
  intro r c r' hr h
  simp only [glueSum_eq_chainClass K d hβ]
  have e := chainClass_eq_of_relation K d (IsNodal.openGlue hβ hl hr)
    (openGlue_relation_right l hr h)
  refine ⟨fun _ _ => e, fun hr' => ?_⟩
  obtain rfl : c = 0 := by_contra fun hc => hr' ⟨h.isNodal hr hc, h.degree_eq hc⟩
  rw [e, Int.cast_zero]
  exact zero_smul K (A := SurfaceChains K d α γ) _

/-- Open gluing of chains is associative. -/
theorem chainClass_openGlue_assoc (hβ : β.numClosed = 0) (hγ : γ.numClosed = 0)
    {l : CellList α β} {r : CellList β γ} {t : CellList γ δ} (hl : l.IsNodal) (hr : r.IsNodal)
    (ht : t.IsNodal) :
    chainClass K d (openGlue (openGlue l r) t) = chainClass K d (openGlue l (openGlue r t)) := by
  refine (chainClass_eq_of_relation K d
    (IsNodal.openGlue hγ (IsNodal.openGlue hβ hl hr) ht) (openGlue_assoc d l r t)).trans ?_
  rw [Int.cast_one]
  exact one_smul K (α := SurfaceChains K d α δ) _

end ChainFactorization
