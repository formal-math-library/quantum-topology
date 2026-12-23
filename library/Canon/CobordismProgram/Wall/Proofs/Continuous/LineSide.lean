import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.CobordismProgram.Wall.Proofs.Continuous.Side

/-!
# The side condition of the wall in dimension one

A curve crosses the wall keeping the time exactly off the wall, so in dimension one the bordisms
with a wall are the framed curves whose frame points to the positive side at the wall and whose
cuts avoid the wall.

## Main results

* `CobordismProgram.Wall.sideSub_wallSide_zero`
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismProgram.Excision (IsAdmissible lineWallSide sideSub)

noncomputable section

namespace CobordismProgram.Wall

/-- In dimension one the side condition of the wall is that of the framed curves with a wall. -/
theorem isAdmissible_wallSide_zero_iff {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (x : StructuredFamily (fieldStructure (frameType 1 1)) m k a) :
    IsAdmissible (wallSide 0) x ↔ IsAdmissible lineWallSide x := by
  refine ⟨fun h ↦ ⟨h.1, fun i j p hij h0 ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun i j p hij h0 ↦ absurd h0 (h.2 i j p hij)⟩⟩
  obtain ⟨v, hv, hv0, hvt⟩ := h.2 i j p hij h0 1 0
  obtain ⟨u, hu, hu0, hut⟩ := h.2 i j p hij h0 0 1
  obtain ⟨hrank, hfin⟩ := x.family.finrank_verticalTangent_total p.2
  have hv' : (⟨v, hv⟩ : verticalTangent x.family.total p.1) ≠ 0 := fun e ↦
    one_ne_zero (α := ℝ) (hv0.symm.trans (congrArg (fun w : Ambient 1 ↦ w.1 0)
      (congrArg Subtype.val e)))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv').1 hrank ⟨u, hu⟩
  have hcu : c • v = u := congrArg Subtype.val hc
  have hc0 : c = 0 := by
    have h₁ := congrArg (fun w : Ambient 1 ↦ w.1 0) hcu
    simpa [hv0, hu0] using h₁
  have h₂ := hut i le_rfl
  rw [← hcu, hc0, zero_smul] at h₂
  exact zero_ne_one (α := ℝ) h₂

/-- In dimension one the bordisms with a wall are the framed curves with a wall. -/
theorem sideSub_wallSide_zero : sideSub (wallSide 0) = sideSub lineWallSide :=
  CobordismLow.Local.Sub.ext fun {_ _} x ↦ isAdmissible_wallSide_zero_iff x

end CobordismProgram.Wall
