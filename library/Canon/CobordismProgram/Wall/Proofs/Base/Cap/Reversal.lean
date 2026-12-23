import Canon.CobordismGeneral.Values.Proofs.Reverse.Subdiagrams
import Canon.CobordismProgram.Wall.Proofs.Base.CornerPairs
import Canon.CobordismProgram.Wall.Proofs.Overlap.WallFrames

/-!
# Reflecting a time of bordisms with walls

Reflecting one time keeps places, crossing the wall, the first coordinates of frames and, but for
signs, their last times.  So it identifies the bordisms with regular walls, and those with a wall,
with the ones read backwards in that direction.

## Main definitions

* `CobordismProgram.Walls.baseReversal`, `wallReversal`: the identifications.

## Main results

* `CobordismProgram.Walls.baseReversal_ι`: they agree.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Local (Sub.homOfLE)
open CobordismGeneral.Values
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- Reflection keeps families transverse to the wall. -/
theorem isTransverse_reverseFamily {m l : ℕ} {k : Fin n → ℕ} {σ : BordismFamily n m k l}
    (i : Fin n) (h : IsTransverse σ) : IsTransverse (reverseFamily i σ) := fun p hp h0 ↦ by
  obtain ⟨⟨e, he, he0⟩, hcut⟩ := h _ ((mem_total_reverseFamily i).1 hp) h0
  rw [total_reverseFamily, verticalTangent_reversePoint]
  refine ⟨⟨reflectTimes i e, ⟨e, he, rfl⟩, he0⟩, fun j r hr ↦ ?_⟩
  obtain ⟨r', hr'⟩ : ∃ r', (reversePoint i p).1.2 j ∈
      Icc ((σ.intervals j).lo r' p.2) ((σ.intervals j).hi r' p.2) := by
    rcases eq_or_ne j i with rfl | hj
    · rw [show (reverseFamily j σ).intervals = reverseGrid j σ.intervals from rfl,
        reverseGrid_self, mem_Icc_reverseIntervals] at hr
      exact ⟨_, by simpa [reversePoint] using hr⟩
    · rw [show (reverseFamily i σ).intervals = reverseGrid i σ.intervals from rfl,
        reverseGrid_of_ne i _ hj] at hr
      exact ⟨r, by simpa [reversePoint, timeSign_of_ne i hj] using hr⟩
  obtain ⟨v, hv, hv0, hvt⟩ := hcut j r' hr'
  exact ⟨reflectTimes i v, ⟨v, hv, rfl⟩, hv0, fun t ht ↦ by simp [hvt t ht]⟩

/-- Reflection keeps a class given at places when the condition is kept. -/
theorem mem_placeSub_timeReversal {D : FieldType n} {P : Ambient n × D.Value → Prop} (i : Fin n)
    (hP : ∀ z, P z → P (reflectTimes i z.1,
      D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) z.2))
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj L)
    (hz : (placeSub D isShapeProperty_isTransverse P).Mem z) :
    (placeSub D isShapeProperty_isTransverse P).Mem (((timeReversal i).app d).app L z) := by
  let σ : StructuredFamily (fieldStructure D) _ _ L.unop := z
  refine ⟨isTransverse_reverseFamily i hz.1, fun q ↦ ?_⟩
  have h := hP _ (hz.2 ⟨reversePoint i q.1, (mem_total_reverseFamily i).1 q.2⟩)
  have e : atPlace ((((timeReversal i).app d).app L z :) :
      StructuredFamily (fieldStructure D) _ _ L.unop) q =
      (reflectTimes i (reversePoint i q.1).1,
        D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
          (value σ ⟨reversePoint i q.1, (mem_total_reverseFamily i).1 q.2⟩)) :=
    Prod.ext (congrArg Prod.fst (reversePoint_reversePoint i q.1)).symm rfl
  rw [e]
  exact h

/-- The condition on last times and first coordinates is even in the last times. -/
theorem IsRegularPair.smul_sign {b d : Fin (n + 1) → ℝ} (h : IsRegularPair b d) {s : ℝ}
    (hs : s * s = 1) : IsRegularPair (s • b) d := by
  obtain ⟨hd, hsum⟩ := isRegularPair_iff.1 h
  refine isRegularPair_iff.2 ⟨hd, hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination -(b i.castSucc * (d (Fin.last n) * b i.castSucc -
    d i.castSucc * b (Fin.last n))) * hs

/-- The regular walls are kept. -/
theorem mem_baseSub_timeReversal (i : Fin (n + 1)) {d : Local.Index (n + 1)}
    {L : SimplexCategoryᵒᵖ} (z : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L)
    (hz : (baseSub n).Mem z) : (baseSub n).Mem (((timeReversal i).app d).app L z) := by
  refine mem_placeSub_timeReversal i (fun w hw h0 ↦ ?_) z hz
  exact (hw h0).smul_sign (timeSign_mul_self i (Fin.last n))

/-- The walls are kept. -/
theorem mem_wallSide_timeReversal (i : Fin (n + 1)) {d : Local.Index (n + 1)}
    {L : SimplexCategoryᵒᵖ} (z : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L)
    (hz : (sideSub (wallSide n)).Mem z) :
    (sideSub (wallSide n)).Mem (((timeReversal i).app d).app L z) :=
  (wallFrames_eq_sideSub (n := n)).le _ (mem_placeSub_timeReversal i (fun _ hw h0 ↦ hw h0) z
    ((wallFrames_eq_sideSub (n := n)).ge _ hz))

/-- **The regular walls are those read backwards in one direction.** -/
def baseReversal (i : Fin (n + 1)) :
    (baseSub n).toDiagram ≅ revIndex i ⋙ (baseSub n).toDiagram :=
  @asIso _ _ _ _ (timeReversalSub i _ _ fun z hz ↦ mem_baseSub_timeReversal i z hz)
    (isIso_timeReversalSub i (map_reflectTimes_frameType i _) _ _ _
      fun z hz ↦ mem_baseSub_timeReversal i z hz)

/-- **The bordisms with a wall are those read backwards in one direction.** -/
def wallReversal (i : Fin (n + 1)) :
    (sideSub (wallSide n)).toDiagram ≅ revIndex i ⋙ (sideSub (wallSide n)).toDiagram :=
  @asIso _ _ _ _ (timeReversalSub i _ _ fun z hz ↦ mem_wallSide_timeReversal i z hz)
    (isIso_timeReversalSub i (map_reflectTimes_frameType i _) _ _ _
      fun z hz ↦ mem_wallSide_timeReversal i z hz)

/-- The identifications agree. -/
theorem baseReversal_ι (i : Fin (n + 1)) :
    (baseReversal i).inv ≫ Sub.homOfLE (baseSub_le_wallSide n) =
      Functor.whiskerLeft (revIndex i) (Sub.homOfLE (baseSub_le_wallSide n)) ≫
        (wallReversal i).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  rfl

end CobordismProgram.Walls
