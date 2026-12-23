import Canon.CobordismGeneral.Generation.Proofs.Legs.ChartSqueeze
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScale

/-!
# The squeezed chart of a star family can be scaled across its axis

The times of a chart of a star family are times in coordinates about an axis over the intervals of
the family.  The intervals at the end of the squeeze of its star profile are squeezed onto the fold:
the axis over their span lies in the chart, the fold avoids the squeezed intervals of the time
before the last over the window and rises over those of the last time.

## Main results

* `CobordismGeneral.Generation.BirthChart.isAxisPatch`: the times of a chart about its axis.
* `CobordismGeneral.Generation.BirthChart.isAxisSqueeze`: the squeezed intervals.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (squeezeTime_ends)
open CobordismGeneral.Sites (gridOf IsPatchOf)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-- **The times of a chart about its axis**, over the intervals of the family. -/
theorem isAxisPatch :
    IsAxisPatch p (gridOf σ.family.intervals) C.dom (fun q ↦ (C.map q).2) C.func where
  isOpen := C.isPatch.isOpen
  smooth := C.isPatch.smooth.comp_left
    (ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Fin (j + 2) → ℝ))
  smooth_func := C.smooth
  isAxisFunction := C.axis
  pen := C.time_axis
  last := C.time_last
  row q hq hax r hr hr' := by
    have hp := p.isLt
    let i : Fin ((p : ℕ) + 1) := ⟨r + p - j, by omega⟩
    have hi : (rowDir i : Fin (j + 2)) = r := Fin.ext (by simp only [val_rowDir, i]; omega)
    have hle : (p : ℕ) + 1 ≤ j + 1 + i := by simp only [i]; omega
    have hne : (i.castLE p.isLt : Fin (j + 2)) ≠ p :=
      Fin.ne_of_val_ne (by simp only [Fin.val_castLE, i]; omega)
    have e := C.form.row q hq i hle
    have e' := C.form.row _ hax i hle
    dsimp only at e'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, zero_add] at e'
    rw [hi] at e e'
    change (C.map q).2 r = _ + (C.map (Pi.single p (q.1 p), q.2)).2 r
    rw [e, e', rowPart_apply p hr hr']
    rfl
  mem_span _ hq := C.isPatch.mem_box hq
  proper _ hK hKB :=
    C.isPatch.isCompact_inter σ.family.isBordismFamily_total hK hKB
  regular q hq r i hi w := by
    obtain ⟨e, he, hw⟩ :=
      σ.family.isBordismFamily_total.submersive _ (C.isPatch.mem_inter hq).2 r i
        (by simpa [inclPoint, timeParam, gridOf] using hi) w
    rw [C.isPatch.verticalTangent_eq hq] at he
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := he
    refine ⟨v, fun r' hr' ↦ ?_⟩
    rw [← hw r' hr']
    exact congrFun (DFunLike.congr_fun
      ((ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ (Fin C.size → ℝ)
        (Fin (j + 2) → ℝ))).comp q.1 (C.isPatch.smooth.hasFDerivAt hq)).fderiv v) r'

/-- The fold is convex: it holds the first times between two of its own. -/
theorem Icc_subset_foldSet {s : Canon.TopologicalSimplex a.len} {X Y : ℝ} (hX : X ∈ C.foldSet s)
    (hY : Y ∈ C.foldSet s) : Icc X Y ⊆ C.foldSet s :=
  C.starProfile.Icc_subset_foldSet hX hY

/-- **The intervals at the end of the squeeze are squeezed onto the axis of the chart.** -/
theorem isAxisSqueeze :
    IsAxisSqueeze p (gridOf σ.family.intervals)
      (starSqueezedGrid (gridOf σ.family.intervals) C.starProfile) C.dom C.func := by
  set D := starSqueezedGrid (gridOf σ.family.intervals) C.starProfile with hD
  have h₀ : ∀ s i, D.lo (lastDirections j 0) i s = C.starProfile.squeezeGrid.lo 0 i (s, 1) ∧
      D.hi (lastDirections j 0) i s = C.starProfile.squeezeGrid.hi 0 i (s, 1) := fun s i ↦ by
    rw [← (starSqueezeGrid_lastTwo _ C.starProfile 0 i).1,
      ← (starSqueezeGrid_lastTwo _ C.starProfile 0 i).2]
    obtain ⟨e, e'⟩ := starSqueezeGrid_one _ C.starProfile (lastDirections j 0) i s
    exact ⟨e.symm, e'.symm⟩
  have h₁ : ∀ s i, D.lo (lastDirections j 1) i s = C.starProfile.squeezeGrid.lo 1 i (s, 1) ∧
      D.hi (lastDirections j 1) i s = C.starProfile.squeezeGrid.hi 1 i (s, 1) := fun s i ↦ by
    rw [← (starSqueezeGrid_lastTwo _ C.starProfile 1 i).1,
      ← (starSqueezeGrid_lastTwo _ C.starProfile 1 i).2]
    obtain ⟨e, e'⟩ := starSqueezeGrid_one _ C.starProfile (lastDirections j 1) i s
    exact ⟨e.symm, e'.symm⟩
  have haxis : ∀ s, Icc (D.lo (lastDirections j 0) 0 s)
      (D.hi (lastDirections j 0) (Fin.last _) s) ⊆ C.foldSet s := fun s ↦ by
    obtain ⟨e, e'⟩ := StarProfile.squeezeGrid_first (C := C.starProfile) (z := (s, 1))
    rw [(squeezeTime_ends 0).2] at e e'
    simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at e e'
    rw [(h₀ s 0).1, (h₀ s (Fin.last _)).2, e, e']
    exact C.Icc_subset_foldSet (C.starProfile.lowerPoint_spec _ _ s).1
      (C.starProfile.upperPoint_spec _ _ s).1
  refine ⟨fun r hr i s ↦ ?_, fun r s ↦ ?_, fun s X hX ↦ haxis s hX, fun s X hX hF i ↦ ?_,
    fun s X hX i hF ↦ ?_⟩
  · obtain ⟨e, e'⟩ := replaceLastTwo_lower (gridOf σ.family.intervals)
      C.starProfile.squeezedGrid (r := r) hr
    exact ⟨DFunLike.congr_fun (congrFun e i) s, DFunLike.congr_fun (congrFun e' i) s⟩
  · obtain ⟨e, e'⟩ := starSqueezeGrid_span (gridOf σ.family.intervals) C.starProfile r (s, 1)
    rw [(starSqueezeGrid_one _ C.starProfile r 0 s).1] at e
    rw [(starSqueezeGrid_one _ C.starProfile r (Fin.last _) s).2] at e'
    exact ⟨e, e'⟩
  · have hmem : X ∈ C.foldSet s := haxis s (Ioo_subset_Icc_self hX)
    change X ∉ Icc (D.lo (lastDirections j 0) i s) (D.hi (lastDirections j 0) i s)
    rw [(h₀ s i).1, (h₀ s i).2]
    refine StarProfile.notMem_Icc_squeezeGrid (C := C.starProfile) (z := (s, 1)) hmem ?_ i
    have hF' : C.profile (X, s) ∈ Ioo (D.lo (lastDirections j 1) 0 s)
        (D.hi (lastDirections j 1) (Fin.last _) s) := hF
    rwa [(h₁ s 0).1, (h₁ s (Fin.last _)).2] at hF'
  · have hmem : X ∈ C.foldSet s := haxis s (Ioo_subset_Icc_self hX)
    have hF' : C.profile (X, s) ∈ Icc (D.lo (lastDirections j 1) i s)
        (D.hi (lastDirections j 1) i s) := hF
    rw [(h₁ s i).1, (h₁ s i).2, (StarProfile.squeezeGrid_one (C := C.starProfile) 1 i s).1,
      (StarProfile.squeezeGrid_one (C := C.starProfile) 1 i s).2] at hF'
    have hlt := (gridOf σ.family.intervals).lo_lt_hi (lastDirections j 1) i s
    obtain ⟨hj₁, hj₂⟩ :
        (gridOf σ.family.intervals).lo (lastDirections j 1) i s + (1 / 3) *
            ((gridOf σ.family.intervals).hi (lastDirections j 1) i s -
              (gridOf σ.family.intervals).lo (lastDirections j 1) i s) ≤ C.profile (X, s) ∧
          C.profile (X, s) ≤ (gridOf σ.family.intervals).hi (lastDirections j 1) i s - (1 / 3) *
            ((gridOf σ.family.intervals).hi (lastDirections j 1) i s -
              (gridOf σ.family.intervals).lo (lastDirections j 1) i s) := hF'
    exact (C.starProfile.star.rise s i (C.profile (X, s))
      ⟨show (gridOf σ.family.intervals).lo (lastDirections j 1) i s < _ by linarith,
        show _ < (gridOf σ.family.intervals).hi (lastDirections j 1) i s by linarith⟩
      X hmem rfl).ne'

end CobordismGeneral.Generation.BirthChart
