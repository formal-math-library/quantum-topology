import Canon.CobordismProgram.Wall.Proofs.Strands.Relabel

/-!
# The time at which a strand changes sign

A strand which crosses the wall changes sign at its crossing time.  For the others the sign is
read from a time below the box or above it.  So for every sheet of a family of strands there is a
time, continuous in the parameter, before which the sheet is negative and after which it is
positive; it lies in the gap of the class.

## Main definitions

* `CobordismProgram.Strands.gapTime σ f s`: that time.

## Main results

* `CobordismProgram.Strands.IsStrandFamily.height_sign`: the signs.
* `CobordismProgram.Strands.IsStrandFamily.gapTime_spec`: it lies in the gap.
* `CobordismProgram.Strands.gapTime_pullSheet`: it pulls back along changes of parameters.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open CobordismLow.DimensionOne.Lists (slabMap_id)

noncomputable section

namespace CobordismProgram.Strands

variable {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a)

/-- The time at which a sheet changes sign. -/
def gapTime (f : C(span σ.family.intervals, ℕ → ℝ)) (s : TopologicalSimplex a.len) : ℝ :=
  if (sheetClass σ f).val = 0 then (σ.family.intervals 0).lo 0 s - 1 / 2
  else if (sheetClass σ f).val = k 0 + 1 then (σ.family.intervals 0).hi (Fin.last _) s + 1 / 2
  else crossTime σ f s

variable {σ} {f : C(span σ.family.intervals, ℕ → ℝ)}

namespace IsStrandFamily

variable (hσ : IsStrandFamily σ) (hf : IsSheetOf σ f)

include hσ hf

/-- The time of sign change moves continuously. -/
theorem continuous_gapTime : Continuous (gapTime σ f) := by
  by_cases h₀ : (sheetClass σ f).val = 0
  · refine ((((σ.family.intervals 0).continuous_lo 0).sub
      (continuous_const (y := (1 / 2 : ℝ))))).congr fun s ↦ ?_
    rw [gapTime, if_pos h₀]
    rfl
  by_cases h₁ : (sheetClass σ f).val = k 0 + 1
  · refine ((((σ.family.intervals 0).continuous_hi (Fin.last _)).add
      (continuous_const (y := (1 / 2 : ℝ))))).congr fun s ↦ ?_
    rw [gapTime, if_neg h₀, if_pos h₁]
    rfl
  have := (sheetClass σ f).isLt
  refine (hσ.continuous_crossTime hf (by omega) (by omega)).congr fun s ↦ ?_
  rw [gapTime, if_neg h₀, if_neg h₁]

/-- The time of sign change is above the intervals below the class and below the others. -/
theorem gapTime_spec (y : Fin (k 0 + 1)) (s : TopologicalSimplex a.len) :
    (y.val < (sheetClass σ f).val → (σ.family.intervals 0).hi y s < gapTime σ f s) ∧
      ((sheetClass σ f).val ≤ y.val → gapTime σ f s < (σ.family.intervals 0).lo y s) := by
  have := (sheetClass σ f).isLt
  have := y.isLt
  unfold gapTime
  split_ifs with h₀ h₁
  · refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩
    have := (σ.family.intervals 0).monotone_lo s (Fin.zero_le y)
    simp only at this
    linarith
  · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by omega)⟩
    have := (σ.family.intervals 0).monotone_hi s (Fin.le_last y)
    simp only at this
    linarith
  · exact hσ.crossTime_gap hf (by omega) (by omega) y s

/-- **Before the time of sign change a sheet is negative, after it positive.** -/
theorem height_sign {t : ℝ} {s : TopologicalSimplex a.len}
    (ht : (t, s) ∈ span σ.family.intervals) :
    (height σ f t s < 0 ↔ t < gapTime σ f s) ∧ (0 < height σ f t s ↔ gapTime σ f s < t) := by
  have := (sheetClass σ f).isLt
  unfold gapTime
  split_ifs with h₀ h₁
  · have hlt : (σ.family.intervals 0).lo 0 s - 1 / 2 < t := by
      have := ht.1
      linarith
    have hpos : 0 < height σ f t s := by
      rcases le_or_gt t ((σ.family.intervals 0).mid 0 s) with h | h
      · have hy : t ∈ Icc ((σ.family.intervals 0).lo 0 s) ((σ.family.intervals 0).hi 0 s) :=
          ⟨ht.1.le, h.trans ((σ.family.intervals 0).mid_mem_Ioo 0 s).2.le⟩
        refine lt_of_le_of_ne (not_lt.1 fun hn ↦ ?_) (hσ.height_ne_zero hf 0 ht hy).symm
        have := (hσ.height_neg_iff hf 0 ht hy).1 hn
        omega
      · refine hσ.pos_of_nonneg hf (mid_mem_span _ 0 s) ht h (not_lt.1 fun hn ↦ ?_)
        have := (hσ.height_mid_neg_iff_lt hf 0).1 hn
        omega
    exact ⟨iff_of_false hpos.not_gt hlt.not_gt, iff_of_true hpos hlt⟩
  · have hlt : t < (σ.family.intervals 0).hi (Fin.last _) s + 1 / 2 := by
      have := ht.2
      linarith
    have hneg : height σ f t s < 0 := by
      by_contra hn
      rcases le_or_gt ((σ.family.intervals 0).mid (Fin.last _) s) t with h | h
      · have hy : t ∈ Icc ((σ.family.intervals 0).lo (Fin.last _) s)
            ((σ.family.intervals 0).hi (Fin.last _) s) :=
          ⟨((σ.family.intervals 0).mid_mem_Ioo _ s).1.le.trans h, ht.2.le⟩
        exact hn ((hσ.height_neg_iff hf _ ht hy).2 (by simp only [Fin.val_last]; omega))
      · exact lt_asymm ((hσ.height_mid_neg_iff_lt hf (Fin.last _)).2
          (by simp only [Fin.val_last]; omega))
          (hσ.pos_of_nonneg hf ht (mid_mem_span _ _ s) h (not_lt.1 hn))
    exact ⟨iff_of_true hneg hlt, iff_of_false hneg.not_gt hlt.not_gt⟩
  · exact hσ.height_neg_iff_lt_crossTime hf (by omega) (by omega) ht

end IsStrandFamily

section Pull

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b} {φ : Fin m → Option (Fin m)}
  {h : a ⟶ b}

/-- The class of a sheet does not change along changes of parameters. -/
theorem sheetClass_pullSheet_id (hσ : IsStrandFamily σ)
    (hσ' : IsStrandFamily (σ.reindex φ (fun _ ↦ OrderHom.id) h))
    (x : {x : Sheet σ × Fin m // φ (sheetLabel x.1) = some x.2}) :
    sheetClass (σ.reindex φ (fun _ ↦ OrderHom.id) h)
        (pullSheet σ φ (fun _ ↦ OrderHom.id) h x).1 =
      sheetClass σ x.1.1.1 :=
  Fin.ext ((sheetClass_pullSheet hσ hσ' x).trans
    (slabMap_id (Nat.lt_succ_iff.1 (sheetClass σ x.1.1.1).isLt)))

/-- **The time of sign change pulls back along changes of parameters.** -/
theorem gapTime_pullSheet (hσ : IsStrandFamily σ)
    (hσ' : IsStrandFamily (σ.reindex φ (fun _ ↦ OrderHom.id) h))
    (x : {x : Sheet σ × Fin m // φ (sheetLabel x.1) = some x.2}) (s : TopologicalSimplex a.len) :
    gapTime (σ.reindex φ (fun _ ↦ OrderHom.id) h) (pullSheet σ φ (fun _ ↦ OrderHom.id) h x).1 s =
      gapTime σ x.1.1.1 (TopologicalSimplex.map h s) := by
  have hc := sheetClass_pullSheet_id hσ hσ' x
  have := (sheetClass σ x.1.1.1).isLt
  unfold gapTime
  rw [hc]
  split_ifs with h₀ h₁
  · rfl
  · rfl
  · set f' := pullSheet σ φ (fun _ ↦ OrderHom.id) h x
    obtain ⟨hτ, h0⟩ := hσ'.crossTime_spec f'.2 (by rw [hc]; omega) (by rw [hc]; omega) s
    set τ := crossTime _ f'.1 s
    have hτ' : (τ, TopologicalSimplex.map h s) ∈ span σ.family.intervals :=
      @Curves.mapsTo_span_reindex _ _ _ _ (fun _ ↦ OrderHom.id) h σ.family.intervals (τ, s) hτ
    have hh : height σ x.1.1.1 τ (TopologicalSimplex.map h s) = 0 :=
      (congrFun (onPlane_pullSheet σ φ (fun _ ↦ OrderHom.id) h x hτ) 0).symm.trans h0
    have hsign := hσ.height_neg_iff_lt_crossTime x.1.1.2 (by omega) (by omega) hτ'
    rw [hh] at hsign
    exact le_antisymm (not_lt.1 fun e ↦ lt_irrefl _ (hsign.2.2 e))
      (not_lt.1 fun e ↦ lt_irrefl _ (hsign.1.2 e))

end Pull

end CobordismProgram.Strands
