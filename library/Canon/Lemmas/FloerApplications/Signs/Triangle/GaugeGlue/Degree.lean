/-
The degree at the first corner changes along a disk by the index.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GlueBase
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue

/-!
# The degree of the first corner

The index of a representative for a tamed path is, through the gauge at the complex structure,
the jump of the rounded angles, so the parity of the rounded angles changes by the index.

## Main results

* `FarFloer.Signs.index_eq_sum_floor`: the index from the angles.
* `FarFloer.Signs.endParity_eq_add`: the parity along a disk.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {b : StripBorder d}

/-- **The index is the jump of the rounded angles**, up to an even number. -/
theorem index_eq_sum_floor (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ k : ℤ, (b.n : ℤ) - b.m =
      ∑ i, ⌊F.angle y i / Real.pi⌋ - ∑ i, ⌊F.angle x i / Real.pi⌋ + 2 * k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨j, hj⟩ := IsFraming.even_of_dim_zero rfl
      (hJ.realises two_lt_four four_ne_top hF hr).isLinearMap hb
    exact ⟨(j : ℤ) - b.m, by simp only [Finset.univ_eq_empty, Finset.sum_empty]; omega⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hR, hc⟩ := realises_scaled_family (r := fun _ => r) (J := fun _ : ℝ => J)
    (c := fun t => t) (g := fun _ : ℝ => (0 : ℝ)) (K := Icc (0 : ℝ) 1) hF isCompact_Icc
    continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr) (isContinuousFamily_const hr)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨ha, hb'⟩ := isGeneric_ends (F := F) hr k
  have e0 := (realisation d).index_eq_of_continuousOn (fun t ht => (hR t ht).1)
    (fun t ht => (hR t ht).2) hc h0 h1
  rw [(realisation d).index_eq_of_isFraming (hR 1 h1).1 (hR 1 h1).2 (f := b)
      (by show b.IsFraming (scalingOperator r J 1) _ _ _; rw [hJ.scalingOperator_one]; exact hb),
    (realisation d).index_eq_of_isFraming (hR 0 h0).1 (hR 0 h0).2 (f := f)
      (by show f.IsFraming (scalingOperator r J 0) _ _ _
          rw [scalingOperator_zero]
          exact hf)] at e0
  have h := IsModelFraming.index_eq ha hb' (hG.isPotential hr)
    (hG.isModelFraming hJ.complex hF hr hf)
  rw [(changeBorder_level G _ f).1, (changeBorder_level G _ f).2, e0, sum_floor_shiftEnd] at h
  exact ⟨k, by rw [h]; ring⟩

/-- **The parity of the rounded angles changes along a disk by the index.** -/
theorem endParity_eq_add (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    endParity (F.angle x) = endParity (F.angle y) + (b.m + b.n : ℕ) := by
  obtain ⟨k, h⟩ := index_eq_sum_floor hJ hF hr hb
  have e := congrArg (fun n : ℤ => (n : ZMod 2)) h
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast at e
  rw [h2, zero_mul, add_zero] at e
  simp only [endParity]
  push_cast
  linear_combination e - (b.n : ZMod 2) * h2

end FarFloer.Signs
