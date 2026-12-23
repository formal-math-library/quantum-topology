/-
Lines of progressive stratifications of the square over their heights.
-/
import Canon.Lemmas.TangleGeneral.LineProjection
import Canon.Lemmas.Tricategory.ProgressiveSquare

/-!
# Lines in the square

On a line of a progressive stratification of the square the last coordinate is injective. For the
cube this is in `Canon.Lemmas.Tricategory.LineHeight`.
-/

open Set Topology Filter
open scoped unitInterval

namespace DefectTQFT.StringDiagram

open CategoryTheory IsGraphStratification

variable {dim : (Fin 2 → I) → ℕ} (H : IsLocallyProgressiveSquare dim) {c : Fin 2 → I}
include H

/-- Near each of its points a line is the graph of a function of the height. -/
theorem exists_section (hc : dim c = 1) :
    ∃ W ∈ 𝓝 c, ∃ ε > 0, ∃ τ : ℝ → Fin 2 → I, Continuous τ ∧ τ (c 1) = c ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |t - c 1| < ε → τ t ∈ dimStratum dim c ∧ (τ t 1 : ℝ) = t) ∧
      ∀ q ∈ W, dim q = 1 → |(q 1 : ℝ) - c 1| < ε ∧ τ (q 1) = q := by
  obtain ⟨g, δ, ε, hg, hδ, hε, hgc, hgJ, ht⟩ := H.exists_tube hc
  set J := Icc (0 : ℝ) 1 ∩ Ioo ((c 1 : ℝ) - δ) (c 1 + δ) with hJ
  have hJc : IsPreconnected J := (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected
  set γ : ℝ → Fin 2 → I := fun s => squarePoint (g s) s
  have hγ : Continuous γ := continuous_squarePoint.comp (hg.prodMk continuous_id)
  have key : ∀ s ∈ J, dim (γ s) = dim c ∧ (γ s 1 : ℝ) = s := by
    intro s hs
    have hs1 : (γ s 1 : ℝ) = s := squarePoint_one _ hs.1
    have hs' : |s - c 1| < δ := by rw [abs_lt]; constructor <;> linarith [hs.2.1, hs.2.2]
    have hs0 : (γ s 0 : ℝ) = g s :=
      squarePoint_zero _ ⟨hε.le.trans (hgJ s hs').1.le, by linarith [(hgJ s hs').2]⟩
    refine ⟨?_, hs1⟩
    rw [hc, (ht (γ s) (by rwa [hs1]) (by rw [hs1, hs0]; simpa using hε)).2.2.1, hs1, hs0]
  have hγc : γ (c 1) = c := by
    rw [show γ (c 1) = squarePoint (c 0) (c 1) by simp [γ, hgc], squarePoint_coe]
  have hc1 : (c 1 : ℝ) ∈ J := ⟨(c 1).2, by linarith, by linarith⟩
  have hW : {r : Fin 2 → I | |(r 1 : ℝ) - c 1| < δ ∧ |(r 0 : ℝ) - g (r 1)| < ε} ∈ 𝓝 c :=
    ((isOpen_lt (f := fun r : Fin 2 → I => |(r 1 : ℝ) - c 1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun r : Fin 2 → I => |(r 0 : ℝ) - g (r 1)|) (by fun_prop)
        continuous_const)).mem_nhds ⟨by simpa using hδ, by simpa [hgc] using hε⟩
  refine ⟨_, hW, δ, hδ, γ, hγ, hγc, fun t htI htc => ?_, fun q hq hq1 => ⟨hq.1, ?_⟩⟩
  · have htJ : t ∈ J := ⟨htI, by rw [abs_lt] at htc; exact ⟨by linarith, by linarith⟩⟩
    exact ⟨(hJc.image γ hγ.continuousOn).subset_connectedComponentIn ⟨_, hc1, hγc⟩
      (F := {r | dim r = dim c}) (image_subset_iff.2 fun s hs => (key s hs).1) ⟨t, htJ, rfl⟩,
      (key t htJ).2⟩
  · rw [← squarePoint_coe q, (ht q hq.1 hq.2).2.2.1.1 hq1]
    simp [γ, squarePoint]

/-- **The height is injective on each line.** -/
theorem injOn_height (hc : dim c = 1) :
    InjOn (fun q : Fin 2 → I => (q 1 : ℝ)) (dimStratum dim c) := by
  refine TangleGeneral.injOn_of_localSection isPreconnected_connectedComponentIn fun y hy => ?_
  obtain ⟨W, hW, ε, hε, τ, hτ, -, hs, hw⟩ :=
    exists_section H ((dim_eq_of_mem_dimStratum hy).trans hc)
  rw [dimStratum_eq_of_mem hy] at hs
  refine ⟨W, hW, Icc 0 1 ∩ Metric.ball (y 1 : ℝ) ε, τ,
    ordConnected_Icc.inter (convex_ball _ _).ordConnected, hτ.continuousOn, fun t ht =>
      hs t ht.1 (by simpa [Real.dist_eq] using ht.2), fun q hq => ?_⟩
  have h := hw q hq.2 ((dim_eq_of_mem_dimStratum hq.1).trans hc)
  exact ⟨⟨(q 1).2, by simpa [Real.dist_eq] using h.1⟩, h.2⟩

end DefectTQFT.StringDiagram
