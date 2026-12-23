/-
The link of a grid diagram rolled around the Clifford torus.
-/
import Canon.Lemmas.FloerAnalysis.Grid.RollIsotopy
import Canon.Lemmas.Grid.GridCurve

/-!
# A presented link as a rolled grid picture

The standard link of a grid diagram `G` of size `n` lies over the open square `(0, n)²`.  So a link
presented by `G` is isotopic to the standard link rolled around the Clifford torus.

## Main results

* `FloerAnalysis.Grid.gridCurve_mem_rollBox`: the standard curves lie in the column `rollBox n`.
* `FloerAnalysis.Grid.exists_rolled_gridLink_isotopicB`: a presented link is isotopic to the
  rolled standard link.
-/

open scoped Manifold
open Set

namespace FloerAnalysis.Grid

/-- A staircase function stays between bounds of its values. -/
theorem stair_mem_Icc {a : ℤ → ℝ} {l u : ℝ} (ha : ∀ q, a q ∈ Icc l u) (τ : ℝ) :
    Real.stair a τ ∈ Icc l u := by
  have h0 := Real.smoothTransition.nonneg (τ - 2 * ⌊τ / 2⌋ - 1)
  have h1 := Real.smoothTransition.le_one (τ - 2 * ⌊τ / 2⌋ - 1)
  have hc := convex_Icc l u (ha ⌊τ / 2⌋) (ha (⌊τ / 2⌋ + 1))
    (sub_nonneg.2 h1) h0 (sub_add_cancel 1 _)
  rw [smul_eq_mul, smul_eq_mul] at hc
  convert hc using 1
  rw [Real.stair]
  ring

variable {n l : ℕ}

/-- The standard curves of a grid diagram lie over the open square `(0, n)²`. -/
theorem gridCurve_mem_rollBox (G : _root_.Grid.Diagram n) (i : Fin n) (s : ℝ) :
    G.gridCurve i s ∈ rollBox n := by
  have hb : ∀ k : Fin n, ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) (n - 1) := fun k =>
    ⟨Nat.cast_nonneg _, by
      have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      linarith⟩
  refine ⟨?_, ?_⟩
  · have h := stair_mem_Icc (fun q => hb ((G.next ^ q) i))
      (s / (Real.pi / Function.minimalPeriod G.next i))
    simp only [_root_.Grid.Diagram.gridCurve, Matrix.cons_val_zero, mem_Ioo]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := stair_mem_Icc (fun q => hb (G.X ((G.next ^ q) i)))
      (s / (Real.pi / Function.minimalPeriod G.next i) + 1)
    simp only [_root_.Grid.Diagram.gridCurve, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Ioo]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **A presented link is a rolled grid picture**: if `K` has the grid presentation `G` with the
columns `start`, the standard link of `G` rolled around the Clifford torus is isotopic to `K`. -/
theorem exists_rolled_gridLink_isotopicB (hn : 0 < n) {G : _root_.Grid.Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hK : G.PresentsAt start K) :
    ∃ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      (∀ k s, L' k s = rollMap n (G.gridLink start hK.bijective.1 k s)) ∧ L'.IsotopicB K := by
  obtain ⟨L', hL', hiso⟩ := exists_link_rollMap_isotopicB hn
    (G.gridLink start hK.bijective.1) fun k s => gridCurve_mem_rollBox G _ s
  exact ⟨L', hL', hiso.trans ((_root_.Grid.Diagram.presentsAt_toSphere hK.bijective
    (_root_.Grid.Diagram.isGridCurve_gridLink G start hK.bijective.1)).isotopic hK)⟩

end FloerAnalysis.Grid
