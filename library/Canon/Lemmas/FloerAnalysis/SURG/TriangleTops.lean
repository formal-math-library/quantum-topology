/-
The distinguished generators between the upper families of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# The tops of the upper families

In each tunnel the middle graph leaves the core upwards at the angle `0` and the third graph
crosses the middle one at the angle `π / 2`; on the torus the middle curve meets the meridian at
`(0, 3 ε / 10)` and the longitude at `(3 ε / 10, 0)`.  These points are the generators with which
the two maps of the surgery triangle are taken: from the core, a lower circle and the middle graph
bound a small triangle with the first, positively, and likewise for the second.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.topFirst`, `topSecond`: the two tuples.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.topFirst_mem`, `topSecond_mem`: they are generators.
-/

open Set Function Manifold HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The tuple of the first map: the points at angle zero of the cores and the crossing of the
meridian with the middle curve. -/
def topFirst (ε : ℝ) : SymmetricProductSpace S (t + 1) :=
  SymmetricProductSpace.mk
    (Fin.snoc (α := fun _ => S) (fun i => F.band i (0, 0)) (F.torus (0, 3 / 10 * ε)))

/-- The tuple of the second map: the points at angle `π / 2` of the middle graphs and the crossing
of the middle curve with the longitude. -/
def topSecond (ε : ℝ) : SymmetricProductSpace S (t + 1) :=
  SymmetricProductSpace.mk
    (Fin.snoc (α := fun _ => S) (fun i => F.band i (Real.pi / 2, ε))
      (F.torus (3 / 10 * ε, 0)))

/-- A graph in a tunnel holds its points. -/
theorem mem_range_graphCircle_band (i : Fin t) {h : ℝ → ℝ} (hper : Periodic h (2 * Real.pi))
    {s a : ℝ} (ha : h s = a) : F.band i (s, a) ∈ range (graphCircle (F.band i) h) := by
  rw [F.range_band_graph i hper]
  exact ⟨s, by rw [← ha]⟩

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- The middle curve passes through `(0, 3 ε / 10)` and `(3 ε / 10, 0)`. -/
theorem torus_mem_middle :
    F.torus (0, 3 / 10 * ε) ∈ range (F.middleSystem hε hε' (Fin.last t)) ∧
      F.torus (3 / 10 * ε, 0) ∈ range (F.middleSystem hε hε' (Fin.last t)) := by
  simp only [middleSystem, Fin.snoc_last]
  rw [F.range_longitude_graph fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩]
  have h0 : diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) 0 =
      3 / 10 * ε := middleHeight_zero hε hε'
  have h1 := diagonalHeight_diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
    (3 / 10) 0
  rw [h0] at h1
  exact ⟨⟨0, by simp only [h0]⟩, ⟨3 / 10 * ε, by simp only [h1]⟩⟩

/-- **The first top is a generator.** -/
theorem topFirst_mem :
    F.topFirst ε ∈
      HeegaardFloer.torus (range ∘ F.meridianSystem) ∩
        HeegaardFloer.torus (range ∘ F.middleSystem hε hε') := by
  refine ⟨⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩, ⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩⟩
  · simp only [comp_apply, Fin.snoc_last, meridianSystem, range_meridian]
    exact ⟨_, rfl⟩
  · simp only [comp_apply, Fin.snoc_castSucc, meridianSystem]
    exact F.mem_range_graphCircle_band i (fun _ => rfl) rfl
  · simp only [comp_apply, Fin.snoc_last]
    exact (F.torus_mem_middle hε hε').1
  · simp only [comp_apply, Fin.snoc_castSucc, middleSystem]
    exact F.mem_range_graphCircle_band i (fun s => by simp) (by simp)

/-- **The second top is a generator.** -/
theorem topSecond_mem :
    F.topSecond ε ∈
      HeegaardFloer.torus (range ∘ F.middleSystem hε hε') ∩
        HeegaardFloer.torus (range ∘ F.longitudeSystem ε) := by
  refine ⟨⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩, ⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩⟩
  · simp only [comp_apply, Fin.snoc_last]
    exact (F.torus_mem_middle hε hε').2
  · simp only [comp_apply, Fin.snoc_castSucc, middleSystem]
    exact F.mem_range_graphCircle_band i (fun s => by simp) (by simp)
  · simp only [comp_apply, Fin.snoc_last, longitudeSystem, range_longitude]
    exact ⟨_, rfl⟩
  · simp only [comp_apply, Fin.snoc_castSucc, longitudeSystem]
    refine F.mem_range_graphCircle_band i (fun s => ?_) ?_
    · rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    · rw [show Real.pi / 2 - Real.pi / 3 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      ring

end FloerAnalysis.Surgery.TriangleFrame
