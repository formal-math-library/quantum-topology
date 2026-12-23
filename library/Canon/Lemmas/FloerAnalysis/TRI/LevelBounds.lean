/-
Positivity at the marked points makes the levels of the outputs at most those of the inputs.
-/
import Canon.FloerAnalysis.TriangleLevels
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains

/-!
# Levels and positivity

A domain that is non-negative at the marked points, one at least in every region, is non-negative
off all the circles.  So a class of discs or triangles that avoids the basepoints and has
non-negative multiplicities at the marked points does not raise compatible levels (Ozsváth and
Szabó, Theorem 8.12).  For a polygon with more edges the windings at the points of `z` are
non-negative, so a class of polygons whose total at `z` is the difference of the levels does not
raise them either.

## Main results

* `FloerAnalysis.MultiAnalyticData.level_le_of_disc`,
  `FloerAnalysis.MultiAnalyticData.level_le_of_triangle`: the inequalities.
* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_polygon`: the windings of a polygon.
-/

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open HeegaardFloer Complex Metric Set
open scoped Topology

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {z : Finset D.Surface}
  {A : ∀ i j, D.Generator i j → ℚ}

/-- A function constant on the regions that is non-negative at the marked points is non-negative
off all the circles. -/
theorem nonneg_of_marked {N : D.Surface → ℤ}
    (hN : ContinuousOn N (⋃ l, familySet D.curve l)ᶜ) (h0 : ∀ q ∈ Δ.marked, 0 ≤ N q)
    {p : D.Surface} (hp : p ∉ ⋃ l, familySet D.curve l) : 0 ≤ N p := by
  obtain ⟨q, hq, hqp⟩ := Δ.meetsEveryRegion p hp
  rw [← isPreconnected_connectedComponentIn.constant
    (hN.mono (connectedComponentIn_subset _ _)) hqp (mem_connectedComponentIn hp)]
  exact h0 q hq

/-- A `w`-free class of discs with non-negative multiplicities at the marked points does not
raise compatible levels. -/
theorem level_le_of_disc (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hA : D.IsLevelSystem z A) {i j : Fin n} (hij : i < j) {x y : D.Generator i j}
    (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1)
    (hφ : IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ)
    (h0 : ∀ q ∈ Δ.marked, ∀ m,
      IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) q φ m → 0 ≤ m) :
    A i j y ≤ A i j x := by
  obtain ⟨N, hrel, hN⟩ := D.exists_discDomain hij.ne φ hφ
  have hoff := Δ.marked_finite_and_off.2
  rw [← sub_nonneg, hA.1 i j hij x y φ hφ N fun p hp => (hN p (hz p hp) _).2 rfl]
  exact Finset.sum_nonneg fun p hp => Int.cast_nonneg <| Δ.nonneg_of_marked hrel.continuousOn
    (fun q hq => h0 q hq _ ((hN q (hoff q hq) _).2 rfl)) (hz p hp)

/-- A `w`-free class of triangles with non-negative multiplicities at the marked points does not
raise compatible levels. -/
theorem level_le_of_triangle (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hA : D.IsLevelSystem z A) {i j l : Fin n} (hij : i < j) (hjl : j < l)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1)
    (hψ : IsWFreeTriangle D.w ψ)
    (h0 : ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m) :
    A i l v ≤ A i j x + A j l y := by
  obtain ⟨N, hrel, hN⟩ := D.exists_triangleDomain hij.ne hjl.ne (hij.trans hjl).ne ψ hψ
  have hoff := Δ.marked_finite_and_off.2
  rw [← sub_nonneg, hA.2 i j l hij hjl x y v ψ hψ N fun p hp => (hN p (hz p hp) _).2 rfl]
  exact Finset.sum_nonneg fun p hp => Int.cast_nonneg <| Δ.nonneg_of_marked hrel.continuousOn
    (fun q hq => h0 q hq _ ((hN q (hoff q hq) _).2 rfl)) (hz p hp)

/-- A polygon with non-negative windings at the marked points has non-negative windings at every
point off all the circles. -/
theorem winding_nonneg_of_polygon
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {m : ℕ} {t : ℕ → ℝ}
    {f : ℕ → Fin n} (hu : IsPolygon D.curve u m t f)
    (h0 : ∀ q ∈ Δ.marked, ∀ N,
      HasDiscWinding SymmetricProductSpace.mk q (diskExtension u) N → 0 ≤ N)
    {p : D.Surface} (hp : p ∉ ⋃ l, familySet D.curve l) {N : ℤ}
    (hN : HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N) : 0 ≤ N := by
  obtain ⟨F, hFc, hF⟩ := exists_polygonDomain hu
  have hoff := Δ.marked_finite_and_off.2
  rw [hN.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hF p hp)]
  exact Δ.nonneg_of_marked hFc (fun q hq => h0 q hq _ (hF q (hoff q hq))) hp

end FloerAnalysis.MultiAnalyticData
