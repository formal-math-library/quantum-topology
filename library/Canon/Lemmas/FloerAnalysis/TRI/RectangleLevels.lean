/-
Levels along the classes of rectangles of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Levels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDomains
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity

/-!
# Levels along rectangles

A class of rectangles that avoids the basepoints has a domain with its four vertices.  So
compatible levels can be chosen that change along every such class by its total winding about
the points `z`, and a class that winds non-negatively about them does not raise these levels.

## Main results

* `FloerAnalysis.MultiDiagram.exists_rectangleDomain`: the domain.
* `FloerAnalysis.MultiDiagram.exists_isLevelSystem_rectangles`: the levels.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer Set Finsupp
open scoped Real

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- A class of rectangles has a domain with its vertices, which gives its windings. -/
theorem exists_rectangleDomain_of_class {a b e o : Fin n} (hab : a ≠ b) (hbe : b ≠ e)
    (heo : e ≠ o) (hao : a ≠ o) {x : D.Generator a b} {y : D.Generator b e} {z : D.Generator e o}
    {v : D.Generator a o}
    (R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1) :
    ∃ N, ContinuousOn N (⋃ l, familySet D.curve l)ᶜ ∧
      (∀ i j p κ δ Ψ, i ≠ j → IsCrossingData D.curve i j p κ δ Ψ →
        2 * (N (pencilPoint p κ) - N (pencilPoint p (Complex.I * κ)) + N (pencilPoint p (-κ)) -
          N (pencilPoint p (-(Complex.I * κ)))) = linearCombination ℤ (D.crossWeight i j p)
            (single ⟨(a, b), x⟩ 1 + single ⟨(b, e), y⟩ 1 + single ⟨(e, o), z⟩ 1 -
              single ⟨(a, o), v⟩ 1)) ∧
      ∀ p ∉ ⋃ l, familySet D.curve l, ∀ m, HasRectangleWinding p R m ↔ m = N p := by
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
  have hmap := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk) standardHeights hu
  have hP : IsPolygon D.curve u 4 (Polygon.rectangleTimes (-1 / 2) (1 / 2))
      (Polygon.rectangleFamilies a b e o) := by
    refine isPolygon_of_isPolygonMap (Polygon.rectangleTimes_le (by norm_num))
      (Polygon.rectangleTimes_four _ _) (x := Polygon.rectangleVerticesOf x.1 y.1 z.1 v.1)
      ⟨hmap.1, fun q hq => match q, hq with
        | 0, h => hmap.2 0 h
        | 1, h => hmap.2 1 h
        | 2, h => hmap.2 2 h
        | 3, h => hmap.2 3 h⟩ (fun q hq => match q, hq with
        | 0, _ => ⟨b, hab.symm, x.2.2⟩
        | 1, _ => ⟨a, hao, v.2.1⟩
        | 2, _ => ⟨o, heo.symm, z.2.2⟩
        | 3, _ => ⟨e, hbe.symm, y.2.2⟩) fun q hq => match q, hq with
        | 0, _ => ⟨o, hao.symm, v.2.2⟩
        | 1, _ => ⟨e, heo, z.2.1⟩
        | 2, _ => ⟨b, hbe, y.2.1⟩
        | 3, _ => ⟨a, hab, x.2.1⟩
  obtain ⟨N, hNc, hN⟩ := exists_polygonDomain hP
  have hiff : ∀ p ∉ ⋃ l, familySet D.curve l, ∀ m,
      HasRectangleWinding p (rectangleClassAt standardHeights u hu) m ↔ m = N p := fun p hp m =>
    (hasRectangleWinding_rectangleClassAt_iff (D.notMem_circle hp a) (D.notMem_circle hp b)
      (D.notMem_circle hp e) (D.notMem_circle hp o) standardHeights hu).trans
      ⟨fun h => h.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hN p hp),
        fun h => h ▸ hN p hp⟩
  refine ⟨N, hNc, fun i j p κ δ Ψ _ hd => ?_, hiff⟩
  rw [two_mul_alternating_polygonDomain D.isCurveFamily_curve hP hN hd,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, hmap.1 0 (by norm_num), hmap.1 1 (by norm_num), hmap.1 2 (by norm_num),
    hmap.1 3 (by norm_num), hmap.1 4 le_rfl]
  simp only [Polygon.rectangleFamilies, Polygon.rectangleVerticesOf, map_sub, map_add,
    linearCombination_single, one_smul, crossWeight]
  ring

/-- A class of rectangles that avoids the basepoints has a domain that vanishes at them. -/
theorem exists_rectangleDomain {a b e o : Fin n} (hab : a ≠ b) (hbe : b ≠ e) (heo : e ≠ o)
    (hao : a ≠ o) {x : D.Generator a b} {y : D.Generator b e} {z : D.Generator e o}
    {v : D.Generator a o}
    (R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1)
    (hR : ∀ m, HasRectangleWinding (D.w m) R 0) :
    ∃ N, D.IsDomainRelation (single ⟨(a, b), x⟩ 1 + single ⟨(b, e), y⟩ 1 + single ⟨(e, o), z⟩ 1 -
        single ⟨(a, o), v⟩ 1) N ∧
      ∀ p ∉ ⋃ l, familySet D.curve l, ∀ m, HasRectangleWinding p R m ↔ m = N p := by
  obtain ⟨N, hNc, halt, hiff⟩ := D.exists_rectangleDomain_of_class hab hbe heo hao R
  exact ⟨N, ⟨hNc, fun m => ((hiff _ (D.w_notMem_familySet m) 0).1 (hR m)).symm, halt⟩, hiff⟩

/-- **Levels that rectangles do not raise.**  Compatible levels can be chosen so that a class of
rectangles that avoids the basepoints and winds non-negatively about the points `z` does not
raise them. -/
theorem exists_isLevelSystem_rectangles {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    ∃ A, D.IsLevelSystem z A ∧ ∀ a b e o : Fin n, a < b → b < e → e < o →
      ∀ (x : D.Generator a b) (y : D.Generator b e) (z' : D.Generator e o) (v : D.Generator a o)
        (R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
          (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z'.1 v.1),
        (∀ m, HasRectangleWinding (D.w m) R 0) →
        (∀ p ∈ z, ∀ m, HasRectangleWinding p R m → 0 ≤ m) →
          A a o v ≤ A a b x + A b e y + A e o z' := by
  obtain ⟨A, hA, hrel⟩ := D.exists_isLevelSystem_relations hz hvanish
  refine ⟨A, hA, fun a b e o hab hbe heo x y z' v R hR hpos => ?_⟩
  obtain ⟨N, hN, hiff⟩ := D.exists_rectangleDomain hab.ne hbe.ne heo.ne
    ((hab.trans hbe).trans heo).ne R hR
  have h := hrel _ N hN
  simp only [map_sub, map_add, linearCombination_single, one_smul] at h
  have : (0 : ℤ) ≤ ∑ p ∈ z, N p := Finset.sum_nonneg fun p hp =>
    hpos p hp _ ((hiff p (hz p hp) _).2 rfl)
  have : (0 : ℚ) ≤ ((∑ p ∈ z, N p : ℤ) : ℚ) := by exact_mod_cast this
  linarith

end MultiDiagram

end FloerAnalysis
