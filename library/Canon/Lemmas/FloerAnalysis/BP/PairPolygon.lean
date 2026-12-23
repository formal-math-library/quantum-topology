/-
Empty polygons of a diagram and of the diagram with an added pair of circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.BP.PairClass

/-!
# Polygons and an added pair of circles

Let a function be constant near the points off the old circles and zero at a common point `u` of
the new circles.  Then it is an empty polygon between two generators of the larger diagram with
the point `u` exactly when it is one between the old generators, as soon as it is the domain of
classes in both: the closed regions of value one are the same sets, and only old crossings have
point measure `1/4` or `3/4`.

## Main results

* `FloerAnalysis.BP.PairData.isEmptyPolygon_iff`: the polygons correspond.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP.PairData

variable {D : PointedDiagram} (P : PairData D) {g : D.Surface → ℤ}

/-- Zero and one are the values off all circles exactly when they are those off the old ones. -/
theorem forall_zero_or_one_iff (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) :
    (∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper, g x = 0 ∨ g x = 1) ↔
      ∀ x ∉ old (D := D), g x = 0 ∨ g x = 1 :=
  ⟨fun h _ hx => extend_mem_of_forall (T := {v | v = 0 ∨ v = 1}) P.old_compl_subset_closure
    (fun _ _ => rfl) hg h hx, fun h x hx => h x (P.compl_subset_compl_old hx)⟩

/-- The closure of the regions of value one stays. -/
theorem closure_value_one (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) :
    closure {q ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) | g q = 1} =
      closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | g q = 1} :=
  closure_level_eq P.compl_subset_compl_old P.old_compl_subset_closure (fun _ _ => rfl) hg 1

/-- For values zero and one the crossings of point measure `1/4` or `3/4` are old and have the
same measure in both diagrams. -/
theorem pointMeasureAt_iff (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (h01 : ∀ x ∉ old (D := D), g x = 0 ∨ g x = 1) {v : ℚ} (hv : v = 1 / 4 ∨ v = 3 / 4)
    (p : D.Surface) :
    (IsCrossing (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) p ∧
        pointMeasureAt (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) g p = v) ↔
      (IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ∧
        pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) g p = v) := by
  rw [isCrossing_iff P.addPair, isCrossing_iff D]
  by_cases hold : p ∈ circleSet D.lower ∩ circleSet D.upper
  · have hbig : p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := by
      rw [P.circleSet_lower, P.circleSet_upper]
      exact ⟨Or.inr hold.1, Or.inr hold.2⟩
    simp only [hold, hbig, true_and, P.pointMeasureAt_old hg hold]
  · refine ⟨fun ⟨hp, hval⟩ => ?_, fun h => absurd h.1 hold⟩
    obtain ⟨h1, h3⟩ := P.pointMeasureAt_new hg ((P.forall_zero_or_one_iff hg).2 h01) hp hold
    rcases hv with rfl | rfl
    exacts [absurd hval h1, absurd hval h3]

/-- **Polygons correspond.**  Off the new circles the polygon has no jump, and the new point `u`
lies off it. -/
theorem isEmptyPolygon_iff (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) (hgu : g u = 0) {n : ℕ}
    {x y : SymmetricProductSpace D.Surface D.d}
    (hbig : ∃ φ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
      (appendPoint (x, u)) (appendPoint (y, u)),
      IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) φ g)
    (hsmall : ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) :
    IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) n (appendPoint (x, u))
        (appendPoint (y, u)) g ↔
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) n x y g := by
  have hc := P.closure_value_one hg
  have huc : u ∉ closure {q ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) |
      g q = 1} :=
    notMem_closure_level (fun _ _ => rfl) hg (disjoint_left.1 P.disjoint_new.1 hu.1)
      (by rw [hgu]; exact zero_ne_one)
  constructor
  · rintro ⟨-, h01, hd, hq, hno, hpts⟩
    have h01' := (P.forall_zero_or_one_iff hg).1 h01
    refine ⟨hsmall, h01', hc ▸ hd, ?_, fun p hp h => hno p ?_ ?_, fun p hp => hc ▸ hpts p ?_⟩
    · rw [← hq]
      exact congrArg Set.encard (Set.ext fun p =>
        (P.pointMeasureAt_iff hg h01' (Or.inl rfl) p).symm)
    · exact ((P.pointMeasureAt_iff hg h01' (Or.inr rfl) p).2 ⟨hp, h⟩).1
    · exact ((P.pointMeasureAt_iff hg h01' (Or.inr rfl) p).2 ⟨hp, h⟩).2
    · exact hp.imp (fun h => by rw [points_appendPoint]; exact Multiset.mem_cons_of_mem h)
        fun h => by rw [points_appendPoint]; exact Multiset.mem_cons_of_mem h
  · rintro ⟨-, h01', hd, hq, hno, hpts⟩
    refine ⟨hbig, (P.forall_zero_or_one_iff hg).2 h01', hc ▸ hd, ?_, fun p hp h => hno p ?_ ?_,
      fun p hp => ?_⟩
    · rw [← hq]
      exact congrArg Set.encard (Set.ext fun p => P.pointMeasureAt_iff hg h01' (Or.inl rfl) p)
    · exact ((P.pointMeasureAt_iff hg h01' (Or.inr rfl) p).1 ⟨hp, h⟩).1
    · exact ((P.pointMeasureAt_iff hg h01' (Or.inr rfl) p).1 ⟨hp, h⟩).2
    · simp only [points_appendPoint, Multiset.mem_cons] at hp
      rcases hp with (rfl | hp) | (rfl | hp)
      · exact fun hi => huc (interior_subset hi)
      · rw [hc]; exact hpts p (Or.inl hp)
      · exact fun hi => huc (interior_subset hi)
      · rw [hc]; exact hpts p (Or.inr hp)

end FloerAnalysis.BP.PairData
