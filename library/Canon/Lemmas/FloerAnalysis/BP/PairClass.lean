/-
Classes of a diagram with a point of an added pair of circles appended.
-/
import Canon.Lemmas.FloerAnalysis.BP.AddPair
import Canon.Lemmas.FloerAnalysis.BP.AppendIndex
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Classes with a common point of an added pair of circles appended

In a diagram with an added pair of circles a class of the smaller diagram gets a common point `e`
of the new circles appended.  The multiplicities away from `e` stay, so the domain stays, and the
Maslov index grows by twice the multiplicity at `e`.

## Main results

* `FloerAnalysis.BP.PairData.liftClass`: the class with the point appended.
* `FloerAnalysis.BP.PairData.isMaslovIndex_liftClass`: its index.
* `FloerAnalysis.BP.PairData.isDomain_liftClass`: its domain.
-/

open Set Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.BP.PairData

variable {D : PointedDiagram} (P : PairData D)

/-- Appending a point of the new lower circle carries the lower torus into the larger one. -/
theorem appendPoint_mem_lower {e : D.Surface} (he : e ∈ range P.a)
    {t : SymmetricProductSpace D.Surface D.d} (ht : t ∈ torus (range ∘ D.lower)) :
    appendPoint (t, e) ∈ torus (range ∘ P.addPair.lower) :=
  appendPoint_mem_torus (γ := range ∘ P.addPair.lower) (i := 0) he
    (by rw [P.lower_comp_succAbove]; exact ht)

/-- Appending a point of the new upper circle carries the upper torus into the larger one. -/
theorem appendPoint_mem_upper {e : D.Surface} (he : e ∈ range P.b)
    {t : SymmetricProductSpace D.Surface D.d} (ht : t ∈ torus (range ∘ D.upper)) :
    appendPoint (t, e) ∈ torus (range ∘ P.addPair.upper) :=
  appendPoint_mem_torus (γ := range ∘ P.addPair.upper) (i := 0) he
    (by rw [P.upper_comp_succAbove]; exact ht)

variable {x y : SymmetricProductSpace D.Surface D.d}

/-- The class with the common point `e` of the new circles appended. -/
def liftClass (e : ↥(range P.a ∩ range P.b)) :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y →
      WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (appendPoint (x, (e : D.Surface))) (appendPoint (y, (e : D.Surface))) :=
  appendClass (fun _ => P.appendPoint_mem_lower e.2.1) fun _ => P.appendPoint_mem_upper e.2.2

/-- The multiplicity away from the appended point stays. -/
theorem isClassMultiplicity_liftClass {e : ↥(range P.a ∩ range P.b)} {p : D.Surface}
    (hpe : p ≠ e) {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {n : ℤ} (h : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n) :
    IsClassMultiplicity (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) p (P.liftClass e φ) n :=
  isClassMultiplicity_appendClass _ _ hpe h

/-- The common points of the new circles lie off the old circles. -/
theorem notMem_old {e : D.Surface} (he : e ∈ range P.a ∩ range P.b) (i : Fin D.d) :
    e ∉ range (D.lower i) ∧ e ∉ range (D.upper i) :=
  ⟨disjoint_left.1 (P.a_disjoint i) he.1, disjoint_left.1 (P.a_disjoint_upper i) he.1⟩

/-- A point off the circles of the larger diagram is off those of the smaller. -/
theorem offCurves_subset :
    offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ⊆
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  intro p hp h
  refine hp ?_
  simp only [curveUnion, mem_union, mem_iUnion, Function.comp_apply] at h ⊢
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i.succ, by simpa using hi⟩
  · exact Or.inr ⟨i.succ, by simpa using hi⟩

/-- The domain of the class with the point appended is that of the class. -/
theorem isDomain_liftClass {e : ↥(range P.a ∩ range P.b)}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) (P.liftClass e φ) f := by
  intro p hp n
  have hmem : ∀ k : Fin (D.d + 1), p ∉ range (P.addPair.lower k) ∧ p ∉ range (P.addPair.upper k) :=
    fun k => ⟨fun h => hp (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
      fun h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  have hpe : p ≠ e := fun h => (hmem 0).1 (by simpa [h] using e.2.1)
  have hlift := P.isClassMultiplicity_liftClass (e := e) hpe
    ((hf p (P.offCurves_subset hp) (f p)).2 rfl)
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun k => (hmem k).1) (fun k => (hmem k).2) hn hlift,
    fun hn => hn ▸ hlift⟩

/-- **The index with the point appended** grows by twice the multiplicity at it. -/
theorem isMaslovIndex_liftClass (e : ↥(range P.a ∩ range P.b))
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (e : D.Surface) φ n) :
    IsMaslovIndex (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) (P.liftClass e φ)
      (μ + 2 * n) := by
  obtain ⟨u, hu, rfl, hu'⟩ := hμ
  have hlu := isWhitneyDisk_appendDisc (fun _ => P.appendPoint_mem_lower e.2.1)
    (fun _ => P.appendPoint_mem_upper e.2.2) hu
  have : IsManifold 𝓘(ℂ, Fin (D.d + 1) → ℂ) 1 (SymmetricProductSpace D.Surface (D.d + 1)) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨μ', hμ', -⟩ := HeegaardFloer.ClassMaslov.exists_maslovIndex_family
    (q := (SymmetricProductSpace.mk : (Fin (D.d + 1) → D.Surface) → _))
    SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    (a := P.addPair.lower) (b := P.addPair.upper)
    P.addPair.isCurveFamily_lower P.addPair.isCurveFamily_upper
    (ContinuousMap.HomotopicWith.refl (appendDisc u e) hlu)
  have hw : HasWindingAt (e : D.Surface) u n := by
    obtain ⟨G, hG, hGl, hGn⟩ := (CLS.hasClassMultiplicity_iff_exists_hasWinding
      (fun k => (P.notMem_old e.2 k).1) (fun k => (P.notMem_old e.2 k).2) hu).1 hn
    exact ⟨G, hG, hGl, hGn⟩
  have he := maslovIndex_appendDisc D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    P.addPair.isCurveFamily_lower P.addPair.isCurveFamily_upper P.addPair.crosses e.2.1 e.2.2
    hx hy hu hu' hμ' hw
  exact ⟨appendDisc u e, hlu, rfl, he ▸ hμ'⟩

end FloerAnalysis.BP.PairData
