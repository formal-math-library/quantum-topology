/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# The indeterminacy of the relative grading from periodic classes

The indeterminacy of the relative grading is formed from the numbers `μ - 2 n` of all classes of
Whitney disks from a generator to itself.  In genus at least two a multiple of the surface can be
taken off the domain of such a class, which lowers `μ` by `2 n` and makes the multiplicity `n` at
the basepoint zero.  So the indeterminacy is the greatest common divisor of the Maslov indices of
the periodic classes.

## Main results

* `Checks.RelativeGrading.exists_periodic`: the periodic class that a class gives.
* `Checks.RelativeGrading.dvd_gradingIndeterminacy_iff`: the common divisors.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Checks.RelativeGrading

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The classes of Whitney disks of the diagram from a generator to itself. -/
abbrev LoopClass (x : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x

variable {D}

/-- The basepoint lies off the curves. -/
theorem basepoint_mem_offCurves : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have h := fun j => DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 j
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- In genus at least two a class from a generator to itself of index `μ` and multiplicity `n` at
the basepoint gives a periodic class, of index `μ - 2 n` and multiplicity zero. -/
theorem exists_periodic (hg : 2 ≤ D.genus) {x : D.Generator} {ψ : LoopClass D x} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ n) :
    ∃ φ : LoopClass D x,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ (μ - 2 * n) ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 := by
  let P := AnalyticBridge.pointed D (by omega)
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  obtain ⟨χ, hχ⟩ := PointedDiagram.exists_isDomain_const (D := P)
    (show 2 ≤ D.genus + 1 - 1 by omega) x (-n)
  have hφ := isDomain_juxtapose x.2 x.2 x.2 hf hχ
  obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses (juxtapose ψ χ)
  have h : μ' = μ + 2 * -n * (1 : ℕ) :=
    P.isMaslovIndex_eq_add hμ hμ' hf hφ (n := -n) fun _ _ => rfl
  have h' : μ - 2 * n = μ' := by rw [h]; push_cast; ring
  refine ⟨juxtapose ψ χ, h' ▸ hμ', (hφ _ basepoint_mem_offCurves 0).2 ?_⟩
  rw [Pi.add_apply, ← (hf _ basepoint_mem_offCurves n).1 hn, add_neg_cancel]

/-- **In genus at least two the indeterminacy is read off the periodic classes**: an integer
divides it exactly when it divides the Maslov index of every periodic class at the generators of
the set, so it is the greatest common divisor of these indices. -/
theorem dvd_gradingIndeterminacy_iff (hg : 2 ≤ D.genus) (G : Set D.Generator) (c : ℤ) :
    c ∣ D.gradingIndeterminacy G ↔ ∀ x ∈ G, ∀ (φ : LoopClass D x) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 → c ∣ μ := by
  refine ⟨fun h x hx φ μ hμ hφ => h.trans (Int.natAbs_dvd.2 ?_), fun h => Int.dvd_natAbs.2 ?_⟩
  · exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).1
      (Ideal.subset_span ⟨x, hx, φ, μ, 0, hμ, hφ, by ring⟩)
  · refine Ideal.mem_span_singleton.1
      ((Ideal.span_le (I := Ideal.span {c})).2 ?_ (Submodule.IsPrincipal.generator_mem _))
    rintro _ ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
    obtain ⟨φ, hφ, hφ0⟩ := exists_periodic hg hμ hn
    exact Ideal.mem_span_singleton.2 (h x hx φ _ hφ hφ0)

end Checks.RelativeGrading
