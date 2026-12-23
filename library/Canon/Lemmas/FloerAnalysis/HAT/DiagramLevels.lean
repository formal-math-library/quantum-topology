/-
Levels for the hat complex of a pointed diagram, and the differential does not raise them.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.HAT.LevelExistence

/-!
# The filtration of the hat complex of a pointed diagram

A finite set of points that filters the hat complex lies off the circles and has levels.  A class
with a holomorphic disc has a domain without negative coefficient, so a generator in the
differential of another has no higher level (Ozsváth and Szabó, Lemma 3.2).

## Main results

* `FloerAnalysis.PointedDiagram.exists_isLevel`: levels exist.
* `FloerAnalysis.PointedDiagram.level_le_of_mem_support`: the differential does not raise them.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A set of points that filters the hat complex lies off the circles. -/
theorem VanishesOnPeriodic.mem_offCurves (hz : D.VanishesOnPeriodic z) {p : D.Surface}
    (hp : p ∈ z) : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
  notMem_of_vanishes_periodic
    (Set.disjoint_left.2 (by rintro _ ⟨m, rfl⟩; exact D.w_notMem m)) hz p hp

/-- **Levels exist** for a set of points that filters the hat complex: the domain of a class from
a generator to itself with one coefficient at all basepoints, less that coefficient, is periodic. -/
theorem exists_isLevel (hz : D.VanishesOnPeriodic z) {Γ : Type*} [AddCommGroupWithOne Γ] :
    ∃ L : D.Generator → Γ, D.IsLevel z L :=
  exists_level_of_periodic (fun m => D.w_notMem m) hz fun _x _φ _f _c hf hc =>
    hf.isPeriodicDomain_sub_const (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (by rintro _ ⟨m, rfl⟩; exact hc m)

/-- **The differential does not raise a level.** -/
theorem level_le_of_mem_support (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (hz : D.VanishesOnPeriodic z) {Γ : Type*} [AddCommGroupWithOne Γ]
    [PartialOrder Γ] [IsOrderedAddMonoid Γ] [ZeroLEOneClass Γ] {L : D.Generator → Γ}
    (hL : D.IsLevel z L) {x y : D.Generator}
    (hy : y ∈ (D.hatDifferential J (Finsupp.single x 1)).support) : L y ≤ L x := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  rw [Finsupp.mem_support_iff] at hy
  obtain ⟨φ, -, ⟨-, hw⟩, hne⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  obtain ⟨-, u, hu, -⟩ := hne
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  have h := hL x y φ 0 f (fun i => (hw i 0).2 rfl)
    fun p hp => (hf p (hz.mem_offCurves hp) _).2 rfl
  rw [← sub_nonneg, h]
  exact Int.cast_nonneg (Finset.sum_nonneg fun p hp => by
    simpa using hpos p (hz.mem_offCurves hp))

end FloerAnalysis.PointedDiagram
