/-
Classes of Whitney disks with prescribed domains on a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.ComponentDomain
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Classes with prescribed domains on a pointed diagram

On a diagram with at least two circles in each family every function on the regions with the
corners of two generators is the domain of a class between them.  In particular periodic domains
and constants are domains of classes from a generator to itself.

## Main results

* `FloerAnalysis.PointedDiagram.exists_isDomain_of_hasCorners`: a class with given corners.
* `FloerAnalysis.PointedDiagram.exists_isDomain_of_isPeriodicDomain`: periodic domains.
* `FloerAnalysis.PointedDiagram.exists_isDomain_const`: constants.
* `FloerAnalysis.PointedDiagram.exists_isDomain_add`: adding a periodic domain.
* `FloerAnalysis.PointedDiagram.exists_isDomain_apply_w`: prescribed values at the basepoints.
-/

open Set Filter Topology HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- A function that is constant on the regions and has the corners of two generators is the
domain of a class between them. -/
theorem exists_isDomain_of_hasCorners (hd : 2 ≤ D.d) (x y : D.Generator) {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    (hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) f x.1 y.1) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f :=
  FloerAnalysis.exists_isDomain_of_hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hd hf hK x.2 y.2

/-- Every periodic domain is the domain of a class from a generator to itself. -/
theorem exists_isDomain_of_isPeriodicDomain (hd : 2 ≤ D.d) (x : D.Generator)
    {B : Set D.Surface} {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) B f) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f :=
  exists_isDomain_of_hasCorners hd x x (DomainBoundary.eq_on_regions_of_isPeriodicDomain hf)
    (DomainBoundary.hasCorners_of_isPeriodicDomain D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses hf x.1)

/-- Every constant is the domain of a class from a generator to itself. -/
theorem exists_isDomain_const (hd : 2 ≤ D.d) (x : D.Generator) (c : ℤ) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun _ => c := by
  refine exists_isDomain_of_isPeriodicDomain hd x (B := ∅)
    ⟨fun _ _ _ _ => rfl, fun _ h => absurd h (notMem_empty _), fun p _ e _ q _ => ?_⟩
  rw [← Finset.sum_mul, show ∑ j : ZMod 4, (-1 : ℤ) ^ j.val = 0 from by decide, zero_mul]

/-- The domain of a class plus a periodic domain is the domain of a class with the same ends. -/
theorem exists_isDomain_add (hd : 2 ≤ D.d) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {B : Set D.Surface} {f g : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) B g) :
    ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (f + g) := by
  obtain ⟨χ, hχ⟩ := exists_isDomain_of_isPeriodicDomain hd y hg
  exact ⟨_, isDomain_juxtapose x.2 y.2 y.2 hf hχ⟩

/-- The values of the domain at the basepoints can be prescribed without moving the ends. -/
theorem exists_isDomain_apply_w (hd : 2 ≤ D.d) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (c : Fin D.k → ℤ) :
    ∃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f ∧
        ∀ m, f (D.w m) = c m := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨g, hg, hgw⟩ := D.exists_isPeriodicDomain_apply_w fun m => c m - f (D.w m)
  obtain ⟨ψ, hψ⟩ := exists_isDomain_add hd hf hg
  exact ⟨ψ, f + g, hψ, fun m => by simp [hgw]⟩

end FloerAnalysis.PointedDiagram
