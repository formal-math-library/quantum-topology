/-
The domains of classes of a pointed diagram differ by its periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Periodic domains of a pointed diagram from classes

The circles of a pointed diagram are closed, so the general statements on classes with the same
ends apply: two such classes whose domains agree at the basepoints differ by a periodic domain,
and so does a class from a generator to itself from a constant.

## Main results

* `FloerAnalysis.PointedDiagram.isPeriodicDomain_sub`: two classes with the same ends.
* `FloerAnalysis.PointedDiagram.isPeriodicDomain_sub_const`: a class from a tuple to itself.
-/

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) {x y : SymmetricProductSpace D.Surface D.d}

/-- The domains of two classes with the same ends that agree at the basepoints differ by a
periodic domain that avoids the basepoints. -/
theorem isPeriodicDomain_sub
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f')
    (h : ∀ m, f (D.w m) = f' (D.w m)) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) (f' - f) :=
  hf.isPeriodicDomain_sub (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
    hf' (by rintro _ ⟨m, rfl⟩; exact h m)

/-- The domain of a class from a tuple to itself with one coefficient `c` at all basepoints, less
`c`, is a periodic domain that avoids the basepoints. -/
theorem isPeriodicDomain_sub_const
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) {c : ℤ}
    (h : ∀ m, f (D.w m) = c) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) fun p => f p - c :=
  hf.isPeriodicDomain_sub_const (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) (by rintro _ ⟨m, rfl⟩; exact h m)

end FloerAnalysis.PointedDiagram
