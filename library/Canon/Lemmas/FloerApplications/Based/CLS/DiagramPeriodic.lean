/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic

/-!
# Periodic domains of a based diagram from classes

The results of
`Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold

namespace FarFloer.Based.BasedDiagram

open FloerAnalysis

variable (D : BasedDiagram) {x y : SymmetricProductSpace D.Surface D.d}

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

end FarFloer.Based.BasedDiagram
