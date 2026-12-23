/-
The local triangles of the two maps of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame

/-!
# Local triangles in tunnels and on the torus

A small triangle of either map of the surgery triangle is made up of one triangle for each upper
circle.  The one of the tunnel `i` lies over less than half a turn in the thin band, the one of
the torus in the thin cross off the little squares at the crossing of meridian and longitude.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsTriangleSupport`: the place of a local triangle.
* `FloerAnalysis.Surgery.TriangleFrame.HasLocalTriangle`: a local triangle with given vertices.
-/

open Set Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold Manifold3
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- In the tunnel `i` the set lies over less than half a turn at heights up to `3 ε`; on the torus
in the cross of width `2 ε`, off the squares of half side `ε / 10` about the integral points. -/
def IsTriangleSupport (ε : ℝ) (j : Fin (t + 1)) (K : Set S) : Prop :=
  (∀ i : Fin t, j = i.castSucc → ∃ L R : ℝ, R < L + π ∧
    K ⊆ F.band i '' (Icc L R ×ˢ Icc (-(3 * ε)) (3 * ε))) ∧
  (j = Fin.last t → K ⊆ F.torus ''
    {x | x ∈ cross (2 * ε) ∧ ∀ m n : ℤ, ε / 10 ≤ |x.1 - m| ∨ ε / 10 ≤ |x.2 - n|})

variable [RiemannSurface S]

/-- The lower circle `k` and the circles `j` of two upper systems bound in the place of `j` the
region of a small translate with the vertices `x`, `y`, `v`. -/
def HasLocalTriangle (β γ : Fin (t + 1) → Circle → S) (ε : ℝ) (k j : Fin (t + 1)) (x y v : S) :
    Prop :=
  ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
    HS.IsTranslateRegion (circleSet F.lower) (F.lower k) (β j) (γ j) K E Φ Ψ φ ∧
    Ψ (-I) = x ∧ Ψ (-1) = y ∧ Ψ I = v ∧ F.IsTriangleSupport ε j K

end FloerAnalysis.Surgery.TriangleFrame

end
