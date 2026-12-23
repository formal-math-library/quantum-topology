/-
Lemmas only: gluing with signs at the three vertices is all that the signed ends ask for.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.PositiveCoordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedBreakings

/-!
# Gluing with signs at a vertex

At each vertex a configuration over a class of index one has to be glued so that the sign of the
configuration, times a coordinate of sign one, grows along the neck.  This is the input on signs
of the three vertices.

## Main results

* `FarFloer.Signs.HasGluedSigns`: the input at one vertex.
-/

open Set Metric HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- Over good paths and a regular family every configuration at the vertex `k` over a `w`-free
class of index one is glued with its sign, read in the coordinates of sign one. -/
def HasGluedSigns (k : Fin 3) : Prop :=
  ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)] (n : ℕ) (N : MultiDiagram n) (Δ : MultiAnalyticData N) (i j l : Fin n)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (J : Fin n → Fin n → N.PathOn),
    Δ.IsGoodPath 4 i j hij (J i j) → Δ.IsGoodPath 4 j l hjl (J j l) →
    Δ.IsGoodPath 4 i l hil (J i l) → ∀ K, Δ.IsRegularFamily 4 J i j l K →
    ∀ (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)))
      (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)))
      (G : Set (N.Generator i j))
      (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G), K ∈ 𝒦 →
    ∀ (m : ℕ) (e : SymmetricProductSpace N.Surface N.d → EuclideanSpace ℝ (Fin m))
      (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin N.d → ℂ) (torus (range ∘ N.curve b))
        (torus (range ∘ N.curve a)) e)
      (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l) (c : N.TriClass x y v),
      IsWFreeTriangle N.w c →
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) c 1 →
      ∀ t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
          x y v,
        N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0 (N.ModuliPoints K) t = c →
        N.breakingVertex t = k →
        letI : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
          (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
        IsGluedWithSign (Subtype.val : triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K c →
            C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d))
          (N.breakingVertex t) (N.breakingPoint (fun _ _ _ _ a => a.1) t) (N.breakingDisc t)
          (positiveTriangleCoordinates o 4 K c Subtype.val) (breakingSign o K t)

end FarFloer.Signs

end
