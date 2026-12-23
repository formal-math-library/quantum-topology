/-
Triangulations of labelled stratified manifolds.
-/
import Canon.Lemmas.DefectTQFT.SmoothSphere.Basic

/-!
# Triangulations of labelled stratified manifolds

A labelled complex of any dimension and shift triangulates a manifold with smooth oriented strata
and labels when a homeomorphism of its realisation keeps the labels and the orientations of the
strata.  No smoothness is asked.

## Main definition

* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation`
-/

open OrientedStratified

universe u v

namespace DefectTQFT.StratifiedComplex

/-- The homeomorphism `h` of the realisation of the complex `K` triangulates the manifold with
strata `S` and labels `k`: it keeps the labels, and the coordinates of a simplex that is top in its
stratum have its sign for the orientation of the stratum. -/
structure IsLabelledTriangulation {n c d : ℕ} {L : Fin (n + 1) → Type v} {X : Type u}
    [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} (K : StratifiedComplex L c)
    (S : Stratification C d X) (k : X → Σ i, L i) (h : K.Space ≃ₜ X) : Prop where
  labelAt_eq : ∀ x, K.labelAt x = some (k (h x))
  hasTopCoordinates : ∀ {j s} (hs : s.card = j + 1), K.IsTop s → ∀ {x}, K.support x.1 = s →
    S.HasTopCoordinates j (K.orient s) (fun y => simplexCoords hs (h.symm y).1) (h x)

end DefectTQFT.StratifiedComplex
