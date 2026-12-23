/-
The Thurston norm of zero surgery and the knot genus: statement.
-/
import Canon.AlgebraicTopology.SurfaceClass
import Canon.Knot.Framing
import Canon.Knot.SeifertGenus
import Canon.Knot.Sphere
import Canon.Manifold3.DehnSurgery
import Canon.Surface.ChiMinus
import Canon.TopManifold.Submanifold

/-!
# A lower bound for the Thurston complexity in the zero surgery
-/

open Metric
open scoped Manifold

namespace Export

/-- Let `K` be a knot in the 3-sphere of Seifert genus `g` and `N` the result of `0`-framed Dehn
surgery on `K`. If an embedded surface `S` represents a nonzero class `α` in `H₂(N; ℤ)` and has
Thurston complexity `c`, then `max 0 (2 g - 2) ≤ c`.

Catalogue: qt-thm-w-export-le-of-hasthurstoncomplexity
Convention: the bound `g ≤ h` on two-sided non-separating closed surfaces of genus `h` in `N`, which the text assumes, is Gabai's theorem and is proved with the statement, so it is not a hypothesis here and the statement is the stronger one. -/
theorem le_of_hasThurstonComplexity.{u}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.IsZeroFramed) (N : Type u) [TopologicalSpace N]
    (hN : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) N)
    {S : Set N} (hS : TopManifold.IsProperSubmanifold 3 2 S)
    {α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)}
    (hSα : AlgebraicTopology.IsSurfaceClass S α) (hα : α ≠ 0)
    {c : ℕ} (hc : Surface.HasChiMinus S c) :
    max 0 (2 * (Knot.seifertGenus K : ℤ) - 2) ≤ (c : ℤ) :=
  sorry

end Export
