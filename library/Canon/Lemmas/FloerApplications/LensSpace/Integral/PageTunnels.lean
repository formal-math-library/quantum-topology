/-
Tunnels swept by strips of a page of an open book of a knot.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TunnelSurface
import Canon.HeegaardFloer.Contact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tunnels in a page

Strips in the page of angle `π` of an open book with one binding circle, swept a little by the
turn of the pages, are charts of tunnels for a tube of the binding.  The exterior of the tube with
these tunnels is then swept by the page off the tube, from the height of the tunnels to one turn
less that height at the image under the monodromy.

Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Section 4: the large
surgeries on a knot are read on one diagram; for a fibred knot the tunnels may lie in a fibre.

## Main definitions

* `FarFloer.LensSpace.pageTunnel`: the swept strips.
* `FarFloer.LensSpace.IsPageTunnels`: the setting.
* `FarFloer.LensSpace.cutPage`, `FarFloer.LensSpace.pageRim`: the page off the tube and its
  boundary circle.
* `FarFloer.LensSpace.pageOffset`: the half height in angle of the tunnels over the page.
* `FarFloer.LensSpace.pageSweep`: the parametrisation of the exterior.
-/

open Set Function Manifold3.TunnelFilling
open scoped Manifold ContDiff Real
open HeegaardFloer.IsContactDiagram (IsPageTurn)

noncomputable section

namespace FarFloer.LensSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ}

/-- The strips `G` swept by the turn `H` through the angles of absolute value less than a
quarter turn. -/
def pageTunnel (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M) (i : Fin d) (q : E3) : M :=
  H (Real.arctan (q 0)) (G i (q 1, q 2))

/-- The page of angle `π` off the open tube. -/
def cutPage (θ : M → ℂ) (T : Knot.Tube K) : Set M :=
  {q | θ q = -1} \ T.openTube

/-- The boundary circle of the page off the tube. -/
def pageRim (T : Knot.Tube K) : Set M :=
  T 0 '' (univ ×ˢ {(-1 : ℂ)})

/-- The angle is the direction of the disc coordinate in the tube, the tube turns with the pages,
and the strips `G` lie in the page and sweep charts of tunnels. -/
structure IsPageTunnels (θ : M → ℂ) (H : ℝ → M ≃ₜ M) (T : Knot.Tube K)
    (G : Fin d → ℝ × ℝ → M) : Prop where
  /-- The angle is continuous off the binding. -/
  continuousOn : ContinuousOn θ (⋃ j, range (K j))ᶜ
  /-- It has modulus one. -/
  norm_eq_one : ∀ x ∉ ⋃ j, range (K j), ‖θ x‖ = 1
  /-- In the tube it is the direction of the disc coordinate. -/
  angle_tube : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → θ (T 0 (t, w)) = w / (‖w‖ : ℂ)
  /-- The pages turn. -/
  isPageTurn : IsPageTurn K θ H
  /-- The turn is a flow. -/
  turn_add : ∀ s t x, H (s + t) x = H s (H t x)
  /-- In the closed tube it turns the discs. -/
  turn_tube : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
    H u (T 0 (t, w)) = T 0 (t, (Circle.exp u : ℂ) * w)
  /-- The strips lie in the page off the binding. -/
  mem_page : ∀ i p, θ (G i p) = -1 ∧ G i p ∉ ⋃ j, range (K j)
  /-- They sweep charts of tunnels. -/
  isTunnelCharts : IsTunnelCharts T.closedTube (pageTunnel H G)

/-- Half the width in the first coordinate of the tunnel at the other two. -/
def profileWidth (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (max (FloerAnalysis.Surgery.sideSq p.2 - p.1 ^ 2) 0)

/-- Half the height in angle of the tunnels over a point of the page, zero off the strips. -/
def pageOffset (G : Fin d → ℝ × ℝ → M) (q : M) : ℝ :=
  ∑ i, extend (G i) (fun p => Real.arctan (profileWidth p)) 0 q

/-- The open profiles of the tunnels in the page. -/
def pageProfile (G : Fin d → ℝ × ℝ → M) : Set M :=
  ⋃ i, G i '' {p | |p.2| ≤ 1 ∧ p.1 ^ 2 < FloerAnalysis.Surgery.sideSq p.2}

/-- The closed profiles of the tunnels in the page. -/
def pageProfileClosure (G : Fin d → ℝ × ℝ → M) : Set M :=
  ⋃ i, G i '' {p | |p.2| ≤ 1 ∧ p.1 ^ 2 ≤ FloerAnalysis.Surgery.sideSq p.2}

/-- The point over `q` at the part `s` of the way from the tunnels to the tunnels of its image
under the monodromy. -/
def pageSweep (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M) (a : M × ℝ) : M :=
  H ((1 - a.2) * pageOffset G a.1 + a.2 * (2 * π - pageOffset G (H (2 * π) a.1))) a.1

end FarFloer.LensSpace

end
