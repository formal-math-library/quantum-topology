/-
The colouring induced on a surgery presentation by a class is unique.
-/
import Canon.Lemmas.CGP.PresentationMeridian

/-!
# Uniqueness of the induced colouring

Every ribbon of a surgery presentation has a meridian, so a class induces at most one colouring
of the ribbons.

## Main results

* `CGP.IsPresentationColouring.iff_eq`: the colourings induced by the class are the one given.
-/

open AlgebraicTopology Metric
open scoped Manifold ContDiff

namespace CGP

universe u

variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {G : Type*} [AddCommGroup G] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {g : Fin Λ.graph.ribbons → G}

/-- A class induces one colouring: if `g` is induced, the induced colourings are exactly `g`. -/
theorem IsPresentationColouring.iff_eq (h : IsPresentationColouring Tb φ Λ κ T w g)
    (g' : Fin Λ.graph.ribbons → G) :
    IsPresentationColouring Tb φ Λ κ T w g' ↔ g' = g := by
  refine ⟨fun h' => funext fun ρ => ?_, fun e => e ▸ h⟩
  obtain ⟨p, a, b, μ, hd, hμ⟩ := h.1.exists_meridian ρ
  rw [← h.2 ρ p a b hd μ hμ, ← h'.2 ρ p a b hd μ hμ]

end CGP
