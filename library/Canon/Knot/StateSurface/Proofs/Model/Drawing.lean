/-
Every link diagram of the sphere can be drawn for an all-A state surface.
-/
import Canon.Knot.StateSurface.Proofs.Model.Discs
import Canon.Diagram.Presents
import Canon.Lemmas.Knot.Sphere

/-!
# Drawing a diagram for its all-A state surface

A link of the sphere with a diagram is isotopic to a low link in diagram position over that
diagram, with boxes about its crossings and discs inside its state circles: the data of the
all-`A` state surface.

## Main results

* `SkeinStructure.StateSurface.exists_drawing`
-/

open Metric
open scoped Manifold

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ}

/-- A diagram of a link of the sphere has boxes, discs inside its state circles and a low link in
diagram position over them which is isotopic to the link. -/
theorem exists_drawing (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {P : Diagram.PD} {o : P.Orientation} (hK : P.IsDiagramOfSphere o K) :
    ∃ (D : PlaneDiagram n) (X : BoxSystem D) (_ : X.StateDiscs) (δ : ℝ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ X.IsLow δ ∧ D.IsProjectionOf L ∧
      (∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
        L (X.overComp x) (X.overParam x + X.unit * u) = lift (X.box x (u, 0)) (δ * profile u) ∧
        L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
          lift (X.box x (0, u)) (-(δ * profile u))) ∧
      (∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0) ∧
      ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) (fun s => δ * profile s)
        (fun s => -(δ * profile s)) := by
  obtain ⟨L₀, hK₀, D, hP, hD⟩ := hK
  obtain ⟨X⟩ := nonempty_boxSystem D
  obtain ⟨S⟩ := X.nonempty_stateDiscs
  obtain ⟨δ, hδ⟩ := X.exists_isLow
  obtain ⟨L, hL, hax, hflat, hbox⟩ := X.exists_link hδ.1
  exact ⟨D, X, S, δ, L, hK₀.trans
    (Knot.Link.IsotopicB.toSphere (hL.isDiagramOf_iff_isotopic.1 hD)), hP, hδ, hL, hax, hflat,
    hbox⟩

end SkeinStructure.StateSurface
