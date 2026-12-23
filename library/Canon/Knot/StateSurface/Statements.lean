/-
Essentiality and fibring of all-A state surfaces.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Presents
import Canon.Diagram.Reduced
import Canon.Knot.Ambient
import Canon.Knot.AdaptedExterior
import Canon.Knot.StateSurface
import Canon.LinkPoly.Jones
import Canon.Manifold3.EssentialByDiscs
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# State surfaces of adequate diagrams

For a connected `A`-adequate diagram the all-`A` state surface is essential in the link exterior
(Ozawa), and it is a fibre exactly when the next-to-lowest coefficient of the Jones polynomial
vanishes (Futer, Kalfagianni and Purcell).
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Ozawa's theorem.** Let the connected `A`-adequate code `(P, o)` be a diagram of the link `K`
of the 3-sphere. Then `K` is isotopic to a link in diagram position carrying an all-`A` state
surface `S_A`, with an exterior adapted to it, and for all such data `S_A ∩ M_K` is a properly
embedded surface of the exterior `M_K` which is incompressible and boundary-incompressible.

Catalogue: qt-thm-w-essentiality-of-the-all-a-state-surface-ozawa
Convention: "incompressible" also says, as is standard, that no component of the surface tested is a sphere, a projective plane or a disc that can be pushed into the boundary.
First proved or stated (we believe): Ozawa (2011), Essential state surfaces for knots and links. -/
theorem isEssential_allAStateSurface {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3)))
        (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F ∧
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) ∧
    ∀ (D : Diagram.PlaneDiagram n)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      P.Presents o D → D.IsAllAStateSurface L F →
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
          Manifold3.IsEssentialByDiscs (Subtype.val ⁻¹' (stereoInv '' F) : Set E) :=
  sorry

/-- **The vanishing of the next-to-lowest Jones coefficient detects the state surface as a
fibre.** Let the connected `A`-adequate code `(P, o)` be a diagram of the link `K`, and let `t^k`
be the lowest power of `t` in `V_K`, of coefficient not zero. Then the coefficient of `t^(k+1)`
is zero exactly when the exterior of the link fibres over the circle with some fibre isotopic to
the all-`A` state surface. The Jones polynomial is written in `T = t^(1/2)`.

Catalogue: qt-thm-w-vanishing-of-the-penultimate-jones-coefficient-d
First proved or stated (we believe): Futer, Kalfagianni, Purcell (2011), Guts of surfaces and the colored Jones polynomial. -/
theorem jones_coeff_eq_zero_iff_allAStateSurface_fibre {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3)))
        (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F ∧
        L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) ∧
    ∀ (k : ℤ), IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      ∀ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        P.Presents o D → D.IsAllAStateSurface L F →
          L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
            ((LinkPoly.jones P o).coeff (k + 2) = 0 ↔
              ∃ p : C(E, Circle),
                (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
                ∃ z : Circle,
                  AmbientIsotopic (Subtype.val ⁻¹' (stereoInv '' F) : Set E) (p ⁻¹' {z})) :=
  sorry

end Knot
