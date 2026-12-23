/-
The guts of all-A state surfaces and the penultimate Jones coefficient.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.ColoredJones.Tail.Normalisation
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.MontesinosDiagram
import Canon.Diagram.Presents
import Canon.Diagram.Prime
import Canon.Diagram.Reduced
import Canon.Diagram.ReducedStateGraph
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Diagram.TwistReduced
import Canon.Diagram.UpperPolyhedron
import Canon.Knot.AdaptedExterior
import Canon.Knot.StateSurface
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.Jones
import Canon.Manifold3.CharacteristicSubmanifold
import Canon.Manifold3.CutAlongSurface
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Guts of state surfaces

The theorems of Futer, Kalfagianni and Purcell that compute the negative Euler characteristic of
the guts of the all-`A` state surface of an adequate diagram from the next-to-lowest coefficient
of the Jones polynomial.
-/

open scoped Manifold
open Metric AlgebraicTopology Manifold3

namespace Knot

/-- **Guts and the penultimate coefficient.** Let the connected `A`-adequate code `(P, o)` be a
diagram of the link `K`, with `c` crossings and `v_A` circles in the all-`A` state, and let `b` be
its Kauffman bracket with the value `1` on a circle, `LinkPoly.unitCircleBracket P`.  The top term
of `b` is `±A^M` with `M = c + 2 v_A - 2`, all exponents are congruent to `M` modulo `4`, and the
coefficient of `A^(M-4)` has the absolute value of the coefficient `β'` of `t^(k+1)`
in `V_K`, `t^k` being its lowest power.  The Jones polynomial is written in `T = t^(1/2)`; its
coefficient of `t^k` is a unit and it depends only on `K`, so `|β'|` does too.  Suppose
`β' ≠ 0`, and let `D` be a plane diagram with code `(P, o)`.  It has all-`A` state surfaces.  Let
`S_A` be any of them, with its link.  Every neighbourhood of the link contains the complement of an
exterior adapted to `S_A`.  For every adapted exterior, let `M_A` be the exterior cut along `S_A`,
with the two sides of `S_A` for the part of the boundary on which annuli end.  Then `M_A` has a
characteristic submanifold, and `χ₋(guts M_A) + ‖E_c‖ = |β'| - 1`, where `‖E_c‖` is the least number
of complex discs needed to span the interval bundle of the upper polyhedron of the diagram.

Catalogue: qt-thm-w-guts-of-the-all-a-state-surface-and-the-penultim
First proved or stated (we believe): Futer, Kalfagianni, Purcell (2011), Guts of surfaces and the colored Jones polynomial. -/
theorem negEulerCharacteristic_guts_add_complexDiscNumber {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k ∧
      |(LinkPoly.jones P o).coeff k| = 1) ∧
    (∀ (P' : Diagram.PD) (o' : P'.Orientation), P'.IsDiagramOfSphere o' K →
      LinkPoly.jones P' o' = LinkPoly.jones P o) ∧
    (∀ M : ℤ,
      M = P.numCrossings + 2 * (P.numCircles fun _ : Fin P.numCrossings => false : ℕ) - 2 →
      |(LinkPoly.unitCircleBracket P).coeff M| = 1 ∧
      (∀ j, (LinkPoly.unitCircleBracket P).coeff j ≠ 0 → j ≤ M ∧ 4 ∣ M - j) ∧
      ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
        |(LinkPoly.unitCircleBracket P).coeff (M - 4)| =
          |(LinkPoly.jones P o).coeff (k + 2)|) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F) ∧
    ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      (LinkPoly.jones P o).coeff (k + 2) ≠ 0 →
      ∀ D : Diagram.PlaneDiagram n, P.Presents o D →
        (∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
            (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F) ∧
        ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F →
          (∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            IsOpen U → L.toSphere.carrier ⊆ U →
              ∃ E, L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E ∧ Eᶜ ⊆ U) ∧
          ∀ E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
            (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
            ∀ (X : Type) [TopologicalSpace X] (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π →
                (∃ C, IsCharacteristicSubmanifold
                  (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) ∧
                ∀ (C : Set X)
                  (hC : IsCharacteristicSubmanifold
                    (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C),
                  (negEulerCharacteristic ↥(guts hC) : ℤ) + FurtherTheory.complexDiscNumber P =
                    |(LinkPoly.jones P o).coeff (k + 2)| - 1 :=
  sorry

/-- **Guts of alternating and Montesinos state surfaces.** Let `(P, o)` be a diagram of the link
`K` which is either connected, prime, reduced, twist reduced and alternating, or a reduced
admissible Montesinos diagram with at least three tangles of positive slope. Then it is
`A`-adequate, and no complex disc is needed: `‖E_c‖ = 0`.  The coefficient `β'` of `t^(k+1)`, `t^k`
being the lowest power of `t` in `V_K`, is zero exactly when the reduced state graph `G'_A` is a
tree, which never happens in the Montesinos case.  For every colour `N ≥ 2` the coloured Jones
polynomial with the value `1` on the unknot, divided by its monomial of highest degree in `A`, is a
polynomial in `q = A^(-4)` whose coefficient of `q` has the absolute value `|β'|`, so `|β'_N|` does
not depend on `N`.  When `β'` is not zero, `χ₋(guts M_A) = |β'| - 1 = -χ(G'_A)`, for all state
surfaces and exteriors as in `Knot.negEulerCharacteristic_guts_add_complexDiscNumber`.

Catalogue: qt-thm-w-guts-equal-the-penultimate-coefficient-for-alter
First proved or stated (we believe): Lackenby (2004), The volume of hyperbolic alternating link complements (alternating case); Futer, Kalfagianni, Purcell (2011), Guts of surfaces and the colored Jones polynomial (Montesinos case). -/
theorem negEulerCharacteristic_guts_of_alternating_or_montesinos {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hK : P.IsDiagramOfSphere o K)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ FurtherTheory.IsTwistReduced P ∧
        P.IsAlternating) ∨
      ∃ r : List ℚ, FurtherTheory.IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    P.IsAAdequate ∧ FurtherTheory.complexDiscNumber P = 0 ∧
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) ∧
    (∃ (D : Diagram.PlaneDiagram n)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB L.toSphere ∧ P.Presents o D ∧ D.IsAllAStateSurface L F) ∧
    ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      ((LinkPoly.jones P o).coeff (k + 2) = 0 ↔
        (P.reducedStateGraph fun _ : Fin P.numCrossings => false).Loopless ∧
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).toSimpleGraph.IsTree) ∧
      |(LinkPoly.jones P o).coeff (k + 2)| =
        1 + ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard : ℤ) -
          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ∧
      ((∃ r : List ℚ, FurtherTheory.IsAdmissibleMontesinos P r ∧
          3 ≤ r.countP (fun q => 0 < q)) →
        (LinkPoly.jones P o).coeff (k + 2) ≠ 0) ∧
      (∀ N : ℕ, 2 ≤ N → ∃ J : Polynomial ℤ,
        LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio P o N) J ∧
        |J.coeff 1| = |(LinkPoly.jones P o).coeff (k + 2)|) ∧
      ∀ D : Diagram.PlaneDiagram n, P.Presents o D →
        (∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
            (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F) ∧
        ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F →
          (∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            IsOpen U → L.toSphere.carrier ⊆ U →
              ∃ E, L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E ∧ Eᶜ ⊆ U) ∧
          ∀ E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E →
            (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) ∧
            ∀ (X : Type) [TopologicalSpace X] (π : X → E),
              IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π →
                (∃ C, IsCharacteristicSubmanifold
                  (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C) ∧
                ∀ (C : Set X)
                  (hC : IsCharacteristicSubmanifold
                    (π ⁻¹' (Subtype.val ⁻¹' (stereoInv '' F))) C),
                  (LinkPoly.jones P o).coeff (k + 2) ≠ 0 →
                    (negEulerCharacteristic ↥(guts hC) : ℤ) =
                        |(LinkPoly.jones P o).coeff (k + 2)| - 1 ∧
                      |(LinkPoly.jones P o).coeff (k + 2)| - 1 =
                        ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard :
                            ℤ) -
                          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) :=
  sorry

end Knot
