/-
Kuperberg's invariant is the state sum invariant of the category of representations: proof.
-/
import Canon.Bridge.Proofs.Kuperberg.Assembly
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Kuperberg.StateSum.Statements

/-!
# Proof that Kuperberg's invariant is a state sum invariant

The theorem of the other part of the library (`Canon.isKuperbergInvariant_iff_eq_stateSum_proved`) is carried
over to Heegaard codes, values and state sum invariants of this library.

## Main results

* `Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant_proved`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe u v w

namespace Kuperberg

-- further imports add paths to the instances in the type; keep those of the statement
attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **Kuperberg's invariant is a Barrett–Westbury invariant**, with the same orientation on
both sides.

Proves: `Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant`.
Route: the remark cites one result, the theorem of Barrett and Westbury that the two invariants
agree; it is `Canon.isKuperbergInvariant_iff_eq_stateSum_proved`, by their argument.  A
triangulation gives a diagram (`Canon.Kuperberg.exists_triangulationDiagram`) on which Kuperberg's
contraction is the state sum (`Canon.Kuperberg.stateSum_eq_circleContraction`), and Kuperberg's
theorem that all diagrams of a manifold give one number is `Canon.IsKuperbergInvariant.unique`;
that all triangulations give one state sum follows.  The representations as a spherical category
with their state sum: `Hopf.FDRep.isFiniteSemisimpleSpherical_one`,
`Hopf.FDRep.isManifoldInvariant_iff_eq`; a code as a diagram and its value as the normalised
contraction: `Manifold3.IsHeegaardCode.isKuperbergInvariant`,
`Kuperberg.codeValue_eq_of_normalised`; the existence of diagrams:
`Manifold3.exists_isHeegaardCode_ofOther`.  Departures: the value of the sphere is read from the
diagram without circles; the manifold is first copied to the lowest universe and to Euclidean
charts. -/
theorem isValue_iff_eq_finrank_mul_isManifoldInvariant_proved :
    ∃ s : Bool, ∀ (F : Type u) [Field F] [IsAlgClosed F] (H : Type v) [Ring H] [HopfAlgebra F H]
      [FiniteDimensional F H], Hopf.IsInvolutory F H → (Module.finrank F H : F) ≠ 0 →
      ∃ hg : Hopf.IsPivotalElem F (1 : H),
        letI := Hopf.FDRep.pivotalCategory hg
        IsSpherical (Hopf.FDRep F H) ∧
        (∀ o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (∀ z : F, IsValue F H o z ↔ z = 1) ∧
          ∀ z : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o z ↔
              z = (Module.finrank F H : F)⁻¹) ∧
        ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o o' : Manifold.Orientation (𝓡∂ 3) M), o.Reverses o' id →
          ∃ z : F,
            (∀ z' : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H) M
              (if s then o' else o) z' ↔ z' = z) ∧
            ∀ z' : F, IsValue F H o z' ↔ z' = (Module.finrank F H : F) * z :=
  isValue_iff_eq_finrank_mul_isManifoldInvariant_of_codes
    fun T _ => Manifold3.exists_isHeegaardCode_ofOther T

end Kuperberg
