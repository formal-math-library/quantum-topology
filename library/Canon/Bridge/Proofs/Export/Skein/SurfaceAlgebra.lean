/-
Ring-theoretic properties of skein algebras of surfaces, carried between the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ClosedPart
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Domain

/-!
# The ground ring and zero divisors in the skein algebra of a surface

The skein algebra of bands in `F × ℝ` is isomorphic, as an algebra, to that of framed curves in
`F × (0, 1)` when `F` has no boundary.  Two properties proved for the latter are carried here to
the former.

## Main results

* `Export.injective_algebraMap_skeinModule`: the ground ring embeds.
* `Export.isDomain_skeinModule`: over a domain the algebra of a surface of type `(g, 0, p)` is a
  domain.
-/

open scoped Manifold ContDiff

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- The ground ring embeds in the skein algebra of a surface without boundary. -/
theorem injective_algebraMap_skeinModule [SecondCountableTopology F] [BoundarylessManifold I F]
    (o : Manifold.Orientation I F) (hF : Module.finrank ℝ E = 2) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Function.Injective
      (algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A)) := by
  intro r s h
  refine Canon.SkeinAlgebra.injective_algebraMap hF o.toOther R A ?_
  have := congrArg (Skein.OtherBridge.skeinAlgebraEquiv R A o hF).symm h
  simpa only [AlgEquiv.commutes] using this

/-- Over an integral domain the skein algebra of a closed connected surface with finitely many
points removed is a domain. -/
theorem isDomain_skeinModule (o : Manifold.Orientation I F) {g p : ℕ}
    (hF : Surface.IsOfType F g 0 p) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    IsDomain (Skein.SkeinModule (Skein.thickenedOrientation o) R A) :=
  haveI := hF.secondCountableTopology
  haveI := hF.boundarylessManifold I
  haveI := (hF.isFiniteTypeSurface I).isDomain_skeinAlgebra o.toOther R A
  (Skein.OtherBridge.skeinAlgebraEquiv R A o (hF.finrank_eq_two I)).symm.toMulEquiv.isDomain _

end Export
