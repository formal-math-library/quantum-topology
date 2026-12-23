/-
The skein modules and skein algebras of the two parts of the library are isomorphic.
-/
import Canon.Bridge.Proofs.Skein.InverseTriple
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Bridge.Proofs.Skein.SkeinEquiv
import Canon.Bridge.Proofs.Skein.Triple

/-!
# The comparison of skein modules

In an oriented three-manifold without boundary, thickening links along their framings induces an
isomorphism of the Kauffman bracket skein modules of the two parts of the library; for a surface without
boundary it is an isomorphism of skein algebras.

## Main results

* `Skein.OtherBridge.skeinModuleEquiv`, with `Skein.OtherBridge.skeinModuleEquiv_mk`.
* `Skein.OtherBridge.skeinAlgebraEquiv`, with `Skein.OtherBridge.skeinAlgebraEquiv_mk`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)

include hE in
/-- Some isomorphism of the skein modules thickens links. -/
theorem exists_skeinModuleEquiv_thickens :
    ∃ Φ : Canon.SkeinModule o.toOther R A ≃ₗ[R] SkeinModule o R A,
      ∀ L U, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
        Φ (Canon.SkeinModule.mk o.toOther R A L) = SkeinModule.mk o R A U :=
  exists_skeinModuleEquiv o hE R A
    (fun _ _ _ hL h => exists_isSkeinTriple_of_isKauffmanTriple o hL
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) h)
    (fun _ _ _ h => exists_isKauffmanTriple_of_isSkeinTriple o h)
    fun _ _ h =>
      let ⟨L, L', h', e, e', _⟩ := exists_isTrivialCircleExtension h
      ⟨L, L', h', e, e'⟩

/-- **The skein modules of the two parts of the library**, compared by thickening links. -/
def skeinModuleEquiv : Canon.SkeinModule o.toOther R A ≃ₗ[R] SkeinModule o R A :=
  (exists_skeinModuleEquiv_thickens o hE R A).choose

/-- A link goes to the class of its thickening. -/
theorem skeinModuleEquiv_mk (L : Canon.FramedLink I M) (U : FramedLink I M)
    (h : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U) :
    skeinModuleEquiv o hE R A (Canon.SkeinModule.mk o.toOther R A L) = SkeinModule.mk o R A U :=
  (exists_skeinModuleEquiv_thickens o hE R A).choose_spec L U h

section Surface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold J F]
  (oF : Manifold.Orientation J F) (hF : Module.finrank ℝ E' = 2)

include hF in
/-- The thickening of a surface is three-dimensional. -/
theorem finrank_thickening : Module.finrank ℝ (E' × ℝ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self, hF]

/-- **The skein algebras of the two parts of the library**, for a surface without boundary. -/
def skeinAlgebraEquiv : Canon.SkeinAlgebra oF.toOther R A ≃ₐ[R] SkeinAlgebra oF R A :=
  algEquivOfThickens oF
    (skeinModuleEquiv (thickenedOrientation oF) (finrank_thickening hF) R A)
    (skeinModuleEquiv_mk (thickenedOrientation oF) (finrank_thickening hF) R A)

/-- A link of the cylinder goes to the class of its thickening over the line. -/
theorem skeinAlgebraEquiv_mk
    (K : Canon.FramedLink (J.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (U : FramedLink (J.prod 𝓘(ℝ)) (F × ℝ)) (h : thickeningClass K = Quotient.mk _ U) :
    skeinAlgebraEquiv R A oF hF (Canon.SkeinAlgebra.mk oF.toOther R A K) =
      SkeinModule.mk (thickenedOrientation oF) R A U :=
  algEquivOfThickens_mk oF _ _ K U h

end Surface

end Skein.OtherBridge
