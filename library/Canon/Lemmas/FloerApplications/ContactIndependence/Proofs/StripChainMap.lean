/-
The signed counts of strips are the coefficients of an isomorphism on Floer homology.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedContinuation

/-!
# Signed counts of strips and the homology over the integers

Let a regular family over the strip join two generic paths of almost complex structures, on a
diagram that is admissible for a `Spin^c` structure `s`.  The map that sends `[x, i]` to the sum of
the `[y, i - n]`, each as often as the signed count of the strips from `x` to `y` with multiplicity
`n` says, is a chain map between the complexes of the two paths with integral coefficients, and it
induces an isomorphism on homology.  This is the map `Φ` of Ozsváth and Szabó, (14).

## Main results

* `FarFloer.ContactIndependence.exists_inducesOnHomology_signedStripCount`
-/

open scoped Manifold ContDiff ENNReal Polynomial
open FloerAnalysis FloerAnalysis.Continuation HeegaardFloer Set
open FloerAnalysis.AnalyticBridge (data)
open FurtherProofs.ContactClass (orientedCount)

noncomputable section

namespace FarFloer.ContactIndependence

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om} {J J' : D.StructurePath}
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- **The signed counts of strips are the coefficients of an isomorphism** on homology.  Let a family
that is constant outside the times from `-1` to `1` join two generic paths, with all its strips cut
out transversally.  For every system of orientations the signed counts of these strips are the
coefficients of a chain map over the integers that induces an isomorphism on homology. -/
theorem exists_inducesOnHomology_signedStripCount (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor f s) (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
    {K : ℝ → D.StructurePath} (hK : IsPathJoining K J J' 1) (hK' : ∀ t, (data D hd).IsPath (K t))
    (htr : IsTransverseStripFamily (fun s t => K t s) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) (o : D.Orientations) :
    ∃ e : levelHomology (fun x y : D.spinGenerators s => orientedCount o J x y) f.levels ≃ₗ[ℤ[X]]
        levelHomology (fun x y : D.spinGenerators s => orientedCount o J' x y) f.levels,
      InducesOnHomology (levelMap (fun x y : D.spinGenerators s =>
        signedStripCount D.basepoint o J (fun s t => K t s) 1 x.1 y.1) f.levels) e.toLinearMap := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨-, -, h⟩ := FurtherProofs.ContactClass.exists_signedContinuation hd hadm
    (FloerTheory.GenericPaths.isRegular_of_mem hd hJ) (FloerTheory.GenericPaths.isRegular_of_mem hd hJ')
    hK hK' fun x y φ u hu _ => FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily
      (data D hd) hp hp' hK hK' (D.isStraightJoining hd hK hK') htr x y hu
  obtain ⟨F, e, rfl, -, -, -, -, -, -, he⟩ := h o
  exact ⟨e, he⟩

end FarFloer.ContactIndependence

end
