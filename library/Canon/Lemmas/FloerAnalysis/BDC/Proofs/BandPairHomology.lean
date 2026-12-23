/-
The hat homology of a manifold with a band pair as diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SphereHomology

/-!
# Manifolds with a band pair

When some pointed diagram of a manifold is a band pair, its differential vanishes at generic
paths, and it has one generator for every choice of a crossing in each band.  So by the
invariance under moves every combinatorial hat homology of the manifold has dimension `2 ^ d`
for `d` bands, as for a connected sum of `d` copies of `S² × S¹`.

## Main results

* `FloerAnalysis.BDC.finrank_eq_two_pow_of_isBandPair`: the dimension.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons IndexOneDomainsArePolygons)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The homology of a band pair at a path that counts polygons: one vector for every choice of
crossings. -/
theorem nonempty_linearEquiv_of_isBandPair {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : Isotopy.IsBandPair D G)
    (hpoly : IndexOneDomainsArePolygons D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : CountsPolygons D J) :
    Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2]
      ((Fin D.d → Bool) → ZMod 2)) := by
  obtain ⟨R, -⟩ := hG.exists_pairRealisation
  obtain ⟨e⟩ := INV.nonempty_differentialHomology_zero (hG.hatDifferential_eq_zero hpoly hJ)
  exact (congrArg (fun X : ModuleCat (ZMod 2) =>
      Nonempty (X ≃ₗ[ZMod 2] ((Fin D.d → Bool) → ZMod 2)))
    (INV.hatFloerHomology_diagram_eq D J)).mpr
      ⟨e.trans ((Finsupp.domLCongr (Equiv.ofBijective _ R.bijective_generator).symm).trans
        (Finsupp.linearEquivFunOnFinite _ _ _))⟩

/-- **The dimension from a band pair**: if a diagram of the manifold with one basepoint is a band
pair, every space that is a hat homology of nice diagrams of the manifold has dimension `2 ^ d`,
given the inputs of the invariance under moves, the counts of discs on nice diagrams and the
joining of admissible diagrams. -/
theorem finrank_eq_two_pow_of_isBandPair (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf o)
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : Isotopy.IsBandPair D G)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology M V) :
    finrank (ZMod 2) V = 2 ^ D.d := by
  obtain ⟨W, _, _, hW⟩ := INV.exists_isHomologyOfDiagrams (o := o) I hjoin
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isHomologyOfDiagrams I hcounts
    (fun _ => CodeCells.indexOneDomainsArePolygons) o hV hW
  obtain ⟨R, -⟩ := hG.exists_pairRealisation
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, hJ, ⟨f⟩⟩ := INV.exists_and A.toNearlySymmetricData (hcounts D A R.isNiceDiagram)
    (hW _ D rfl hk hD (INV.isAdmissible_of_pairRealisation R) A)
  obtain ⟨h⟩ := nonempty_linearEquiv_of_isBandPair hG
    (CodeCells.indexOneDomainsArePolygons R.isNiceDiagram) hJ
  rw [(e.trans (f.symm.trans h)).finrank_eq, Module.finrank_pi]
  simp

end FloerAnalysis.BDC
