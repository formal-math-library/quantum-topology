/-
The combinatorial hat homology as the analytic hat homology.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram

/-!
# The homology of a code is the invariant of the manifold

A nice code of a closed oriented three-manifold gives, after smoothing, an admissible pointed
diagram of it with the same code, or a splitting of genus zero.  At a generic path the hat Floer
homology of that diagram is the homology of the code, once the discs are counted as in nice
diagrams and non-negative domains of index one are polygons.  With the invariance under moves,
the combinatorial hat homology has one dimension for the manifold.

## Main results

* `FloerAnalysis.BDC.nonempty_linearEquiv_of_isHomologyOfDiagrams`: it is the invariant.
* `FloerAnalysis.BDC.finrank_eq_of_isHatHomology`: it has one dimension.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons IndexOneDomainsArePolygons)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The combinatorial hat homology is the invariant**: every space that is the combinatorial
hat homology of the manifold is isomorphic to the hat homology of its pointed diagrams. -/
theorem nonempty_linearEquiv_of_isHomologyOfDiagrams (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        IndexOneDomainsArePolygons D)
    (o : Manifold.Orientation (𝓡 3) M) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : IsHatHomology M V) {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : ∀ g, INV.IsHomologyOfDiagrams o g 1 W) : Nonempty (V ≃ₗ[ZMod 2] W) := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hcode, hbs, hadm, ⟨e⟩⟩ := hV
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hu : ∀ u : Fin 0 → Circle → M, range (uncurry u) = ⋃ i, range (u i) := fun u => by
      ext; simp
    have hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i)) := by
      obtain ⟨-, -, -, -, -, -, -, ⟨hw, -⟩, -⟩ := id hcode
      rwa [hu, hu] at hw
    obtain ⟨X, i1, i2, i3, i4, i5, i6, oX, C, K₁, K₂, a', b', w', ι, h, -⟩ :=
      Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o hd
        (fun p hp => isEmptyElim (mem_iUnion.1 hp.1).choose) hw
    obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
      Diag.exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
    have : Nonempty S := ⟨Φ.symm w'⟩
    obtain ⟨f⟩ := INV.nonempty_linearEquiv_of_genusZero I hW (h.isComplexHeegaardDiagram hoS hΦ)
    have h1 : finrank (ZMod 2) V = 1 :=
      e.finrank_eq.trans Surgery.finrank_hatHomology_genus_zero
    have : FiniteDimensional (ZMod 2) V := Module.finite_of_finrank_eq_succ h1
    exact ⟨(LinearEquiv.ofFinrankEq V (ZMod 2) (h1.trans (finrank_self _).symm)).trans f⟩
  · obtain ⟨D, hgd, w', hk, hDo, hA, hw', hc⟩ :=
      Surgery.exists_pointedDiagram_of_isCellCode o hd hcode hadm hg
    subst hgd
    have hnice := CodeCells.isNiceDiagram_of_isCellCode hc hw' hbs
    obtain ⟨A⟩ := Diag.nonempty_analyticData D
    obtain ⟨J, hJ, ⟨f⟩⟩ := INV.exists_and A.toNearlySymmetricData (hcounts D A hnice)
      (hW _ D rfl hk hDo hA A)
    obtain ⟨ψ⟩ := CodeCells.nonempty_equiv_hatFloerHomology hc hw' hbs hadm hJ
      (CodeCells.realisesIndexOne hnice) (hpoly D hnice)
    exact ⟨e.trans (ψ.trans f)⟩

/-- **One dimension**: two spaces that are combinatorial hat homologies of one manifold have the
same dimension. -/
theorem finrank_eq_of_isHatHomology (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        IndexOneDomainsArePolygons D)
    (o : Manifold.Orientation (𝓡 3) M)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology M V)
    {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V'] (hV' : IsHatHomology M V') :
    finrank (ZMod 2) V = finrank (ZMod 2) V' := by
  obtain ⟨W, _, _, hW⟩ := INV.exists_isHomologyOfDiagrams (o := o) I hjoin
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isHomologyOfDiagrams I hcounts hpoly o hV hW
  obtain ⟨e'⟩ := nonempty_linearEquiv_of_isHomologyOfDiagrams I hcounts hpoly o hV' hW
  exact (e.trans e'.symm).finrank_eq

end FloerAnalysis.BDC
